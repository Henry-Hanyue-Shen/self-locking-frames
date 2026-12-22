import Mathlib
import Conj1.Model
import Conj1.Separation
import Conj1.AttachCore

/-!
# R3B lower bound: physical local freedom and the rooted-bag argument

The finite-box geometry below has no abstract noncontact-freedom premise.
The attachment/counting argument is first proved with explicit interfaces.
Graph, AttachCore and Separation then discharge those interfaces, yielding
`lowerBound` for every Design of a connected endpoint frame and `kappa_lowerBound`.
-/

namespace Conj1
namespace LowerBound

theorem displacement_bounds (d : Dir) (t : ℝ) (ht : 0 ≤ t) (a : Axis) :
    -t ≤ d.displacement t a ∧ d.displacement t a ≤ t := by
  change -t ≤ t * d.vec a ∧ t * d.vec a ≤ t
  cases d <;> dsimp only [Dir.vec, Dir.axis, Dir.sign] <;>
    split_ifs <;> constructor <;> nlinarith

/-- Disjoint closed coordinate boxes have a strict gap in some coordinate. -/
theorem box_gap (a b : Box)
    (h : ¬ ∃ x, x ∈ a.closed ∧ x ∈ b.closed) :
    ∃ i : Axis, a.hi i < b.lo i ∨ b.hi i < a.lo i := by
  classical
  by_contra hn
  apply h
  refine ⟨fun i => max (a.lo i) (b.lo i), ?_, ?_⟩
  · intro i
    refine ⟨le_max_left _ _, max_le (a.ordered i) ?_⟩
    exact le_of_not_gt (fun hi => hn ⟨i, Or.inl hi⟩)
  · intro i
    refine ⟨le_max_right _ _, max_le ?_ (b.ordered i)⟩
    exact le_of_not_gt (fun hi => hn ⟨i, Or.inr hi⟩)

theorem box_pair_free (a b : Box)
    (h : ¬ ∃ x, x ∈ a.closed ∧ x ∈ b.closed) (d : Dir) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
      ¬ ∃ x, x ∈ (a.translate (d.displacement t)).openSet ∧ x ∈ b.openSet := by
  obtain ⟨i, hi | hi⟩ := box_gap a b h
  · refine ⟨b.lo i - a.hi i, sub_pos.mpr hi, ?_⟩
    intro t ht hlt
    rintro ⟨x, hx, hy⟩
    have hxi := hx i
    have hyi := hy i
    change a.lo i + d.displacement t i < x i ∧
      x i < a.hi i + d.displacement t i at hxi
    have hb := displacement_bounds d t ht.le i
    linarith [hxi.2, hyi.1, hb.2]
  · refine ⟨a.lo i - b.hi i, sub_pos.mpr hi, ?_⟩
    intro t ht hlt
    rintro ⟨x, hx, hy⟩
    have hxi := hx i
    have hyi := hy i
    change a.lo i + d.displacement t i < x i ∧
      x i < a.hi i + d.displacement t i at hxi
    have hb := displacement_bounds d t ht.le i
    linarith [hxi.1, hyi.2, hb.1]

/-- A finite family of positive local windows has a common positive window. -/
theorem finite_window {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (Q : ι → ℝ → Prop)
    (h : ∀ i ∈ s, ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η → Q i t) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η → ∀ i ∈ s, Q i t := by
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    intro h
    obtain ⟨ηa, hηa, hQa⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨ηs, hηs, hQs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min ηa ηs, lt_min hηa hηs, ?_⟩
    intro t ht hlt i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hQa t ht (lt_of_lt_of_le hlt (min_le_left _ _))
    · exact hQs t ht (lt_of_lt_of_le hlt (min_le_right _ _)) i hi

/-- This is proved for the actual finite solids, including every distant
pair; it does not identify local freedom with complete extraction. -/
theorem nonTouching_locallyFree (p q : Plate) (h : ¬ Touching p q) (d : Dir) :
    LocallyFree p q d := by
  classical
  let pairs : Finset (Box × Box) := (p.boxes.product q.boxes).toFinset
  let Q : (Box × Box) → ℝ → Prop := fun ab t =>
    ¬ ∃ x, x ∈ (ab.1.translate (d.displacement t)).openSet ∧ x ∈ ab.2.openSet
  have hw : ∀ ab ∈ pairs, ∃ η : ℝ, 0 < η ∧
      ∀ t : ℝ, 0 < t → t < η → Q ab t := by
    rintro ⟨a, b⟩ hab
    have hm : a ∈ p.boxes ∧ b ∈ q.boxes := by
      simpa [pairs] using hab
    apply box_pair_free a b ?_ d
    rintro ⟨x, hx, hy⟩
    exact h ⟨x, ⟨a, hm.1, hx⟩, ⟨b, hm.2, hy⟩⟩
  obtain ⟨η, hη, hf⟩ := finite_window pairs Q hw
  refine ⟨η, hη, ?_⟩
  intro t ht hlt
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  have hab : (a, b) ∈ pairs := by simp [pairs, ha, hb]
  exact hf t ht hlt (a, b) hab ⟨x, hx, hy⟩

theorem nonTouching_mem_F (p q : Plate) (h : ¬ Touching p q) (d : Dir) :
    d ∈ F p q := (mem_F p q d).mpr (nonTouching_locallyFree p q h d)

section AttachmentArgument

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Exactly the three geometric attachment facts in R3B (A). -/
structure Attachment (plates : P → Plate) (B : Finset P) (att : P → P) : Prop where
  lands : ∀ p, att p ∈ B
  fixes : ∀ p ∈ B, att p = p
  cross : ∀ p q, Touching (plates p) (plates q) → att p ≠ att q → p ∈ B ∧ q ∈ B

def extend (att : P → P) (S : Finset P) : Finset P :=
  Finset.univ.filter (fun p => att p ∈ S)

@[simp] theorem mem_extend {att : P → P} {S : Finset P} {p : P} :
    p ∈ extend att S ↔ att p ∈ S := by simp [extend]

/-- Local extension checks contacts through the attachment map and checks
all noncontacts with their proved strictly positive coordinate gaps. -/
theorem cutFree_extend {plates : P → Plate} {B S : Finset P}
    {att : P → P} (hatt : Attachment plates B att) {d : Dir}
    (hfree : CutFree plates B S d) : CutFree plates Finset.univ (extend att S) d := by
  intro p hp q hq
  have hpS := mem_extend.mp hp
  have hqS : att q ∉ S := by
    intro hqS
    exact (Finset.mem_sdiff.mp hq).2 (mem_extend.mpr hqS)
  by_cases htouch : Touching (plates p) (plates q)
  · obtain ⟨hpB, hqB⟩ := hatt.cross p q htouch (fun he => hqS (he ▸ hpS))
    rw [hatt.fixes p hpB] at hpS
    rw [hatt.fixes q hqB] at hqS
    exact hfree p hpS q (Finset.mem_sdiff.mpr ⟨hqB, hqS⟩)
  · exact nonTouching_mem_F (plates p) (plates q) htouch d

theorem key_side_of_cut {plates : P → Plate} {K S : Finset P}
    (hlock : LocalLock plates K) (hne : S.Nonempty) (hproper : S ≠ Finset.univ)
    {d : Dir} (hfree : CutFree plates Finset.univ S d) :
    S ⊆ K ∨ (Finset.univ \ S) ⊆ K := by
  classical
  by_cases hs : S ⊆ K
  · exact Or.inl hs
  · right
    by_contra ht
    exact hlock S hne hproper hs ht d hfree

/-- R3B rooted witness, now using the actual geometric F and local lock. -/
theorem rooted_key_witness {plates : P → Plate} {B K S : Finset P}
    {att : P → P} (hatt : Attachment plates B att)
    (hSne : S.Nonempty) (hSB : S ⊆ B) (hproper : S ≠ B)
    {d : Dir} (hfree : CutFree plates B S d)
    (hlock : LocalLock plates K) {root : P} (hroot : root ∉ K) :
    ∃ x ∈ B, x ∈ K ∧ x ≠ att root := by
  obtain ⟨a, ha⟩ := hSne
  have hdiff : (B \ S).Nonempty := Finset.sdiff_nonempty.mpr
    (fun h => hproper (Finset.Subset.antisymm hSB h))
  obtain ⟨b, hb⟩ := hdiff
  obtain ⟨hbB, hbS⟩ := Finset.mem_sdiff.mp hb
  have haX : a ∈ extend att S := mem_extend.mpr
    (by rw [hatt.fixes a (hSB ha)]; exact ha)
  have hbX : b ∉ extend att S := by simpa [hatt.fixes b hbB] using hbS
  have hXproper : extend att S ≠ Finset.univ :=
    fun he => hbX (he.symm ▸ Finset.mem_univ b)
  rcases key_side_of_cut hlock ⟨a, haX⟩ hXproper (cutFree_extend hatt hfree) with hk | hk
  · refine ⟨a, hSB ha, hk haX, ?_⟩
    intro he
    exact hroot (hk (mem_extend.mpr (he ▸ ha)))
  · refine ⟨b, hbB, hk (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hbX⟩), ?_⟩
    intro he
    apply hroot
    apply hk
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ root, ?_⟩
    intro hrX
    exact hbS (he.symm ▸ mem_extend.mp hrX)

/-- Generic rooted-bag counting: block attachments, disjoint rooted bags,
and local cuts are explicit inputs, discharged for Design below. -/
theorem card_le_keys_of_attachments {Block : Type*} [Fintype Block]
    {plates : P → Plate} {K : Finset P}
    (bags : Block → Finset P) (att : Block → P → P) (root : P)
    (hroot : root ∉ K) (hlock : LocalLock plates K)
    (hatt : ∀ B, Attachment plates (bags B) (att B))
    (hcuts : ∀ B, ∃ S : Finset P, S.Nonempty ∧ S ⊆ bags B ∧ S ≠ bags B ∧
      ∃ d : Dir, CutFree plates (bags B) S d)
    (hunique : ∀ B C p, p ∈ bags B → p ≠ att B root →
      p ∈ bags C → p ≠ att C root → B = C) :
    Fintype.card Block ≤ K.card := by
  classical
  have hw : ∀ B, ∃ p ∈ bags B, p ∈ K ∧ p ≠ att B root := by
    intro B
    obtain ⟨S, hne, hsub, hproper, d, hfree⟩ := hcuts B
    exact rooted_key_witness (hatt B) hne hsub hproper hfree hlock hroot
  choose key hbag hkey haway using hw
  have hinj : Function.Injective key := by
    intro B C he
    exact hunique B C (key B) (hbag B) (haway B)
      (he.symm ▸ hbag C) (he.symm ▸ haway C)
  have hsub : Finset.univ.image key ⊆ K := by
    intro p hp
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hp
    exact hkey B
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hc
  simpa only [Finset.card_univ] using hc

end AttachmentArgument

section ActualDesignAttachments

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev BlockIndex (G : SimpleGraph V) := {B : Finset V // B ∈ blocks G}

theorem card_blockIndex (G : SimpleGraph V) :
    Fintype.card (BlockIndex G) = numBlocks G := by
  change Fintype.card {B : Finset V // B ∈ blocks G} = (blocks G).card
  exact Fintype.card_coe _

/-- The graph-only attachment interface used by the physical bag argument. -/
structure GraphAttachments (G : SimpleGraph V) where
  attach : BlockIndex G → V → V
  lands : ∀ B v, attach B v ∈ B.val
  fixes : ∀ B v, v ∈ B.val → attach B v = v
  cross : ∀ B x y, G.Adj x y → attach B x ≠ attach B y → x ∈ B.val ∧ y ∈ B.val
  unique : ∀ r B C v, v ∈ B.val → v ≠ attach B r →
    v ∈ C.val → v ≠ attach C r → B = C

/-- Adapt the actual block-tree construction to the finite block index used
for counting. Connectedness is the only mathematical input. -/
noncomputable def graphAttachments (G : SimpleGraph V) (hG : G.Connected) :
    GraphAttachments G := by
  let A := AttachCore.attachmentDataOfTree G (blockVertexGraph_isTree G hG)
  let idx : BlockIndex G → Conj1.BlockIndex G :=
    fun B => ⟨B.val, (mem_blocks G).mp B.property⟩
  exact {
    attach := fun B v => A.attach (idx B) v
    lands := fun B v => A.lands (idx B) v
    fixes := fun B v hv => A.fixes (idx B) v hv
    cross := fun B x y hxy hne => A.cross (idx B) x y hxy hne
    unique := by
      intro r B C v hvB hneB hvC hneC
      have he := A.unique r (idx B) (idx C) v hvB hneB hvC hneC
      have hval : (idx B).val = (idx C).val :=
        congrArg (fun E : Conj1.BlockIndex G => E.val) he
      exact Subtype.ext hval }

variable {frame : EndpointFrame V}

noncomputable def blockBag (D : Design frame) (B : BlockIndex frame.graph) : Finset D.Part := by
  classical
  exact Finset.univ.filter (fun p => match p with
    | .inl v => v ∈ B.val
    | .inr w => D.hostLeft w ∈ B.val ∧ D.hostRight w ∈ B.val)

@[simp] theorem inl_mem_blockBag (D : Design frame) (B : BlockIndex frame.graph) (v : V) :
    Sum.inl v ∈ blockBag D B ↔ v ∈ B.val := by simp [blockBag]

@[simp] theorem inr_mem_blockBag (D : Design frame) (B : BlockIndex frame.graph)
    (w : Fin D.numAux) :
    Sum.inr w ∈ blockBag D B ↔ D.hostLeft w ∈ B.val ∧ D.hostRight w ∈ B.val := by
  simp [blockBag]

def partAttach (D : Design frame) (A : GraphAttachments frame.graph)
    (B : BlockIndex frame.graph) : D.Part → D.Part
  | .inl v => .inl (A.attach B v)
  | .inr w => if D.hostLeft w ∈ B.val ∧ D.hostRight w ∈ B.val then .inr w
    else .inl (A.attach B (D.hostLeft w))

theorem outside_edge_attach_eq (A : GraphAttachments frame.graph)
    (B : BlockIndex frame.graph) {x y : V} (hxy : frame.graph.Adj x y)
    (hout : ¬ (x ∈ B.val ∧ y ∈ B.val)) : A.attach B x = A.attach B y := by
  by_contra hn
  exact hout (A.cross B x y hxy hn)

/-- The auxiliary extension is proved from the actual contact rules. -/
theorem actual_attachment (D : Design frame) (A : GraphAttachments frame.graph)
    (B : BlockIndex frame.graph) : Attachment D.plate (blockBag D B) (partAttach D A B) := by
  have aux_cross : ∀ (w : Fin D.numAux) (v : V),
      Touching (D.plate (.inr w)) (D.plate (.inl v)) →
      partAttach D A B (.inr w) ≠ partAttach D A B (.inl v) →
      Sum.inr w ∈ blockBag D B ∧ Sum.inl v ∈ blockBag D B := by
    intro w v ht hn
    have hv : v = D.hostLeft w ∨ v = D.hostRight w := by
      rcases D.auxiliary_contact w (.inl v) (by intro he; cases he) ht with h | h
      · exact Or.inl (Sum.inl.inj h)
      · exact Or.inr (Sum.inl.inj h)
    by_cases hw : D.hostLeft w ∈ B.val ∧ D.hostRight w ∈ B.val
    · refine ⟨(inr_mem_blockBag D B w).mpr hw, ?_⟩
      apply (inl_mem_blockBag D B v).mpr
      rcases hv with rfl | rfl
      · exact hw.1
      · exact hw.2
    · exfalso
      apply hn
      rcases hv with rfl | rfl
      · simp [partAttach, hw]
      · simp only [partAttach, if_neg hw]
        exact congrArg Sum.inl (outside_edge_attach_eq A B (D.host_edge w) hw)
  refine ⟨?_, ?_, ?_⟩
  · intro p
    cases p with
    | inl v => exact (inl_mem_blockBag D B _).mpr (A.lands B v)
    | inr w =>
      dsimp only [partAttach]
      split_ifs with hw
      · exact (inr_mem_blockBag D B w).mpr hw
      · exact (inl_mem_blockBag D B _).mpr (A.lands B (D.hostLeft w))
  · intro p hp
    cases p with
    | inl v =>
      exact congrArg Sum.inl (A.fixes B v ((inl_mem_blockBag D B v).mp hp))
    | inr w => simp [partAttach, (inr_mem_blockBag D B w).mp hp]
  · intro p q ht hn
    cases p with
    | inl x =>
      cases q with
      | inl y =>
        have hxy : x ≠ y := by intro he; subst y; exact hn rfl
        have he : frame.graph.Adj x y := by
          by_contra hne
          exact D.nonedges_disjoint x y hxy hne ht
        have ha : A.attach B x ≠ A.attach B y := by
          intro he
          exact hn (congrArg Sum.inl he)
        obtain ⟨hx, hy⟩ := A.cross B x y he ha
        exact ⟨(inl_mem_blockBag D B x).mpr hx, (inl_mem_blockBag D B y).mpr hy⟩
      | inr w =>
        obtain ⟨hw, hx⟩ := aux_cross w x (touching_symm.mp ht) (fun he => hn he.symm)
        exact ⟨hx, hw⟩
    | inr w =>
      cases q with
      | inl v => exact aux_cross w v ht hn
      | inr z =>
        have hne : (Sum.inr z : D.Part) ≠ Sum.inr w := by
          intro he
          have hz : z = w := Sum.inr.inj he
          subst z
          exact hn rfl
        rcases D.auxiliary_contact w (.inr z) hne ht with he | he <;> cases he

theorem block_eq_of_edge {G : SimpleGraph V} {B C : BlockIndex G} {x y : V}
    (hxy : G.Adj x y) (hxB : x ∈ B.val) (hyB : y ∈ B.val)
    (hxC : x ∈ C.val) (hyC : y ∈ C.val) : B = C := by
  apply Subtype.ext
  by_contra hn
  have hb := (mem_blocks G).mp B.property
  have hc := (mem_blocks G).mp C.property
  have hcard := hb.inter_card_le_one G hc hn
  exact hxy.ne (Finset.card_le_one.mp hcard x (Finset.mem_inter.mpr ⟨hxB, hxC⟩)
    y (Finset.mem_inter.mpr ⟨hyB, hyC⟩))

theorem actual_bags_unique (D : Design frame) (A : GraphAttachments frame.graph)
    (r : V) (B C : BlockIndex frame.graph) (p : D.Part)
    (hpB : p ∈ blockBag D B) (hneB : p ≠ partAttach D A B (.inl r))
    (hpC : p ∈ blockBag D C) (hneC : p ≠ partAttach D A C (.inl r)) : B = C := by
  cases p with
  | inl v =>
    apply A.unique r B C v ((inl_mem_blockBag D B v).mp hpB)
    · intro he
      exact hneB (congrArg Sum.inl he)
    · exact (inl_mem_blockBag D C v).mp hpC
    · intro he
      exact hneC (congrArg Sum.inl he)
  | inr w =>
    have hb := (inr_mem_blockBag D B w).mp hpB
    have hc := (inr_mem_blockBag D C w).mp hpC
    exact block_eq_of_edge (D.host_edge w) hb.1 hb.2 hc.1 hc.2

theorem blockBag_card_ge_two (D : Design frame) (B : BlockIndex frame.graph) :
    2 ≤ (blockBag D B).card := by
  have hsub : B.val.image (Sum.inl : V → D.Part) ⊆ blockBag D B := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact (inl_mem_blockBag D B v).mpr hv
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h)] at hc
  exact ((mem_blocks frame.graph).mp B.property).card_ge_two.trans hc

/-- The rooted counting argument with its graph and local-cut inputs explicit. -/
theorem design_lowerBound_of_attachments_and_cuts (D : Design frame)
    (A : GraphAttachments frame.graph) (r : V) (hr : Sum.inl r ∉ D.keys)
    (hcuts : ∀ B : BlockIndex frame.graph, ∃ S : Finset D.Part,
      S.Nonempty ∧ S ⊆ blockBag D B ∧ S ≠ blockBag D B ∧
      ∃ d : Dir, CutFree D.plate (blockBag D B) S d) :
    numBlocks frame.graph ≤ D.keyCount := by
  have hc := card_le_keys_of_attachments (blockBag D) (partAttach D A) (.inl r)
    hr D.locked (actual_attachment D A) hcuts (actual_bags_unique D A r)
  rw [card_blockIndex] at hc
  exact hc

/-- The all-originals-are-keys branch needs only the rooted graph bags.
It also covers the zero-block case without asserting a nonkey exists. -/
theorem design_lowerBound_of_all_original_keys [Nonempty V] (D : Design frame)
    (A : GraphAttachments frame.graph) (hkeys : ∀ v, Sum.inl v ∈ D.keys) :
    numBlocks frame.graph ≤ D.keyCount := by
  classical
  let r : V := Classical.choice inferInstance
  have hw : ∀ B : BlockIndex frame.graph,
      ∃ v ∈ B.val, v ≠ A.attach B r := by
    intro B
    by_contra hn
    have hall : ∀ v ∈ B.val, v = A.attach B r := by
      intro v hv
      by_contra hne
      exact hn ⟨v, hv, hne⟩
    have hsmall : B.val.card ≤ 1 := Finset.card_le_one.mpr
      (fun x hx y hy => (hall x hx).trans (hall y hy).symm)
    have hlarge := ((mem_blocks frame.graph).mp B.property).card_ge_two
    omega
  choose key hbag haway using hw
  let f : BlockIndex frame.graph → D.Part := fun B => Sum.inl (key B)
  have hinj : Function.Injective f := by
    intro B C he
    have hkey : key B = key C := Sum.inl.inj he
    exact A.unique r B C (key B) (hbag B) (haway B)
      (hkey.symm ▸ hbag C) (hkey.symm ▸ haway C)
  have hsub : Finset.univ.image f ⊆ D.keys := by
    intro p hp
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hp
    exact hkeys (key B)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj] at hc
  rw [Finset.card_univ, card_blockIndex] at hc
  exact hc

/-- The interface-level bound, including both root and degenerate branches. -/
theorem design_lowerBound_of_graph_and_local_cuts [Nonempty V] (D : Design frame)
    (A : GraphAttachments frame.graph)
    (hcuts : ∀ B : BlockIndex frame.graph, ∃ S : Finset D.Part,
      S.Nonempty ∧ S ⊆ blockBag D B ∧ S ≠ blockBag D B ∧
      ∃ d : Dir, CutFree D.plate (blockBag D B) S d) :
    numBlocks frame.graph ≤ D.keyCount := by
  classical
  by_cases hr : ∃ r : V, Sum.inl r ∉ D.keys
  · obtain ⟨r, hr⟩ := hr
    exact design_lowerBound_of_attachments_and_cuts D A r hr hcuts
  · apply design_lowerBound_of_all_original_keys D A
    intro v
    by_contra hv
    exact hr ⟨v, hv⟩

/-- The actual recursive separation, restricted to the unchanged block
assembly, supplies its first local cut. No geometric interface is assumed. -/
theorem block_local_cut (D : Design frame) (B : BlockIndex frame.graph) :
    ∃ S : Finset D.Part,
      S.Nonempty ∧ S ⊆ blockBag D B ∧ S ≠ blockBag D B ∧
      ∃ d : Dir, CutFree D.plate (blockBag D B) S d := by
  have hlarge := blockBag_card_ge_two D B
  have hne : (blockBag D B).Nonempty := Finset.card_pos.mp (by omega)
  have hsep : Separable D.plate (blockBag D B) :=
    D.separable.restrict (by intro p hp; exact Finset.mem_univ p) hne
  exact hsep.has_local_cut hlarge

/-- The local-cut input is derived from Design's actual separation witness. -/
theorem lowerBound_of_graphAttachments [Nonempty V] (D : Design frame)
    (A : GraphAttachments frame.graph) : numBlocks frame.graph ≤ D.keyCount :=
  design_lowerBound_of_graph_and_local_cuts D A (block_local_cut D)

/-- Unconditional R3B lower bound in the binding model. No attachment map,
local-cut witness, nonkey root or separate nonemptiness assumption is needed. -/
theorem lowerBound (frame : EndpointFrame V) (hG : frame.graph.Connected)
    (D : Design frame) : numBlocks frame.graph ≤ D.keyCount := by
  letI : Nonempty V := hG.nonempty
  exact lowerBound_of_graphAttachments D (graphAttachments frame.graph hG)

/-- Passing a proved universal design bound to the infimum adds no existence
assumption: if there are no designs the right hand side is infinity. -/
theorem le_kappa_of_design_bound (n : ℕ)
    (hbound : ∀ D : Design frame, n ≤ D.keyCount) :
    (n : WithTop ℕ) ≤ kappa frame := by
  apply le_iInf
  intro D
  exact_mod_cast hbound D

/-- The same unconditional bound for the optimum, including the infinity
convention when no Design exists. -/
theorem kappa_lowerBound (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    (numBlocks frame.graph : WithTop ℕ) ≤ kappa frame :=
  le_kappa_of_design_bound (numBlocks frame.graph) (lowerBound frame hG)

end ActualDesignAttachments

end LowerBound
end Conj1

#print axioms Conj1.LowerBound.lowerBound
#print axioms Conj1.LowerBound.kappa_lowerBound
