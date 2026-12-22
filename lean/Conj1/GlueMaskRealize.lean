import Mathlib
import Conj1.Model
import Conj1.LockComb
import Conj1.Graph
import Conj1.Order
import Conj1.GlueGeom
import Conj1.GlueGeomMenu
import Conj1.GlueGeomPlacement
import Conj1.GlueGeomKeyIndex
import Conj1.UpperBound


/- -/

namespace Conj1
namespace GlueMaskRealize

open LockComb GlueGeom UpperBound

noncomputable section

/-! ## Abstract part: type B with an arbitrary return walk -/

/-- Only the BLOCKED rays of a menu mask are ever used by the lock argument:
`F a b ⊆ {r}` says the five rays other than `r` are blocked, and makes no
claim that `r` itself is free. -/
theorem blocks_of_sub {P : Type*} {F : Masks P} {a b : P} {r d : Ray}
    (hf : F a b ⊆ {r}) (hd : d ≠ r) : Blocks F d a b :=
  fun hm => hd (Finset.mem_singleton.mp (hf hm))

theorem blocks_reverse_of_sub {P : Type*} {F : Masks P} (hF : AntisymmetricMasks F)
    {a b : P} {r d : Ray} (hf : F a b ⊆ {r}) (hd : -d ≠ r) : Blocks F d b a :=
  fun hm => hd (Finset.mem_singleton.mp (hf ((mem_reverse hF a b d).mp hm)))

theorem ordinary_arcs_sub {P : Type*} {F : Masks P} (hF : AntisymmetricMasks F)
    {a b : P} (c : PanelAxis) (hf : F a b ⊆ {ordinaryRay c}) :
    Blocks F .px a b ∧ Blocks F .py b a ∧
      Blocks F .pz a b ∧ Blocks F .pz b a := by
  refine ⟨blocks_of_sub hf ?_, blocks_reverse_of_sub hF hf ?_,
    blocks_of_sub hf ?_, blocks_reverse_of_sub hF hf ?_⟩ <;>
    cases c <;> decide

/-- `LockComb.repaired_singleton_six_strong` from the five blocked rays. -/
theorem repaired_sub_six_strong {P : Type*} {F : Masks P} (hF : AntisymmetricMasks F)
    {A B : P} {r : Ray} (hAB : F A B ⊆ {r})
    (repair : Walk (Blocks F r) A B) :
    ∀ d, TerminalStrong (Blocks F d) ({A, B} : Set P) := by
  classical
  have forward : ∀ d, Walk (Blocks F d) A B := by
    intro d
    by_cases hd : d = r
    · subst d; exact repair
    · exact .single (blocks_of_sub hAB hd)
  have backward : ∀ d, Walk (Blocks F d) B A := by
    intro d
    simpa only [Ray.neg_neg] using (forward (-d)).neg hF
  intro d a b ha hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact forward d
  · exact backward d
  · exact .refl _

/-- `LockComb.typeB_six_strong` with (i) every exact singleton mask replaced
by its five blocked rays, and (ii) the two exact wedge masks replaced by the
only consequence the proof uses: SOME blocking walk root -> host in the root
direction. Strictly weaker hypotheses, same conclusion, same mechanism. -/
theorem typeB_six_strong_of_return {P : Type*} {E : LockComb.Digraph P} {N : Set P} {K H : P}
    (o : STOrder E N K H) (F : Masks P) (hF : AntisymmetricMasks F)
    (color : P → PanelAxis) (r : Ray) (hr : r = .py ∨ r = .pz)
    (hOrd : ∀ a b, o.Ordinary a b → F a b ⊆ {ordinaryRay (color a)})
    (hRoot : ∀ a, a ∈ N → a ≠ K → E K a → F K a ⊆ {r})
    (ret : Walk (Blocks F r) K H) :
    ∀ d, TerminalStrong (Blocks F d) N := by
  classical
  have ox : ∀ a b, o.Ordinary a b → Blocks F .px a b := by
    intro a b hab
    exact (ordinary_arcs_sub hF (color a) (hOrd a b hab)).1
  have oy : ∀ a b, o.Ordinary a b → Blocks F .py b a := by
    intro a b hab
    exact (ordinary_arcs_sub hF (color a) (hOrd a b hab)).2.1
  have oz : ∀ a b, o.Ordinary a b → Blocks F .pz a b := by
    intro a b hab
    exact (ordinary_arcs_sub hF (color a) (hOrd a b hab)).2.2.1
  have ozr : ∀ a b, o.Ordinary a b → Blocks F .pz b a := by
    intro a b hab
    exact (ordinary_arcs_sub hF (color a) (hOrd a b hab)).2.2.2
  have rx : ∀ a, a ∈ N → a ≠ K → E K a → Blocks F .px K a := by
    intro a ha hak hka
    apply blocks_of_sub (hRoot a ha hak hka)
    rcases hr with rfl | rfl <;> decide
  have back : ∀ a, a ∈ N → a ≠ K → E K a →
      Blocks F .px a K ∧ Blocks F .py a K ∧ Blocks F .pz a K := by
    intro a ha hak hka
    have hf := hRoot a ha hak hka
    refine ⟨blocks_reverse_of_sub hF hf ?_,
      blocks_reverse_of_sub hF hf ?_, blocks_reverse_of_sub hF hf ?_⟩ <;>
      rcases hr with rfl | rfl <;> decide
  have hH := back H o.host_mem o.distinct o.root_host
  have retY : Walk (Blocks F .py) K H := by
    rcases hr with hr | hr
    · simpa only [hr] using ret
    · exact .single (blocks_of_sub
        (hRoot H o.host_mem o.distinct o.root_host) (by rw [hr]; decide))
  have retZ : Walk (Blocks F .pz) K H := by
    rcases hr with hr | hr
    · exact .single (blocks_of_sub
        (hRoot H o.host_mem o.distinct o.root_host) (by rw [hr]; decide))
    · simpa only [hr] using ret
  have hx : TerminalStrong (Blocks F .px) N := by
    apply terminalStrong_of_hub K
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · exact .join ((o.to_host a ha hak).map ox) (.single hH.1)
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · obtain ⟨s, hs, hsk, hks, hp⟩ := o.from_root_neighbor a ha hak
        exact .join (.single (rx s hs hsk hks)) (hp.map ox)
  have hy : TerminalStrong (Blocks F .py) N := by
    apply terminalStrong_of_hub K
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · obtain ⟨s, hs, hsk, hks, hp⟩ := o.from_root_neighbor a ha hak
        exact .join (hp.reverse_map oy) (.single (back s hs hsk hks).2.1)
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · exact .join retY ((o.to_host a ha hak).reverse_map oy)
  have hz : TerminalStrong (Blocks F .pz) N := by
    apply terminalStrong_of_hub K
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · exact .join ((o.to_host a ha hak).map oz) (.single hH.2.2)
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · exact .join retZ ((o.to_host a ha hak).reverse_map ozr)
  exact six_of_positive hF hx hy hz

/-! ## Model masks versus LockComb masks -/

theorem actualMasks_sub_singleton {P : Type*} (plate : P → Plate) (p q : P) (d : Dir)
    (h : F (plate p) (plate q) ⊆ {d}) : actualMasks plate p q ⊆ {dirToRay d} := by
  intro e he
  have h2 := Finset.mem_singleton.mp (h ((mem_actualMasks plate p q e).mp he))
  rw [Finset.mem_singleton, ← h2, dirToRay_rayToDir]

/-- Added material can only remove free rays (same statement as
`GlueGeom.freeRays_subset_of_embeds`; the hypotheses are definitionally
`GlueGeom.BoxesEmbed p P` and `GlueGeom.BoxesEmbed q Q`). -/
theorem F_subset_of_boxes {p q P Q : Plate}
    (hp : ∀ b ∈ p.boxes, b ∈ P.boxes) (hq : ∀ b ∈ q.boxes, b ∈ Q.boxes) :
    F P Q ⊆ F p q := by
  intro d hd
  obtain ⟨eta, heta, hfree⟩ := (mem_F P Q d).mp hd
  apply (mem_F p q d).mpr
  refine ⟨eta, heta, ?_⟩
  intro t ht hte hc
  apply hfree t ht hte
  obtain ⟨a, ha, b, hb, x, hx, hy⟩ := hc
  exact ⟨a, hp a ha, b, hq b hb, x, hx, hy⟩

/-- Five blocked rays of a local gadget pair survive in any larger plates. -/
theorem sub_singleton_of_boxes {p q P Q : Plate} {d : Dir}
    (hp : ∀ b ∈ p.boxes, b ∈ P.boxes) (hq : ∀ b ∈ q.boxes, b ∈ Q.boxes)
    (hlocal : F p q ⊆ {d}) : F P Q ⊆ {d} :=
  (F_subset_of_boxes hp hq).trans hlocal

/-- One blocked ray of a local gadget pair survives in any larger plates. -/
theorem not_mem_of_boxes {p q P Q : Plate} {d : Dir}
    (hp : ∀ b ∈ p.boxes, b ∈ P.boxes) (hq : ∀ b ∈ q.boxes, b ∈ Q.boxes)
    (hlocal : d ∉ F p q) : d ∉ F P Q :=
  fun h => hlocal (F_subset_of_boxes hp hq h)

theorem blocks_actual_iff {P : Type*} (plate : P → Plate) (p q : P) (d : Dir) :
    Blocks (actualMasks plate) (dirToRay d) p q ↔ d ∉ F (plate p) (plate q) := by
  change (dirToRay d ∉ actualMasks plate p q) ↔ _
  rw [mem_actualMasks, rayToDir_dirToRay]

/-- A panel joint with five blocked rays, repaired by any blocking walk in
the sixth, on actual masks. -/
theorem pair_six_strong {P : Type*} (plate : P → Plate) {A B : P} {d : Dir}
    (hAB : F (plate A) (plate B) ⊆ {d})
    (repair : Walk (Blocks (actualMasks plate) (dirToRay d)) A B) :
    ∀ e, TerminalStrong (Blocks (actualMasks plate) e) ({A, B} : Set P) :=
  repaired_sub_six_strong (actualMasks_antisymmetric plate)
    (actualMasks_sub_singleton plate A B d hAB) repair

/-- The two-arc repair through one wedge part. -/
theorem wedge_walk {P : Type*} (plate : P → Plate) {A B W : P} {d : Dir}
    (hin : d ∉ F (plate A) (plate W)) (hout : d ∉ F (plate W) (plate B)) :
    Walk (Blocks (actualMasks plate) (dirToRay d)) A B :=
  .join (.single ((blocks_actual_iff plate A W d).mpr hin))
    (.single ((blocks_actual_iff plate W B d).mpr hout))

/-! ## One plugin row: two hosts and their wedge -/

/-- What the lock uses from the plugin of kind `k` placed on first host `pf`,
second host `ps` and wedge `pw`; `k.firstFree` is the menu ray of the joint.
All three statements are "blocked ray" statements, hence monotone under
added material (`MenuRow.of_boxes`). -/
structure MenuRow (k : PluginKind) (pf ps pw : Plate) : Prop where
  panel : F pf ps ⊆ {k.firstFree}
  wedge_in : k.firstFree ∉ F pf pw
  wedge_out : k.firstFree ∉ F pw ps

theorem MenuRow.of_boxes {k : PluginKind} {pf ps pw Pf Ps Pw : Plate}
    (h : MenuRow k pf ps pw)
    (hf : ∀ b ∈ pf.boxes, b ∈ Pf.boxes) (hs : ∀ b ∈ ps.boxes, b ∈ Ps.boxes)
    (hw : ∀ b ∈ pw.boxes, b ∈ Pw.boxes) : MenuRow k Pf Ps Pw where
  panel := sub_singleton_of_boxes hf hs h.panel
  wedge_in := not_mem_of_boxes hf hw h.wedge_in
  wedge_out := not_mem_of_boxes hw hs h.wedge_out

theorem not_mem_of_eq_singleton {p q : Plate} {e d : Dir}
    (h : F p q = {e}) (hd : d ≠ e) : d ∉ F p q := by
  rw [h, Finset.mem_singleton]
  exact hd

theorem not_mem_reverse_of_eq_singleton {p q : Plate} {e d : Dir}
    (h : F q p = {e}) (hd : -d ≠ e) : d ∉ F p q := by
  intro hm
  have h2 := (mem_F_reverse p q d).mp hm
  rw [h, Finset.mem_singleton] at h2
  exact hd h2

theorem not_mem_reverse_of_eq_erase {p q : Plate} {d : Dir}
    (h : F q p = Finset.univ.erase (-d)) : d ∉ F p q := by
  intro hm
  have h2 := (mem_F_reverse p q d).mp hm
  rw [h] at h2
  exact (Finset.mem_erase.mp h2).1 rfl

/-- The seven wedge rows exactly as LockComb states them
(`typeB_six_strong`, `root_bridge_six_strong`, `bridgeXY/XZ/YZ_six_strong`):
root kinds: `F W K = univ.erase (-r)`, `F W H = {q}`;
XY: `F W X = {q}` and `r` blocked `W -> Y`;
XZ, YZ: `r` blocked `first -> W` and `F W second = {q}`;
with `r = k.firstFree`, `q = k.wedgeFree`. -/
def ExactWedgeRow (k : PluginKind) (pf ps pw : Plate) : Prop :=
  match k with
  | .rootZX => F pw pf = Finset.univ.erase .negZ ∧ F pw ps = {.posX}
  | .rootZY => F pw pf = Finset.univ.erase .negZ ∧ F pw ps = {.posY}
  | .rootYX => F pw pf = Finset.univ.erase .negY ∧ F pw ps = {.posX}
  | .rootYZ => F pw pf = Finset.univ.erase .negY ∧ F pw ps = {.posZ}
  | .bridgeXY => F pw pf = {.posX} ∧ Dir.posY ∉ F pw ps
  | .bridgeXZ => Dir.posY ∉ F pf pw ∧ F pw ps = {.posX}
  | .bridgeYZ => Dir.negX ∉ F pf pw ∧ F pw ps = {.posY}

theorem wedge_arcs_of_exactRow {k : PluginKind} {pf ps pw : Plate}
    (h : ExactWedgeRow k pf ps pw) :
    k.firstFree ∉ F pf pw ∧ k.firstFree ∉ F pw ps := by
  cases k with
  | rootZX =>
    exact ⟨not_mem_reverse_of_eq_erase h.1, not_mem_of_eq_singleton h.2 (by decide)⟩
  | rootZY =>
    exact ⟨not_mem_reverse_of_eq_erase h.1, not_mem_of_eq_singleton h.2 (by decide)⟩
  | rootYX =>
    exact ⟨not_mem_reverse_of_eq_erase h.1, not_mem_of_eq_singleton h.2 (by decide)⟩
  | rootYZ =>
    exact ⟨not_mem_reverse_of_eq_erase h.1, not_mem_of_eq_singleton h.2 (by decide)⟩
  | bridgeXY =>
    exact ⟨not_mem_reverse_of_eq_singleton h.1 (by decide), h.2⟩
  | bridgeXZ =>
    exact ⟨h.1, not_mem_of_eq_singleton h.2 (by decide)⟩
  | bridgeYZ =>
    exact ⟨h.1, not_mem_of_eq_singleton h.2 (by decide)⟩

theorem MenuRow.of_exact {k : PluginKind} {pf ps pw : Plate}
    (hpanel : F pf ps = {k.firstFree}) (h : ExactWedgeRow k pf ps pw) :
    MenuRow k pf ps pw where
  panel := hpanel.subset
  wedge_in := (wedge_arcs_of_exactRow h).1
  wedge_out := (wedge_arcs_of_exactRow h).2

/-! ## Hypothesis-free: the seven actual local plugins realise their row

These use only the F-sets already proved in `Gadgets.Full` and the stretch
invariance of `BlockGeomStretch`, through `GlueGeomPlacement`. They concern
the local plugin triple; `MenuRow.of_boxes` transports them to any final
plates that literally contain the triple's boxes. -/

theorem rawPlugin_exactRow (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    ExactWedgeRow k (rawPluginFirst k s h hh hs) (rawPluginSecond k s h hh hs)
      (rawPluginWedge k s h hh hs) := by
  cases k with
  | rootZX =>
    exact ⟨Gadgets.Full.stdWedge_capSlot_plate_weak_mask s.origin h hh hs s.reach s.reach_lt,
      (Gadgets.Full.stdWedge_stdHost_joint s.origin h hh hs s.reach s.reach_lt).mask⟩
  | rootZY =>
    exact ⟨Gadgets.Full.rootZYWedge_rootZYRoot_plate_weak_mask s.origin h hh hs s.reach
        s.reach_lt,
      (Gadgets.Full.rootZYWedge_rootZYHost_joint s.origin h hh hs s.reach s.reach_lt).mask⟩
  | rootYX =>
    exact ⟨Gadgets.Full.rootYXWedge_rootYXRoot_plate_weak_mask s.origin h hh hs s.reach
        s.reach_lt,
      (Gadgets.Full.rootYXWedge_rootYXHost_joint s.origin h hh hs s.reach s.reach_lt).mask⟩
  | rootYZ =>
    exact ⟨Gadgets.Full.rootYZWedge_rootYZRoot_plate_weak_mask s.origin h hh hs s.reach
        s.reach_lt,
      (Gadgets.Full.rootYZWedge_rootYZHost_joint s.origin h hh hs s.reach s.reach_lt).mask⟩
  | bridgeXY =>
    refine ⟨(Gadgets.Full.bridgeXYW_bridgeXYX_joint s.origin h hh hs s.reach s.reach_lt).mask,
      ?_⟩
    have hw := Gadgets.Full.bridgeXYW_bridgeXYY_plate_weak_mask s.origin h hh hs s.reach
      s.reach_lt
    intro hm
    change Dir.posY ∈ F (Gadgets.Full.bridgeXYWPlate s.origin h hh hs s.reach s.reach_lt)
      (Gadgets.Full.bridgeXYYPlate s.origin h hh hs s.reach s.reach_lt) at hm
    rw [hw] at hm
    exact (Finset.mem_erase.mp hm).1 rfl
  | bridgeXZ =>
    exact ⟨not_mem_reverse_of_eq_erase
        (Gadgets.Full.bridgeXZW_bridgeXZX_plate_weak_mask s.origin h hh hs s.reach s.reach_lt),
      (Gadgets.Full.bridgeXZW_bridgeXZZ_joint s.origin h hh hs s.reach s.reach_lt).mask⟩
  | bridgeYZ =>
    exact ⟨not_mem_reverse_of_eq_erase
        (Gadgets.Full.bridgeYZW_bridgeYZZ_plate_weak_mask s.origin h hh hs s.reach s.reach_lt
          (s.scale*h) s.scale (s.thickness_lt hh) s.scale_pos),
      (Gadgets.Full.bridgeYZW_bridgeYZY_joint s.origin h hh hs s.reach s.reach_lt
        (s.scale*h) s.scale (s.thickness_lt hh) s.scale_pos).mask⟩

/-- The untransported local triple, for every one of the seven kinds. -/
theorem rawPlugin_menuRow (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    MenuRow k (rawPluginFirst k s h hh hs) (rawPluginSecond k s h hh hs)
      (rawPluginWedge k s h hh hs) :=
  MenuRow.of_exact (rawPlugin_panel_mask k s h hh hs) (rawPlugin_exactRow k s h hh hs)

theorem rawPluginWedge_in_stretch (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (hk : k ≠ .bridgeYZ) :
    BlockGeom.InStretchRegion s.cut (rawPluginWedge k s h hh hs) := by
  intro hn
  rw [rawPluginWedge_normal] at hn
  cases k <;> first | exact absurd rfl hk | exact absurd hn (by decide)

theorem placePluginPart_F (k : PluginKind) (s : PluginSite) (p q : Plate)
    (hp : k ≠ .bridgeYZ → BlockGeom.InStretchRegion s.cut p)
    (hq : k ≠ .bridgeYZ → BlockGeom.InStretchRegion s.cut q) :
    F (placePluginPart k s p) (placePluginPart k s q) = F p q := by
  unfold placePluginPart
  split_ifs with hk
  · rfl
  · exact BlockGeom.stretchPlate_F s.cut s.scale s.scale_pos p q (hp hk) (hq hk)

/-- The placed (partially x-stretched, or final-coordinate YZ) local triple,
for every one of the seven kinds, under Placement's own side condition. -/
theorem placedPlugin_menuRow (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hX : k.firstAxis = .x ∨ k.secondAxis = .x → s.cut ≤ s.origin .x - h) :
    MenuRow k (placedPluginFirst k s h hh hs) (placedPluginSecond k s h hh hs)
      (placedPluginWedge k s h hh hs) := by
  have hr := rawPlugin_menuRow k s h hh hs
  have h1 := rawPluginFirst_in_stretch k s h hh hs hX
  have h2 := rawPluginSecond_in_stretch k s h hh hs hX
  refine ⟨?_, ?_, ?_⟩
  · exact (placedPlugin_panel_mask k s h hh hs hX).subset
  · unfold placedPluginFirst placedPluginWedge
    rw [placePluginPart_F k s _ _ (fun _ => h1)
      (fun hk => rawPluginWedge_in_stretch k s h hh hs hk)]
    exact hr.wedge_in
  · unfold placedPluginWedge placedPluginSecond
    rw [placePluginPart_F k s _ _ (fun hk => rawPluginWedge_in_stretch k s h hh hs hk)
      (fun _ => h2)]
    exact hr.wedge_out

/-- Hypothesis-free row for FINAL plates: if the two final hosts and the final
wedge literally contain the boxes of a placed plugin triple of kind `k`
(`GlueGeom.BoxesEmbed`), the row holds on the final plates. -/
theorem menuRow_of_placedPlugin_embeds (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hX : k.firstAxis = .x ∨ k.secondAxis = .x → s.cut ≤ s.origin .x - h)
    {Pf Ps Pw : Plate}
    (hf : ∀ b ∈ (placedPluginFirst k s h hh hs).boxes, b ∈ Pf.boxes)
    (hsec : ∀ b ∈ (placedPluginSecond k s h hh hs).boxes, b ∈ Ps.boxes)
    (hw : ∀ b ∈ (placedPluginWedge k s h hh hs).boxes, b ∈ Pw.boxes) :
    MenuRow k Pf Ps Pw :=
  (placedPlugin_menuRow k s h hh hs hX).of_boxes hf hsec hw

/-! ## The menu directions, in Model.Dir -/

/-- Free ray of the EARLIER endpoint of an ordinary edge: X ↦ +y, Y,Z ↦ -x. -/
def ordinaryDir : Axis → Dir
  | .x => .posY
  | .y => .negX
  | .z => .negX

/-- Free ray of a (non-X) root towards all its block neighbours. -/
def rootDir : Axis → Dir
  | .z => .posZ
  | _ => .posY

def panelAxis : Axis → PanelAxis
  | .x => .X
  | .y => .Y
  | .z => .Z

theorem ordinaryRay_panelAxis (n : Axis) :
    ordinaryRay (panelAxis n) = dirToRay (ordinaryDir n) := by
  cases n <;> rfl

/-! ## st-numbering of a block as a LockComb.STOrder among all parts -/

section Order

variable {V : Type*} [Fintype V] [DecidableEq V] {W : Type*}

def blockRank (B : Finset V) (num : {v : V // v ∈ B} → ℕ) : V ⊕ W → ℕ
  | .inl v => if hv : v ∈ B then num ⟨v, hv⟩ else 0
  | .inr _ => 0

theorem blockRank_inl (B : Finset V) (num : {v : V // v ∈ B} → ℕ) {v : V} (hv : v ∈ B) :
    blockRank (W := W) B num (.inl v) = num ⟨v, hv⟩ := by
  change (if hv : v ∈ B then num ⟨v, hv⟩ else 0) = _
  exact dif_pos hv

/-- Actual graph edges with both endpoints in the block, between originals. -/
def BlockEdge (G : SimpleGraph V) (B : Finset V) : LockComb.Digraph (V ⊕ W) :=
  fun x y => ∃ u v, u ∈ B ∧ v ∈ B ∧ G.Adj u v ∧ x = .inl u ∧ y = .inl v

def blockSTOrder (G : SimpleGraph V) {B : Finset V} {s t : V}
    (st : STNumbering G B s t) (hst : G.Adj s t) :
    STOrder (BlockEdge (W := W) G B) ((Sum.inl : V → V ⊕ W) '' (B : Set V))
      (.inl s) (.inl t) where
  rank := blockRank B (fun v => (st.number v).val)
  bound := B.card
  bounded := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : v ∈ B := hv
    rw [blockRank_inl _ _ hv']
    exact (st.number ⟨v, hv'⟩).isLt.le
  root_mem := ⟨s, st.source_mem, rfl⟩
  host_mem := ⟨t, st.sink_mem, rfl⟩
  distinct := fun h => st.source_ne_sink (Sum.inl.inj h).symm
  root_first := by
    rw [blockRank_inl _ _ st.source_mem]
    exact st.source_first
  root_host := ⟨s, t, st.source_mem, st.sink_mem, hst, rfl, rfl⟩
  symm := by
    rintro _ _ ⟨u, v, hu, hv, huv, rfl, rfl⟩
    exact ⟨v, u, hv, hu, huv.symm, rfl, rfl⟩
  earlier := by
    rintro _ ⟨v, hv, rfl⟩ hne
    have hv' : v ∈ B := hv
    have hvs : v ≠ s := fun h => hne (by rw [h])
    obtain ⟨u, huv, hlt⟩ := st.earlier ⟨v, hv'⟩ hvs
    refine ⟨.inl u.val, ⟨u.val, u.property, rfl⟩,
      ⟨u.val, v, u.property, hv', huv, rfl, rfl⟩, ?_⟩
    rw [blockRank_inl _ _ u.property, blockRank_inl _ _ hv']
    exact hlt
  later := by
    rintro _ ⟨v, hv, rfl⟩ hne
    have hv' : v ∈ B := hv
    have hvt : v ≠ t := fun h => hne (by rw [h])
    obtain ⟨u, hvu, hlt⟩ := st.later ⟨v, hv'⟩ hvt
    refine ⟨.inl u.val, ⟨u.val, u.property, rfl⟩,
      ⟨v, u.val, hv', u.property, hvu, rfl, rfl⟩, ?_⟩
    rw [blockRank_inl _ _ hv', blockRank_inl _ _ u.property]
    exact hlt

theorem blockSTOrder_rank (G : SimpleGraph V) {B : Finset V} {s t : V}
    (st : STNumbering G B s t) (hst : G.Adj s t) (x : V ⊕ W) :
    (blockSTOrder (W := W) G st hst).rank x =
      blockRank B (fun v => (st.number v).val) x := rfl

def partColor (frame : EndpointFrame V) : V ⊕ W → PanelAxis
  | .inl v => panelAxis (frame.rectangle v).normal
  | .inr _ => .X

theorem ordinaryRay_partColor (frame : EndpointFrame V) (u : V) :
    ordinaryRay (partColor (W := W) frame (.inl u)) =
      dirToRay (ordinaryDir (frame.rectangle u).normal) :=
  ordinaryRay_panelAxis _

end Order

/-! ## Layer 1: the weakest block-by-block statement on actual masks -/

section Layer1

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem root_normal_ne_x (a : AssemblyData frame)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) :
    (frame.rectangle (a.orders.roots.root C)).normal ≠ .x := by
  intro hx
  have hr : a.orders.roots.root C ∈ a.orders.roots.selected :=
    (a.orders.roots.exact_one C _ (a.orders.roots.root_mem C)).mpr rfl
  apply a.orders.roots.not_X _ hr
  simp [GlueGeom.frameColor, hx, GlueGeom.axisColor]

/-- Everything `BlockMasksRealized` needs from the final plates.
All four fields are about `Model.F` of `a.plate`, with `a.orders` fixed.
`F p q ⊆ {d}` means: the five rays other than the menu ray `d` are blocked.
Freedom of `d` itself is NOT required here (it is `StaticRealized`'s concern).

* `cycle_ordinary`: an edge of a cycle block not at its root, oriented by the
  block's OWN st-numbering, has the menu mask of its earlier end;
* `cycle_root`: every block edge at the root has the root's menu mask;
* `cycle_return`: some blocking walk root -> host in the root direction
  (in the construction: root -> wedge -> host);
* `bridge`: a two-vertex block has a menu panel mask, in one of its two
  orientations, repaired by some blocking walk (through its wedge). -/
structure RepairWalks (a : AssemblyData frame) : Prop where
  cycle_ordinary : ∀ (C : {B : Finset V // IsCycleBlock frame.graph B}) (u v : V)
    (hu : u ∈ C.val) (hv : v ∈ C.val), u ≠ a.orders.roots.root C →
    frame.graph.Adj u v →
    (a.orders.blockOrders.numbering C).number ⟨u, hu⟩ <
      (a.orders.blockOrders.numbering C).number ⟨v, hv⟩ →
    F (a.plate (.inl u)) (a.plate (.inl v)) ⊆ {ordinaryDir (frame.rectangle u).normal}
  cycle_root : ∀ (C : {B : Finset V // IsCycleBlock frame.graph B}) (v : V),
    v ∈ C.val → frame.graph.Adj (a.orders.roots.root C) v →
    F (a.plate (.inl (a.orders.roots.root C))) (a.plate (.inl v)) ⊆
      {rootDir (frame.rectangle (a.orders.roots.root C)).normal}
  cycle_return : ∀ C : {B : Finset V // IsCycleBlock frame.graph B},
    Walk (Blocks (actualMasks a.plate)
        (dirToRay (rootDir (frame.rectangle (a.orders.roots.root C)).normal)))
      (Sum.inl (a.orders.roots.root C)) (Sum.inl (a.orders.roots.host C))
  bridge : ∀ B ∈ blocks frame.graph, ¬ 3 ≤ B.card →
    ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ ∃ d : Dir,
      F (a.plate (.inl u)) (a.plate (.inl v)) ⊆ {d} ∧
      Walk (Blocks (actualMasks a.plate) (dirToRay d)) (Sum.inl u) (Sum.inl v)

theorem cycle_block_strong (a : AssemblyData frame) (h : RepairWalks a)
    (C : {B : Finset V // IsCycleBlock frame.graph B}) :
    ∀ d, TerminalStrong (Blocks (actualMasks a.plate) d)
      ((Sum.inl : V → a.Part) '' (C.val : Set V)) := by
  classical
  have hnx := root_normal_ne_x a C
  have key := typeB_six_strong_of_return
    (blockSTOrder (W := Fin (numBlocks frame.graph)) frame.graph
      (a.orders.blockOrders.numbering C) (a.orders.roots.edge C))
    (actualMasks a.plate) (actualMasks_antisymmetric a.plate)
    (partColor frame)
    (dirToRay (rootDir (frame.rectangle (a.orders.roots.root C)).normal))
  apply key
  · cases hn : (frame.rectangle (a.orders.roots.root C)).normal with
    | x => exact (hnx hn).elim
    | y => left; rfl
    | z => right; rfl
  · rintro x y ⟨_, _, hxK, _, ⟨u, v, hu, hv, huv, rfl, rfl⟩, hlt⟩
    have hlt' : (a.orders.blockOrders.numbering C).number ⟨u, hu⟩ <
        (a.orders.blockOrders.numbering C).number ⟨v, hv⟩ := by
      have h2 := hlt
      rw [blockSTOrder_rank, blockSTOrder_rank, blockRank_inl _ _ hu,
        blockRank_inl _ _ hv] at h2
      exact h2
    have hur : u ≠ a.orders.roots.root C := fun he => hxK (by rw [he])
    rw [ordinaryRay_partColor]
    exact actualMasks_sub_singleton a.plate _ _ _
      (h.cycle_ordinary C u v hu hv hur huv hlt')
  · rintro x _ _ ⟨u, v, _, hv, huv, he, rfl⟩
    obtain rfl := Sum.inl.inj he
    exact actualMasks_sub_singleton a.plate _ _ _ (h.cycle_root C v hv huv)
  · exact h.cycle_return C

/-- Layer 1: block-by-block repair data on the ACTUAL final masks gives the
exact Prop consumed by `UpperBound.exists_design_of_realized`. -/
theorem blockMasksRealized_of_repairWalks (a : AssemblyData frame) (h : RepairWalks a) :
    BlockMasksRealized a := by
  classical
  intro B d
  by_cases hc : 3 ≤ B.val.card
  · exact cycle_block_strong a h ⟨B.val, (mem_blocks frame.graph).mp B.property, hc⟩ d
  · obtain ⟨u, hu, v, hv, hne, e, hmask, hwalk⟩ := h.bridge B.val B.property hc
    have hcard : B.val.card = 2 := by
      have h2 := ((mem_blocks frame.graph).mp B.property).card_ge_two frame.graph
      omega
    have hB : ({u, v} : Finset V) = B.val := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · rw [hcard, Finset.card_pair hne]
    have hmem : ∀ x : a.Part, x ∈ (Sum.inl : V → a.Part) '' (B.val : Set V) →
        x ∈ ({Sum.inl u, Sum.inl v} : Set a.Part) := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : z ∈ ({u, v} : Finset V) := by
        rw [hB]
        exact hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with rfl | rfl <;> simp
    intro x y hx hy
    exact pair_six_strong a.plate hmask hwalk d x y (hmem x hx) (hmem y hy)

end Layer1

/-! ## The actual host assignment of each block index

`GlueGeom.rootPluginHosts`/`bridgePluginHosts` are tactic-built case trees;
the three lemmas below read off the only facts needed from them. -/

section Hosts

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem axis_cases_eq {α : Sort*} (Q : α → Prop) (t : Axis)
    (A : t = Axis.x → α) (B : t = Axis.y → α) (C : t = Axis.z → α)
    (hA : ∀ e, Q (A e)) (hB : ∀ e, Q (B e)) (hC : ∀ e, Q (C e)) :
    Q (Axis.casesOn (motive := fun n => t = n → α) t A B C rfl) := by
  have key : ∀ (n : Axis) (e : t = n),
      Q (Axis.casesOn (motive := fun n => t = n → α) n A B C e) := by
    intro n e
    cases n
    · exact hA e
    · exact hB e
    · exact hC e
  exact key t rfl

/-- The `cases h : e` tactic wraps each branch in an `Eq.ndrec` along an
equation between constructors; eliminate it. -/
theorem ndrec_ind {α : Sort*} (Q : α → Prop) {t c d : Axis} (f : t = c → α)
    (pf : c = d) (e : t = d) (hf : Q (f (e.trans pf.symm))) :
    Q (Eq.ndrec (motive := fun x => t = x → α) f pf e) := by
  subst pf
  exact hf

theorem ite_ind {α : Sort*} (Q : α → Prop) (c : Prop) [Decidable c] (x y : α)
    (hx : Q x) (hy : Q y) : Q (if c then x else y) := by
  split_ifs <;> assumption

/-- A root plugin keeps (root, host) in this order and its panel ray is the
root ray. -/
theorem rootPluginHosts_ind (frame : EndpointFrame V) (k h : V)
    (he : frame.graph.Adj k h) (hk : (frame.rectangle k).normal ≠ .x)
    (Q : PluginHosts frame → Prop)
    (hQ : ∀ kind hf hs, PluginKind.firstFree kind = rootDir (frame.rectangle k).normal →
      Q ⟨kind, k, h, he, hf, hs⟩) :
    Q (rootPluginHosts frame k h he hk) := by
  have hn := ((frame.adjacency k h).mp he).1
  unfold rootPluginHosts
  refine axis_cases_eq Q _ _ _ _ ?_ ?_ ?_
  · intro e
    exact (hk e).elim
  · intro e
    refine ndrec_ind Q _ _ _ ?_
    refine axis_cases_eq Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact ndrec_ind Q _ _ _ (hQ _ _ _ (congrArg rootDir e).symm)
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      exact ndrec_ind Q _ _ _ (hQ _ _ _ (congrArg rootDir e).symm)
  · intro e
    refine ndrec_ind Q _ _ _ ?_
    refine axis_cases_eq Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact ndrec_ind Q _ _ _ (hQ _ _ _ (congrArg rootDir e).symm)
    · intro e2
      exact ndrec_ind Q _ _ _ (hQ _ _ _ (congrArg rootDir e).symm)
    · intro e2
      exact (hn (e.trans e2.symm)).elim

/-- A bridge plugin's two hosts are the two given endpoints, in some order. -/
theorem bridgePluginHosts_ind (frame : EndpointFrame V) (roots : Finset V) (u v : V)
    (he : frame.graph.Adj u v) (Q : PluginHosts frame → Prop)
    (h1 : ∀ kind hf hs, Q ⟨kind, u, v, he, hf, hs⟩)
    (h2 : ∀ kind hf hs, Q ⟨kind, v, u, he.symm, hf, hs⟩) :
    Q (bridgePluginHosts frame roots u v he) := by
  have hn := ((frame.adjacency u v).mp he).1
  unfold bridgePluginHosts
  refine axis_cases_eq Q _ _ _ _ ?_ ?_ ?_
  · intro e
    refine ndrec_ind Q _ _ _ ?_
    refine axis_cases_eq Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      exact ndrec_ind Q _ _ _ (h1 _ _ _)
    · intro e2
      exact ndrec_ind Q _ _ _ (ite_ind Q _ _ _ (h2 _ _ _) (h1 _ _ _))
  · intro e
    refine ndrec_ind Q _ _ _ ?_
    refine axis_cases_eq Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact ndrec_ind Q _ _ _ (h2 _ _ _)
    · intro e2
      exact (hn (e.trans e2.symm)).elim
    · intro e2
      exact ndrec_ind Q _ _ _ (ite_ind Q _ _ _ (h2 _ _ _) (h2 _ _ _))
  · intro e
    refine ndrec_ind Q _ _ _ ?_
    refine axis_cases_eq Q _ _ _ _ ?_ ?_ ?_
    · intro e2
      exact ndrec_ind Q _ _ _ (ite_ind Q _ _ _ (h1 _ _ _) (h2 _ _ _))
    · intro e2
      exact ndrec_ind Q _ _ _ (ite_ind Q _ _ _ (h1 _ _ _) (h1 _ _ _))
    · intro e2
      exact (hn (e.trans e2.symm)).elim

theorem selected_root_normal_ne_x (frame : EndpointFrame V)
    (roots : RootSelection frame.graph (frameColor frame))
    (C : {B : Finset V // IsCycleBlock frame.graph B}) :
    (frame.rectangle (roots.root C)).normal ≠ .x := by
  intro hx
  have hr : roots.root C ∈ roots.selected :=
    (roots.exact_one C _ (roots.root_mem C)).mpr rfl
  apply roots.not_X _ hr
  simp [GlueGeom.frameColor, hx, GlueGeom.axisColor]

/-- Cycle block: the indexed hosts are exactly Order's (root, host), and the
plugin's panel ray is the root ray. -/
theorem blockPluginHosts_cycle (frame : EndpointFrame V)
    (roots : RootSelection frame.graph (frameColor frame))
    (C : {B : Finset V // IsCycleBlock frame.graph B}) :
    (blockPluginHosts frame roots ⟨C.val, (mem_blocks frame.graph).mpr C.property.1⟩).first
        = roots.root C ∧
    (blockPluginHosts frame roots ⟨C.val, (mem_blocks frame.graph).mpr C.property.1⟩).second
        = roots.host C ∧
    (blockPluginHosts frame roots ⟨C.val, (mem_blocks frame.graph).mpr C.property.1⟩).kind.firstFree
        = rootDir (frame.rectangle (roots.root C)).normal := by
  have hE : blockPluginHosts frame roots ⟨C.val, (mem_blocks frame.graph).mpr C.property.1⟩ =
      rootPluginHosts frame (roots.root C) (roots.host C) (roots.edge C)
        (selected_root_normal_ne_x frame roots C) := by
    unfold blockPluginHosts
    exact dif_pos C.property.2
  rw [hE]
  exact rootPluginHosts_ind frame _ _ _ _
    (fun p => p.first = roots.root C ∧ p.second = roots.host C ∧
      p.kind.firstFree = rootDir (frame.rectangle (roots.root C)).normal)
    (fun _ _ _ hfree => ⟨rfl, rfl, hfree⟩)

/-- Two-vertex block: both indexed hosts lie in the block. -/
theorem blockPluginHosts_bridge (frame : EndpointFrame V)
    (roots : RootSelection frame.graph (frameColor frame))
    (B : KeyBlock frame) (hc : ¬ 3 ≤ B.val.card) :
    (blockPluginHosts frame roots B).first ∈ B.val ∧
      (blockPluginHosts frame roots B).second ∈ B.val := by
  have h0 : ∃ u ∈ B.val, ∃ v ∈ B.val, frame.graph.Adj u v :=
    exists_adj_in_connected_finset frame.graph
      (((mem_blocks frame.graph).mp B.property).connected frame.graph)
      (((mem_blocks frame.graph).mp B.property).card_ge_two frame.graph)
  have hE : blockPluginHosts frame roots B =
      bridgePluginHosts frame roots.selected (Classical.choose h0)
        (Classical.choose (Classical.choose_spec h0).2)
        (Classical.choose_spec (Classical.choose_spec h0).2).2 := by
    unfold blockPluginHosts
    exact dif_neg hc
  rw [hE]
  exact bridgePluginHosts_ind frame _ _ _ _
    (fun p => p.first ∈ B.val ∧ p.second ∈ B.val)
    (fun _ _ _ => ⟨(Classical.choose_spec h0).1,
      (Classical.choose_spec (Classical.choose_spec h0).2).1⟩)
    (fun _ _ _ => ⟨(Classical.choose_spec (Classical.choose_spec h0).2).1,
      (Classical.choose_spec h0).1⟩)

theorem hosts_blockKey {frame : EndpointFrame V} (a : AssemblyData frame)
    (B : KeyBlock frame) :
    a.hosts (blockKeyEquiv frame B) = blockPluginHosts frame a.orders.roots B := by
  unfold AssemblyData.hosts indexedPluginHosts
  rw [Equiv.symm_apply_apply]

end Hosts

/-! ## Layer 2: the menu statement on the actual hosts and wedges -/

section Layer2

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- "Actual mask = menu mask", block by block, for the final plates of `a`.
The wedge of key index `w` is the part `.inr w`; its hosts and plugin kind are
`a.hosts w`, i.e. `indexedPluginHosts frame a.orders.roots w`.

* `cycle_ordinary`, `cycle_root`: as in `RepairWalks`;
* `row`: the menu row of the plugin of index `w` on its two final hosts and
  its final wedge (`MenuRow`: the hosts' joint blocks the five non-menu rays,
  and the wedge blocks the menu ray after the first host and before the
  second). For cycle blocks the panel part is the root-host instance of
  `cycle_root`. -/
structure MenuMasks (a : AssemblyData frame) : Prop where
  cycle_ordinary : ∀ (C : {B : Finset V // IsCycleBlock frame.graph B}) (u v : V)
    (hu : u ∈ C.val) (hv : v ∈ C.val), u ≠ a.orders.roots.root C →
    frame.graph.Adj u v →
    (a.orders.blockOrders.numbering C).number ⟨u, hu⟩ <
      (a.orders.blockOrders.numbering C).number ⟨v, hv⟩ →
    F (a.plate (.inl u)) (a.plate (.inl v)) ⊆ {ordinaryDir (frame.rectangle u).normal}
  cycle_root : ∀ (C : {B : Finset V // IsCycleBlock frame.graph B}) (v : V),
    v ∈ C.val → frame.graph.Adj (a.orders.roots.root C) v →
    F (a.plate (.inl (a.orders.roots.root C))) (a.plate (.inl v)) ⊆
      {rootDir (frame.rectangle (a.orders.roots.root C)).normal}
  row : ∀ w, MenuRow (a.hosts w).kind (a.plate (.inl (a.hosts w).first))
    (a.plate (.inl (a.hosts w).second)) (a.plate (.inr w))

theorem repairWalks_of_menuMasks (a : AssemblyData frame) (m : MenuMasks a) :
    RepairWalks a where
  cycle_ordinary := m.cycle_ordinary
  cycle_root := m.cycle_root
  cycle_return := by
    intro C
    have hr := m.row (blockKeyEquiv frame ⟨C.val, (mem_blocks frame.graph).mpr C.property.1⟩)
    have hw := wedge_walk a.plate hr.wedge_in hr.wedge_out
    obtain ⟨h1, h2, h3⟩ := blockPluginHosts_cycle frame a.orders.roots C
    rw [hosts_blockKey, h1, h2, h3] at hw
    exact hw
  bridge := by
    intro B hB hc
    have hr := m.row (blockKeyEquiv frame ⟨B, hB⟩)
    have hw := wedge_walk a.plate hr.wedge_in hr.wedge_out
    have hp := hr.panel
    obtain ⟨h1, h2⟩ := blockPluginHosts_bridge frame a.orders.roots ⟨B, hB⟩ hc
    rw [hosts_blockKey] at hw hp
    exact ⟨_, h1, _, h2, (blockPluginHosts frame a.orders.roots ⟨B, hB⟩).edge.ne, _, hp, hw⟩

/-- The exact-equality form of the panel masks is of course sufficient. -/
theorem MenuMasks.of_eq (a : AssemblyData frame)
    (hord : ∀ (C : {B : Finset V // IsCycleBlock frame.graph B}) (u v : V)
      (hu : u ∈ C.val) (hv : v ∈ C.val), u ≠ a.orders.roots.root C →
      frame.graph.Adj u v →
      (a.orders.blockOrders.numbering C).number ⟨u, hu⟩ <
        (a.orders.blockOrders.numbering C).number ⟨v, hv⟩ →
      F (a.plate (.inl u)) (a.plate (.inl v)) = {ordinaryDir (frame.rectangle u).normal})
    (hroot : ∀ (C : {B : Finset V // IsCycleBlock frame.graph B}) (v : V),
      v ∈ C.val → frame.graph.Adj (a.orders.roots.root C) v →
      F (a.plate (.inl (a.orders.roots.root C))) (a.plate (.inl v)) =
        {rootDir (frame.rectangle (a.orders.roots.root C)).normal})
    (hpanel : ∀ w, F (a.plate (.inl (a.hosts w).first))
      (a.plate (.inl (a.hosts w).second)) = {(a.hosts w).kind.firstFree})
    (hwedge : ∀ w, ExactWedgeRow (a.hosts w).kind (a.plate (.inl (a.hosts w).first))
      (a.plate (.inl (a.hosts w).second)) (a.plate (.inr w))) :
    MenuMasks a where
  cycle_ordinary := fun C u v hu hv hur huv hlt => (hord C u v hu hv hur huv hlt).subset
  cycle_root := fun C v hv huv => (hroot C v hv huv).subset
  row := fun w => MenuRow.of_exact (hpanel w) (hwedge w)

/-- The remaining obligation in its most local form. For each menu pair of
FINAL plates it asks only for some local gadget plates, literally contained
box-by-box in the final plates (`GlueGeom.BoxesEmbed`), whose LOCAL masks
block the required rays. No statement about the whole final plates' freedom,
about foreign material, or about any lock is needed.
For `hrow`, `placedPlugin_menuRow` / `rawPlugin_menuRow` supply the local
`MenuRow` of every one of the seven plugin kinds unconditionally. -/
theorem menuMasks_of_embeds (a : AssemblyData frame)
    (hord : ∀ (C : {B : Finset V // IsCycleBlock frame.graph B}) (u v : V)
      (hu : u ∈ C.val) (hv : v ∈ C.val), u ≠ a.orders.roots.root C →
      frame.graph.Adj u v →
      (a.orders.blockOrders.numbering C).number ⟨u, hu⟩ <
        (a.orders.blockOrders.numbering C).number ⟨v, hv⟩ →
      ∃ p q : Plate, (∀ b ∈ p.boxes, b ∈ (a.plate (.inl u)).boxes) ∧
        (∀ b ∈ q.boxes, b ∈ (a.plate (.inl v)).boxes) ∧
        F p q ⊆ {ordinaryDir (frame.rectangle u).normal})
    (hroot : ∀ (C : {B : Finset V // IsCycleBlock frame.graph B}) (v : V),
      v ∈ C.val → frame.graph.Adj (a.orders.roots.root C) v →
      ∃ p q : Plate,
        (∀ b ∈ p.boxes, b ∈ (a.plate (.inl (a.orders.roots.root C))).boxes) ∧
        (∀ b ∈ q.boxes, b ∈ (a.plate (.inl v)).boxes) ∧
        F p q ⊆ {rootDir (frame.rectangle (a.orders.roots.root C)).normal})
    (hrow : ∀ w, ∃ pf ps pw : Plate, MenuRow (a.hosts w).kind pf ps pw ∧
      (∀ b ∈ pf.boxes, b ∈ (a.plate (.inl (a.hosts w).first)).boxes) ∧
      (∀ b ∈ ps.boxes, b ∈ (a.plate (.inl (a.hosts w).second)).boxes) ∧
      (∀ b ∈ pw.boxes, b ∈ (a.plate (.inr w)).boxes)) :
    MenuMasks a where
  cycle_ordinary := by
    intro C u v hu hv hur huv hlt
    obtain ⟨p, q, hp, hq, hF⟩ := hord C u v hu hv hur huv hlt
    exact sub_singleton_of_boxes hp hq hF
  cycle_root := by
    intro C v hv huv
    obtain ⟨p, q, hp, hq, hF⟩ := hroot C v hv huv
    exact sub_singleton_of_boxes hp hq hF
  row := by
    intro w
    obtain ⟨pf, ps, pw, hr, hf, hs, hw⟩ := hrow w
    exact hr.of_boxes hf hs hw

/-- Layer 2: the menu statement on the same hosts/orders gives the Prop that
`UpperBound.exists_design_of_realized` consumes. -/
theorem blockMasksRealized_of_menuMasks (a : AssemblyData frame) (m : MenuMasks a) :
    BlockMasksRealized a :=
  blockMasksRealized_of_repairWalks a (repairWalks_of_menuMasks a m)

end Layer2

/-! ## Family versions, on one shared `ConstructionFamily` -/

def RepairWalkRealization (A : ConstructionFamily) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected), RepairWalks (A V frame hG)

def MenuMaskRealization (A : ConstructionFamily) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected), MenuMasks (A V frame hG)

theorem blockMaskRealization_of_repairWalks (A : ConstructionFamily)
    (h : RepairWalkRealization A) : BlockMaskRealization A :=
  fun V _ _ _ frame hG => blockMasksRealized_of_repairWalks _ (h V frame hG)

theorem blockMaskRealization_of_menuMasks (A : ConstructionFamily)
    (h : MenuMaskRealization A) : BlockMaskRealization A :=
  fun V _ _ _ frame hG => blockMasksRealized_of_menuMasks _ (h V frame hG)

end

end GlueMaskRealize
end Conj1

#print axioms Conj1.GlueMaskRealize.typeB_six_strong_of_return
#print axioms Conj1.GlueMaskRealize.blockMasksRealized_of_repairWalks
#print axioms Conj1.GlueMaskRealize.blockPluginHosts_cycle
#print axioms Conj1.GlueMaskRealize.blockPluginHosts_bridge
#print axioms Conj1.GlueMaskRealize.blockMasksRealized_of_menuMasks
#print axioms Conj1.GlueMaskRealize.blockMaskRealization_of_repairWalks
#print axioms Conj1.GlueMaskRealize.blockMaskRealization_of_menuMasks
#print axioms Conj1.GlueMaskRealize.MenuMasks.of_eq
#print axioms Conj1.GlueMaskRealize.menuMasks_of_embeds
#print axioms Conj1.GlueMaskRealize.rawPlugin_menuRow
#print axioms Conj1.GlueMaskRealize.placedPlugin_menuRow
#print axioms Conj1.GlueMaskRealize.menuRow_of_placedPlugin_embeds
