import Mathlib
import Conj1.Model

/-!
# Separation, Restriction, Key Hand Rule, and Local Lock Obstructions

This module proves the general separation and locking consequences in the binding
model (`Conj1.Model`):
1. **Restriction lemma** (`Separable.restrict`): any nonempty subset of a
   separable plate family remains separable with the same geometry.
2. **Local cuts and separation criteria**: every nontrivial split of a separable
   assembly induces a local cut `CutFree` along its first positive segment
   (`Separable.has_local_cut`), pairs have a unique first separation event
   (`Separable.pair_first_separation`), and straight-ray separation is
   characterized by boxes (`plate_ray_free_iff_boxes`) and open fibres
   (`plate_ray_free_iff_fibres`).
3. **Hand rule & keys removable first**: disjointness of `FrontRegion` from all
   other solids implies full-ray collision freedom along `d`, places `d` in
   `FreeRays` (identifying `d` as the unique free ray and unique visible side
   when `(FreeRays).card = 1`), and lets all keys be peeled off first in any
   order, one at a time, straight along their free ray (`KeysFirstSeparable`,
   `keys_removable_first`, `separable_iff_separable_sdiff_keys`).
4. **Local lock obstructions**: `d ∉ F p q` is equivalent to an immediate
   collision on an open interval `(0, η)` (`not_locallyFree_iff_immediateCollision`),
   so under `LocalLock` every nonempty non-key group omitting a non-key has an
   immediate collision in every ray (`localLock_nonkey_group_immediate_collision`)
   and cannot start any admissible `AxisPath` (`localLock_no_nonkey_polyline`).
-/

namespace Conj1

/-! ## 1. Elementary geometry, boxes, and displacements -/

theorem Axis.tangent_ne (a : Axis) (j : Fin 2) : a.tangent j ≠ a := by
  cases a <;> fin_cases j <;> decide

theorem Axis.tangent_zero_ne_one (a : Axis) : a.tangent 0 ≠ a.tangent 1 := by
  cases a <;> decide

theorem Axis.eq_tangent_of_ne {a c : Axis} (hc : c ≠ a) :
    c = a.tangent 0 ∨ c = a.tangent 1 := by
  revert hc
  cases a <;> cases c <;> decide

theorem Dir.sign_eq_one_or_neg_one (d : Dir) : d.sign = 1 ∨ d.sign = -1 := by
  cases d <;> simp [Dir.sign]

private theorem ite_True {α : Type*} {h : Decidable True} (a b : α) :
    (@ite α True h a b) = a := by
  cases h with
  | isTrue _ => rfl
  | isFalse hf => exact False.elim (hf trivial)

private theorem ite_neg_one_eq_one {α : Type*} (a b : α) :
    (if (-1 : ℝ) = 1 then a else b) = b := if_neg (by norm_num)

theorem Dir.displacement_apply (d : Dir) (t : ℝ) (a : Axis) :
    d.displacement t a = if a = d.axis then t * d.sign else 0 := by
  change t * d.vec a = if a = d.axis then t * d.sign else 0
  dsimp only [Dir.vec]
  split_ifs <;> ring

@[simp] theorem Dir.displacement_axis (d : Dir) (t : ℝ) :
    d.displacement t d.axis = t * d.sign := by
  simp [Dir.displacement_apply]

theorem Dir.displacement_of_ne (d : Dir) (t : ℝ) {a : Axis} (ha : a ≠ d.axis) :
    d.displacement t a = 0 := by
  simp [Dir.displacement_apply, ha]

theorem Dir.displacement_add (d : Dir) (s t : ℝ) :
    d.displacement (s + t) = d.displacement s + d.displacement t := by
  simp [Dir.displacement, add_smul]

theorem Rect.extrude_pos (r : Rect) (a : Axis) (s h : ℝ) (hh : 0 < h) (c : Axis) :
    (r.extrude a s h hh.le).lo c < (r.extrude a s h hh.le).hi c := by
  dsimp only [Rect.extrude]
  split_ifs <;> linarith [r.positive 0, r.positive 1]

theorem Plate.boxes_pos (p : Plate) {b : Box} (hb : b ∈ p.boxes) (c : Axis) :
    b.lo c < b.hi c := by
  rw [Plate.boxes, List.mem_map] at hb
  rcases hb with ⟨r, _, rfl⟩
  exact r.extrude_pos p.normal p.support p.halfThickness p.thickness_pos c

theorem Box.openSet_subset_closed (b : Box) : b.openSet ⊆ b.closed :=
  fun _ hx c => ⟨(hx c).1.le, (hx c).2.le⟩

theorem Box.isOpen_openSet (b : Box) : IsOpen b.openSet := by
  have heq : b.openSet =
      ({x : Point | b.lo Axis.x < x Axis.x} ∩ {x : Point | x Axis.x < b.hi Axis.x}) ∩
      (({x : Point | b.lo Axis.y < x Axis.y} ∩ {x : Point | x Axis.y < b.hi Axis.y}) ∩
       ({x : Point | b.lo Axis.z < x Axis.z} ∩ {x : Point | x Axis.z < b.hi Axis.z})) := by
    ext x
    simp only [Box.openSet, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨h Axis.x, h Axis.y, h Axis.z⟩
    · intro h c
      cases c <;> [exact h.1; exact h.2.1; exact h.2.2]
  rw [heq]
  exact ((isOpen_lt continuous_const (continuous_apply Axis.x)).inter
      (isOpen_lt (continuous_apply Axis.x) continuous_const)).inter
    (((isOpen_lt continuous_const (continuous_apply Axis.y)).inter
        (isOpen_lt (continuous_apply Axis.y) continuous_const)).inter
      ((isOpen_lt continuous_const (continuous_apply Axis.z)).inter
        (isOpen_lt (continuous_apply Axis.z) continuous_const)))

theorem Plate.openSet_subset_interior_solid (p : Plate) {b : Box} (hb : b ∈ p.boxes) :
    b.openSet ⊆ interior p.solid :=
  interior_maximal
    (fun _ hx => ⟨b, hb, b.openSet_subset_closed hx⟩)
    b.isOpen_openSet

private theorem exists_mem_open_inter_of_lt {a b : Box}
    (h : ∀ c : Axis, max (a.lo c) (b.lo c) < min (a.hi c) (b.hi c)) :
    ∃ x : Point, x ∈ a.openSet ∧ x ∈ b.openSet := by
  refine ⟨fun c => (max (a.lo c) (b.lo c) + min (a.hi c) (b.hi c)) / 2, ?_, ?_⟩
  · intro c
    have hc := h c
    have h1 : a.lo c ≤ max (a.lo c) (b.lo c) := le_max_left _ _
    have h2 : min (a.hi c) (b.hi c) ≤ a.hi c := min_le_left _ _
    constructor <;> linarith
  · intro c
    have hc := h c
    have h1 : b.lo c ≤ max (a.lo c) (b.lo c) := le_max_right _ _
    have h2 : min (a.hi c) (b.hi c) ≤ b.hi c := min_le_right _ _
    constructor <;> linarith

theorem Plate.not_solid_of_mem_openBox_of_not_collision {p q : Plate}
    (hnc : ¬ Collision p q 0) {b : Box} (hb : b ∈ q.boxes) {z : Point}
    (hz : z ∈ b.openSet) : z ∉ p.solid := by
  rintro ⟨a, ha, hza⟩
  apply hnc
  have hpos := Plate.boxes_pos p ha
  have hmax : ∀ c : Axis, max (a.lo c) (b.lo c) < min (a.hi c) (b.hi c) := by
    intro c
    have h1 := hza c
    have h2 := hz c
    have h3 := hpos c
    exact lt_min (max_lt h3 (lt_of_lt_of_le h2.1 h1.2))
      (max_lt (lt_of_le_of_lt h1.1 h2.2) (lt_trans h2.1 h2.2))
  obtain ⟨w, hw1, hw2⟩ := exists_mem_open_inter_of_lt hmax
  refine ⟨a, ha, b, hb, w, ?_, hw2⟩
  simpa [Box.mem_open_translate] using hw1

private theorem exists_mem_Ioo_notMem_finset {lo hi : ℝ} (hlt : lo < hi) (bad : Finset ℝ) :
    ∃ v : ℝ, lo < v ∧ v < hi ∧ v ∉ bad := by
  classical
  let q : ℝ := ((bad.card : ℝ) + 2)⁻¹
  have hq_pos : 0 < q := inv_pos.mpr (by positivity)
  have hq : ((bad.card : ℝ) + 2) * q = 1 := mul_inv_cancel₀ (by positivity)
  let f : ℕ → ℝ := fun n => lo + (hi - lo) * ((n : ℝ) + 1) * q
  have hinj : Function.Injective f := by
    intro m n hmn
    have h1 : (hi - lo) * q ≠ 0 := ne_of_gt (mul_pos (sub_pos.mpr hlt) hq_pos)
    have hdiff : ((m : ℝ) - (n : ℝ)) * ((hi - lo) * q) = 0 := by
      dsimp only [f] at hmn
      linarith
    have hmn0 : (m : ℝ) - (n : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_right h1
    exact Nat.cast_injective (sub_eq_zero.mp hmn0)
  let pts : Finset ℝ := (Finset.range (bad.card + 1)).image f
  have hcard : pts.card = bad.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hex : ∃ v ∈ pts, v ∉ bad := by
    by_contra hn
    have hsub : pts ⊆ bad := by
      intro v hv
      by_contra hvbad
      exact hn ⟨v, hv, hvbad⟩
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨v, hvpts, hvbad⟩ := hex
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hvpts
  have hnlt : (n : ℝ) + 1 < (bad.card : ℝ) + 2 := by
    have hnc : n < bad.card + 1 := Finset.mem_range.mp hn
    exact_mod_cast (by omega : n + 1 < bad.card + 2)
  refine ⟨f n, ?_, ?_, hvbad⟩
  · dsimp only [f]
    have hpos : 0 < (hi - lo) * ((n : ℝ) + 1) * q := by positivity
    linarith
  · dsimp only [f]
    have hmul : ((n : ℝ) + 1) * q < 1 := by nlinarith
    have hstep : (hi - lo) * (((n : ℝ) + 1) * q) < hi - lo := by nlinarith
    linarith

private theorem list_min_pos (l : List ℝ) (h : ∀ x ∈ l, 0 < x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ l, δ ≤ x := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ hx => by cases hx⟩
  | cons a t ih =>
    obtain ⟨δ, hδ, ht⟩ := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    have ha : 0 < a := h a (List.mem_cons.mpr (Or.inl rfl))
    refine ⟨min a δ, lt_min ha hδ, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ht x hxt)

private theorem list_window {α : Type*} (l : List α) (Q : α → ℝ → Prop)
    (h : ∀ x ∈ l, ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η → Q x t) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η → ∀ x ∈ l, Q x t := by
  induction l with
  | nil => exact ⟨1, one_pos, fun _ _ _ _ hx => by cases hx⟩
  | cons a t ih =>
    obtain ⟨ηa, hηa, hQa⟩ := h a (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨ηt, hηt, hQt⟩ := ih (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    refine ⟨min ηa ηt, lt_min hηa hηt, ?_⟩
    intro s hs hslt x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hQa s hs (lt_of_lt_of_le hslt (min_le_left _ _))
    · exact hQt s hs (lt_of_lt_of_le hslt (min_le_right _ _)) x hxt

/-! ## 2. AxisPath utilities: straight rays, first segments, and path reversal -/

def AxisPath.straight (d : Dir) : AxisPath where
  segments := []
  finalDirection := d

@[simp] theorem AxisPath.firstDirection_straight (d : Dir) :
    (AxisPath.straight d).firstDirection = d := rfl

@[simp] theorem AxisPath.mem_trace_straight (d : Dir) (u : Point) :
    u ∈ (AxisPath.straight d).trace ↔ ∃ t : ℝ, 0 ≤ t ∧ u = d.displacement t := by
  simp only [AxisPath.trace, AxisPath.straight, prefixTrace, prefixEnd, zero_add,
    Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨0, le_rfl, (Dir.displacement_zero d).symm⟩
    · exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact Or.inr ⟨t, ht, rfl⟩

theorem AxisPath.firstDirection_trace (γ : AxisPath) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 ≤ t → t ≤ η →
      γ.firstDirection.displacement t ∈ γ.trace := by
  cases hseg : γ.segments with
  | nil =>
    refine ⟨1, one_pos, ?_⟩
    intro t ht _
    right
    refine ⟨t, ht, ?_⟩
    simp [AxisPath.firstDirection, hseg, prefixEnd]
  | cons s ss =>
    refine ⟨s.length, s.length_pos, ?_⟩
    intro t ht hle
    left
    rw [hseg]
    left
    refine ⟨t, ht, hle, ?_⟩
    simp [AxisPath.firstDirection, hseg]

theorem AxisPath.mem_trace_zero (γ : AxisPath) : (0 : Point) ∈ γ.trace := by
  obtain ⟨η, hη, h⟩ := γ.firstDirection_trace
  simpa [Dir.displacement_zero] using h 0 le_rfl hη.le

def AxisSegment.neg (s : AxisSegment) : AxisSegment where
  direction := -s.direction
  length := s.length
  length_pos := s.length_pos

@[simp] theorem AxisSegment.offset_neg (s : AxisSegment) :
    s.neg.offset = -s.offset := by
  simp [AxisSegment.offset, AxisSegment.neg]

def AxisPath.neg (γ : AxisPath) : AxisPath where
  segments := γ.segments.map AxisSegment.neg
  finalDirection := -γ.finalDirection

@[simp] theorem prefixEnd_map_neg (ss : List AxisSegment) :
    prefixEnd (ss.map AxisSegment.neg) = -prefixEnd ss := by
  induction ss with
  | nil => simp [prefixEnd]
  | cons s ss ih =>
    simp only [List.map_cons, prefixEnd, AxisSegment.offset_neg, ih, neg_add]

theorem mem_prefixTrace_map_neg (ss : List AxisSegment) (u : Point) :
    u ∈ prefixTrace (ss.map AxisSegment.neg) ↔ -u ∈ prefixTrace ss := by
  induction ss generalizing u with
  | nil =>
    simp only [List.map_nil, prefixTrace, Set.mem_singleton_iff, neg_eq_zero]
  | cons s ss ih =>
    simp only [List.map_cons, prefixTrace, Set.mem_union, Set.mem_setOf_eq,
      AxisSegment.offset_neg]
    constructor
    · rintro (⟨t, ht0, htl, rfl⟩ | htail)
      · exact Or.inl ⟨t, ht0, htl, by simp [AxisSegment.neg]⟩
      · right
        rw [ih] at htail
        have heq : -(u - -s.offset) = -u - s.offset := by abel
        rwa [heq] at htail
    · rintro (⟨t, ht0, htl, htu⟩ | htail)
      · left
        refine ⟨t, ht0, htl, ?_⟩
        have hneg := congrArg Neg.neg htu
        simpa [AxisSegment.neg] using hneg
      · right
        rw [ih]
        have heq : -(u - -s.offset) = -u - s.offset := by abel
        rwa [heq]

@[simp] theorem AxisPath.mem_trace_neg (γ : AxisPath) (u : Point) :
    u ∈ γ.neg.trace ↔ -u ∈ γ.trace := by
  simp only [AxisPath.trace, AxisPath.neg, Set.mem_union, Set.mem_setOf_eq,
    mem_prefixTrace_map_neg, prefixEnd_map_neg, Dir.displacement_neg]
  constructor
  · rintro (h | ⟨t, ht, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, ht, by abel⟩
  · rintro (h | ⟨t, ht, hu⟩)
    · exact Or.inl h
    · right
      refine ⟨t, ht, ?_⟩
      have hneg := congrArg Neg.neg hu
      rw [neg_neg] at hneg
      rw [hneg]
      abel

theorem wholeMotionFree_mono {P : Type*} [DecidableEq P]
    {plates : P → Plate} {S S' T T' : Finset P} {γ : AxisPath}
    (hS : S' ⊆ S) (hT : T' ⊆ T) (h : WholeMotionFree plates S T γ) :
    WholeMotionFree plates S' T' γ :=
  fun p hp q hq u hu => h p (hS hp) q (hT hq) u hu

theorem wholeMotionFree_symm {P : Type*} [DecidableEq P]
    {plates : P → Plate} {S T : Finset P} {γ : AxisPath} :
    WholeMotionFree plates S T γ ↔ WholeMotionFree plates T S γ.neg := by
  constructor
  · intro h q hq p hp u hu hc
    rw [AxisPath.mem_trace_neg] at hu
    exact h p hp q hq (-u) hu ((collision_reverse (plates q) (plates p) u).mp hc)
  · intro h p hp q hq u hu hc
    have hnu : -u ∈ γ.neg.trace := by
      rw [AxisPath.mem_trace_neg, neg_neg]
      exact hu
    exact h q hq p hp (-u) hnu ((collision_reverse (plates p) (plates q) u).mp hc)

/-! ## 3. Restriction lemma, first-segment local cut, and separation criteria -/

theorem Separable.nonempty {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U : Finset P} (h : Separable plates U) : U.Nonempty := by
  induction h with
  | singleton p => exact ⟨p, Finset.mem_singleton_self p⟩
  | @split U S _ hSne _ _ hUnion _ _ _ _ =>
    obtain ⟨p, hp⟩ := hSne
    exact ⟨p, hUnion ▸ Finset.mem_union.mpr (Or.inl hp)⟩

/-- (1) Restriction lemma: every nonempty subfamily of a separable plate family
remains separable with the exact same geometry. -/
theorem Separable.restrict {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U T : Finset P}
    (h : Separable plates U) (hTU : T ⊆ U) (hne : T.Nonempty) :
    Separable plates T := by
  induction h generalizing T with
  | singleton p =>
    obtain ⟨q, hq⟩ := hne
    have hqp : q = p := Finset.mem_singleton.mp (hTU hq)
    subst q
    have hTp : T = {p} := by
      ext x
      exact ⟨fun hx => hTU hx, fun hx => by simpa [Finset.mem_singleton.mp hx] using hq⟩
    rw [hTp]
    exact Separable.singleton p
  | @split U S R hSne hRne hDisj hUnion hMove hS hR ihS ihR =>
    by_cases hTS : (T ∩ S).Nonempty
    · by_cases hTR : (T ∩ R).Nonempty
      · have hDisj' : Disjoint (T ∩ S) (T ∩ R) :=
          hDisj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hUnion' : T ∩ S ∪ T ∩ R = T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            have hxU : x ∈ S ∪ R := hUnion ▸ hTU hx
            rcases Finset.mem_union.mp hxU with hxS | hxR
            · exact Or.inl ⟨hx, hxS⟩
            · exact Or.inr ⟨hx, hxR⟩
        obtain ⟨γ, hγ⟩ := hMove
        refine Separable.split hTS hTR hDisj' hUnion' ⟨γ, ?_⟩
          (ihS Finset.inter_subset_right hTS)
          (ihR Finset.inter_subset_right hTR)
        intro p hp q hq u hu
        exact hγ p (Finset.mem_inter.mp hp).2 q (Finset.mem_inter.mp hq).2 u hu
      · have hsub : T ⊆ S := by
          intro x hx
          have hxU : x ∈ S ∪ R := hUnion ▸ hTU hx
          rcases Finset.mem_union.mp hxU with hxS | hxR
          · exact hxS
          · exact False.elim (hTR ⟨x, Finset.mem_inter.mpr ⟨hx, hxR⟩⟩)
        exact ihS hsub hne
    · have hsub : T ⊆ R := by
        intro x hx
        have hxU : x ∈ S ∪ R := hUnion ▸ hTU hx
        rcases Finset.mem_union.mp hxU with hxS | hxR
        · exact False.elim (hTS ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩)
        · exact hxR
      exact ihR hsub hne

theorem WholeMotionFree.cutFree {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U S T : Finset P} {γ : AxisPath}
    (hUnion : S ∪ T = U) (hfree : WholeMotionFree plates S T γ) :
    CutFree plates U S γ.firstDirection := by
  intro p hp q hq
  obtain ⟨hqU, hqS⟩ := Finset.mem_sdiff.mp hq
  have hqT : q ∈ T := by
    have hqSU : q ∈ S ∪ T := hUnion ▸ hqU
    rcases Finset.mem_union.mp hqSU with h | h
    · exact absurd h hqS
    · exact h
  rw [mem_F]
  obtain ⟨η, hη, htrace⟩ := γ.firstDirection_trace
  refine ⟨η, hη, ?_⟩
  intro t ht hlt
  exact hfree p hp q hqT _ (htrace t ht.le hlt.le)

/-- First-segment local-cut criterion needed by the lower bound. -/
theorem Separable.has_local_cut {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U : Finset P}
    (h : Separable plates U) (hlarge : 2 ≤ U.card) :
    ∃ S : Finset P, S.Nonempty ∧ S ⊆ U ∧ S ≠ U ∧
      ∃ d : Dir, CutFree plates U S d := by
  cases h with
  | singleton p =>
    simp only [Finset.card_singleton] at hlarge
    omega
  | @split _ S T hSne hTne hDisj hUnion hMove _ _ =>
    obtain ⟨γ, hγ⟩ := hMove
    have hSU : S ⊆ U := fun x hx => hUnion ▸ Finset.mem_union.mpr (Or.inl hx)
    have hne : S ≠ U := by
      intro heq
      obtain ⟨q, hqT⟩ := hTne
      have hqU : q ∈ U := hUnion ▸ Finset.mem_union.mpr (Or.inr hqT)
      exact Finset.disjoint_left.mp hDisj (heq ▸ hqU) hqT
    exact ⟨S, hSne, hSU, hne, γ.firstDirection, WholeMotionFree.cutFree hUnion hγ⟩

theorem Separable.sub_has_local_cut {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U B : Finset P}
    (h : Separable plates U) (hBU : B ⊆ U) (hlarge : 2 ≤ B.card) :
    ∃ S : Finset P, S.Nonempty ∧ S ⊆ B ∧ S ≠ B ∧
      ∃ d : Dir, CutFree plates B S d :=
  (h.restrict hBU (Finset.card_pos.mp (by omega))).has_local_cut hlarge

/-- Every pair of distinct parts in a separable assembly has a unique first
splitting node whose whole path separates them. -/
theorem Separable.pair_first_separation {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U : Finset P} (h : Separable plates U)
    {p q : P} (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) :
    ∃ S T : Finset P, ∃ γ : AxisPath,
      S ⊆ U ∧ T ⊆ U ∧ Disjoint S T ∧ p ∈ S ∧ q ∈ T ∧
      WholeMotionFree plates S T γ := by
  induction h with
  | singleton a =>
    have hpa := Finset.mem_singleton.mp hp
    have hqa := Finset.mem_singleton.mp hq
    exact absurd (hpa.trans hqa.symm) hpq
  | @split U S T _ _ hDisj hUnion hMove hS hT ihS ihT =>
    obtain ⟨γ, hγ⟩ := hMove
    have hSU : S ⊆ U := fun x hx => hUnion ▸ Finset.mem_union.mpr (Or.inl hx)
    have hTU : T ⊆ U := fun x hx => hUnion ▸ Finset.mem_union.mpr (Or.inr hx)
    rcases Finset.mem_union.mp (hUnion ▸ hp) with hpS | hpT
    · rcases Finset.mem_union.mp (hUnion ▸ hq) with hqS | hqT
      · obtain ⟨S', T', γ', hS', hT', hD', hp', hq', hm'⟩ := ihS hpS hqS
        exact ⟨S', T', γ', hS'.trans hSU, hT'.trans hSU, hD', hp', hq', hm'⟩
      · exact ⟨S, T, γ, hSU, hTU, hDisj, hpS, hqT, hγ⟩
    · rcases Finset.mem_union.mp (hUnion ▸ hq) with hqS | hqT
      · exact ⟨T, S, γ.neg, hTU, hSU, hDisj.symm, hpT, hqS,
          wholeMotionFree_symm.mp hγ⟩
      · obtain ⟨S', T', γ', hS', hT', hD', hp', hq', hm'⟩ := ihT hpT hqT
        exact ⟨S', T', γ', hS'.trans hTU, hT'.trans hTU, hD', hp', hq', hm'⟩

theorem Separable.pair_path {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U : Finset P} (h : Separable plates U)
    {p q : P} (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) :
    ∃ γ : AxisPath, ∀ u ∈ γ.trace, ¬ Collision (plates p) (plates q) u := by
  obtain ⟨S, T, γ, _, _, _, hpS, hqT, hfree⟩ := h.pair_first_separation hp hq hpq
  exact ⟨γ, fun u hu => hfree p hpS q hqT u hu⟩

theorem Separable.initial_interior_disjoint {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U : Finset P} (h : Separable plates U)
    {p q : P} (hp : p ∈ U) (hq : q ∈ U) (hpq : p ≠ q) :
    ¬ Collision (plates p) (plates q) 0 := by
  obtain ⟨γ, hγ⟩ := h.pair_path hp hq hpq
  exact hγ 0 γ.mem_trace_zero

/-- Exact straight-ray separation criterion for a pair of nondegenerate boxes. -/
theorem box_ray_free_iff (a b : Box)
    (ha : ∀ c : Axis, a.lo c < a.hi c) (hb : ∀ c : Axis, b.lo c < b.hi c) (d : Dir) :
    (∀ t : ℝ, 0 ≤ t → ¬ ∃ x, x ∈ (a.translate (d.displacement t)).openSet ∧ x ∈ b.openSet) ↔
      ((∃ c : Axis, c ≠ d.axis ∧ min (a.hi c) (b.hi c) ≤ max (a.lo c) (b.lo c)) ∨
        (if d.sign = 1 then b.hi d.axis ≤ a.lo d.axis else a.hi d.axis ≤ b.lo d.axis)) := by
  constructor
  · intro hfree
    by_contra hneg
    have htan : ∀ c : Axis, c ≠ d.axis → max (a.lo c) (b.lo c) < min (a.hi c) (b.hi c) := by
      intro c hc
      by_contra hle
      exact hneg (Or.inl ⟨c, hc, le_of_not_gt hle⟩)
    have hax_not : ¬ (if d.sign = 1 then b.hi d.axis ≤ a.lo d.axis else a.hi d.axis ≤ b.lo d.axis) :=
      fun h => hneg (Or.inr h)
    rcases Dir.sign_eq_one_or_neg_one d with hs | hs
    · have hax_not' : ¬ (b.hi d.axis ≤ a.lo d.axis) := by simpa [hs] using hax_not
      have hlt : a.lo d.axis < b.hi d.axis := lt_of_not_ge hax_not'
      let t : ℝ := max 0 (b.lo d.axis - a.lo d.axis)
      have ht0 : 0 ≤ t := le_max_left _ _
      apply hfree t ht0
      apply exists_mem_open_inter_of_lt
      intro c
      by_cases hc : c = d.axis
      · subst c
        change max (a.lo d.axis + d.displacement t d.axis) (b.lo d.axis) <
          min (a.hi d.axis + d.displacement t d.axis) (b.hi d.axis)
        rw [Dir.displacement_axis, hs, mul_one]
        have ha' := ha d.axis
        have hb' := hb d.axis
        have h1 : a.lo d.axis + t < a.hi d.axis + t := by linarith
        have h2 : a.lo d.axis + t < b.hi d.axis := by
          dsimp only [t]
          cases le_total 0 (b.lo d.axis - a.lo d.axis) with
          | inl hle => rw [max_eq_right hle]; linarith
          | inr hle => rw [max_eq_left hle]; linarith
        have h3 : b.lo d.axis < a.hi d.axis + t := by
          have : b.lo d.axis - a.lo d.axis ≤ t := le_max_right _ _
          linarith
        exact lt_min (max_lt h1 h3) (max_lt h2 hb')
      · change max (a.lo c + d.displacement t c) (b.lo c) <
          min (a.hi c + d.displacement t c) (b.hi c)
        rw [Dir.displacement_of_ne d t hc, add_zero, add_zero]
        exact htan c hc
    · have hax_not' : ¬ (a.hi d.axis ≤ b.lo d.axis) := by
        have h := hax_not
        simp only [hs, ite_neg_one_eq_one] at h
        exact h
      have hlt : b.lo d.axis < a.hi d.axis := lt_of_not_ge hax_not'
      let t : ℝ := max 0 (a.hi d.axis - b.hi d.axis)
      have ht0 : 0 ≤ t := le_max_left _ _
      apply hfree t ht0
      apply exists_mem_open_inter_of_lt
      intro c
      by_cases hc : c = d.axis
      · subst c
        change max (a.lo d.axis + d.displacement t d.axis) (b.lo d.axis) <
          min (a.hi d.axis + d.displacement t d.axis) (b.hi d.axis)
        rw [Dir.displacement_axis, hs, mul_neg_one]
        have ha' := ha d.axis
        have hb' := hb d.axis
        have h1 : a.lo d.axis + -t < a.hi d.axis + -t := by linarith
        have h2 : a.lo d.axis + -t < b.hi d.axis := by
          have : a.hi d.axis - b.hi d.axis ≤ t := le_max_right _ _
          linarith
        have h3 : b.lo d.axis < a.hi d.axis + -t := by
          dsimp only [t]
          cases le_total 0 (a.hi d.axis - b.hi d.axis) with
          | inl hle => rw [max_eq_right hle]; linarith
          | inr hle => rw [max_eq_left hle]; linarith
        exact lt_min (max_lt h1 h3) (max_lt h2 hb')
      · change max (a.lo c + d.displacement t c) (b.lo c) <
          min (a.hi c + d.displacement t c) (b.hi c)
        rw [Dir.displacement_of_ne d t hc, add_zero, add_zero]
        exact htan c hc
  · rintro (⟨c, hc, hle⟩ | hax) t ht ⟨x, hxa, hxb⟩
    · have h1 := hxa c
      have h2 := hxb c
      change a.lo c + d.displacement t c < x c ∧ x c < a.hi c + d.displacement t c at h1
      rw [Dir.displacement_of_ne d t hc, add_zero, add_zero] at h1
      have hmax : max (a.lo c) (b.lo c) < x c := max_lt h1.1 h2.1
      have hmin : x c < min (a.hi c) (b.hi c) := lt_min h1.2 h2.2
      linarith
    · have h1 := hxa d.axis
      have h2 := hxb d.axis
      change a.lo d.axis + d.displacement t d.axis < x d.axis ∧
        x d.axis < a.hi d.axis + d.displacement t d.axis at h1
      rw [Dir.displacement_axis] at h1
      rcases Dir.sign_eq_one_or_neg_one d with hs | hs
      · rw [hs, if_pos rfl] at hax
        rw [hs, mul_one] at h1
        linarith [h1.1, h2.2]
      · rw [hs, if_neg (by norm_num)] at hax
        rw [hs, mul_neg_one] at h1
        linarith [h1.2, h2.1]

/-- Exact straight-ray separation criterion for two plates by boxes. -/
theorem plate_ray_free_iff_boxes (p q : Plate) (d : Dir) :
    (∀ t : ℝ, 0 ≤ t → ¬ Collision p q (d.displacement t)) ↔
      ∀ a ∈ p.boxes, ∀ b ∈ q.boxes,
        ((∃ c : Axis, c ≠ d.axis ∧ min (a.hi c) (b.hi c) ≤ max (a.lo c) (b.lo c)) ∨
          (if d.sign = 1 then b.hi d.axis ≤ a.lo d.axis else a.hi d.axis ≤ b.lo d.axis)) := by
  constructor
  · intro h a ha b hb
    refine (box_ray_free_iff a b (Plate.boxes_pos p ha) (Plate.boxes_pos q hb) d).mp ?_
    intro t ht ⟨x, hxa, hxb⟩
    exact h t ht ⟨a, ha, b, hb, x, hxa, hxb⟩
  · intro h t ht ⟨a, ha, b, hb, x, hxa, hxb⟩
    exact ((box_ray_free_iff a b (Plate.boxes_pos p ha) (Plate.boxes_pos q hb) d).mpr
      (h a ha b hb)) t ht ⟨x, hxa, hxb⟩

/-- Open interior fibre of plate `p` along ray `d` through base point `x`. -/
def openFibre (p : Plate) (d : Dir) (x : Point) : Set ℝ :=
  {s : ℝ | ∃ a ∈ p.boxes, x + d.displacement s ∈ a.openSet}

private theorem openFibre_bddAbove (p : Plate) (d : Dir) (x : Point) :
    BddAbove (openFibre p d x) := by
  let bound : ℝ :=
    (p.boxes.map (fun a => |a.hi d.axis - x d.axis| + |x d.axis - a.lo d.axis|)).foldr max 0
  refine ⟨bound, ?_⟩
  intro s ⟨a, ha, hxa⟩
  have h1 := hxa d.axis
  change a.lo d.axis < x d.axis + d.displacement s d.axis ∧
    x d.axis + d.displacement s d.axis < a.hi d.axis at h1
  rw [Dir.displacement_axis] at h1
  have hs_le : s ≤ |a.hi d.axis - x d.axis| + |x d.axis - a.lo d.axis| := by
    rcases Dir.sign_eq_one_or_neg_one d with hs | hs
    · rw [hs, mul_one] at h1
      have : s < a.hi d.axis - x d.axis := by linarith
      exact this.le.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
    · rw [hs, mul_neg_one] at h1
      have : s < x d.axis - a.lo d.axis := by linarith
      exact this.le.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
  have hfold : ∀ (l : List ℝ) (v : ℝ), v ∈ l → v ≤ l.foldr max 0 := by
    intro l v hv
    induction l with
    | nil => cases hv
    | cons y ys ih =>
      rcases List.mem_cons.mp hv with rfl | hys
      · exact le_max_left _ _
      · exact (ih hys).trans (le_max_right _ _)
  exact hs_le.trans (hfold _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩))

private theorem openFibre_bddBelow (p : Plate) (d : Dir) (x : Point) :
    BddBelow (openFibre p d x) := by
  let bound : ℝ :=
    -((p.boxes.map (fun a => |a.hi d.axis - x d.axis| + |x d.axis - a.lo d.axis|)).foldr max 0)
  refine ⟨bound, ?_⟩
  intro s ⟨a, ha, hxa⟩
  have h1 := hxa d.axis
  change a.lo d.axis < x d.axis + d.displacement s d.axis ∧
    x d.axis + d.displacement s d.axis < a.hi d.axis at h1
  rw [Dir.displacement_axis] at h1
  have hns_le : -s ≤ |a.hi d.axis - x d.axis| + |x d.axis - a.lo d.axis| := by
    rcases Dir.sign_eq_one_or_neg_one d with hs | hs
    · rw [hs, mul_one] at h1
      have : -s < x d.axis - a.lo d.axis := by linarith
      exact this.le.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
    · rw [hs, mul_neg_one] at h1
      have : -s < a.hi d.axis - x d.axis := by linarith
      exact this.le.trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hfold : ∀ (l : List ℝ) (v : ℝ), v ∈ l → v ≤ l.foldr max 0 := by
    intro l v hv
    induction l with
    | nil => cases hv
    | cons y ys ih =>
      rcases List.mem_cons.mp hv with rfl | hys
      · exact le_max_left _ _
      · exact (ih hys).trans (le_max_right _ _)
  have hmem : |a.hi d.axis - x d.axis| + |x d.axis - a.lo d.axis| ∈
      p.boxes.map (fun a => |a.hi d.axis - x d.axis| + |x d.axis - a.lo d.axis|) :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hle := hns_le.trans (hfold _ _ hmem)
  linarith

/-- Criterion (F): straight-ray collision freedom along `d` is equivalent to
`sup I_q(x) ≤ inf I_p(x)` on every common nonempty open fibre. -/
theorem plate_ray_free_iff_fibres (p q : Plate) (d : Dir) :
    (∀ t : ℝ, 0 ≤ t → ¬ Collision p q (d.displacement t)) ↔
      ∀ x : Point, (openFibre p d x).Nonempty → (openFibre q d x).Nonempty →
        sSup (openFibre q d x) ≤ sInf (openFibre p d x) := by
  constructor
  · intro hfree x hne_p hne_q
    refine le_csInf hne_p ?_
    intro s hs
    refine csSup_le hne_q ?_
    intro r hr
    by_contra hrs
    have hlt : s < r := lt_of_not_ge hrs
    obtain ⟨a, ha, hsa⟩ := hs
    obtain ⟨b, hb, hrb⟩ := hr
    apply hfree (r - s) (sub_nonneg.mpr hlt.le)
    refine ⟨a, ha, b, hb, x + d.displacement r, ?_, hrb⟩
    rw [Box.mem_open_translate]
    have heq : x + d.displacement r - d.displacement (r - s) = x + d.displacement s := by
      ext c
      change x c + d.displacement r c - d.displacement (r - s) c = x c + d.displacement s c
      simp only [Dir.displacement_apply]
      split_ifs <;> ring
    rw [heq]
    exact hsa
  · intro hfib t ht ⟨a, ha, b, hb, z, hza, hzb⟩
    rw [Box.mem_open_translate] at hza
    let x : Point := z - d.displacement t
    have hx0 : 0 ∈ openFibre p d x := ⟨a, ha, by simpa [x, Dir.displacement_zero] using hza⟩
    have hxt : t ∈ openFibre q d x := ⟨b, hb, by
      have : x + d.displacement t = z := sub_add_cancel z (d.displacement t)
      simpa [this] using hzb⟩
    have hle := hfib x ⟨0, hx0⟩ ⟨t, hxt⟩
    have hinf : sInf (openFibre p d x) ≤ 0 := csInf_le (openFibre_bddBelow p d x) hx0
    rcases eq_or_lt_of_le ht with rfl | hpos
    · have hzb' : z ∈ b.openSet := hzb
      have hlo : b.lo d.axis < z d.axis ∧ z d.axis < b.hi d.axis := hzb' d.axis
      let δ : ℝ := min (b.hi d.axis - z d.axis) (z d.axis - b.lo d.axis) / 2
      have hδ : 0 < δ := by
        dsimp only [δ]
        have : 0 < min (b.hi d.axis - z d.axis) (z d.axis - b.lo d.axis) :=
          lt_min (sub_pos.mpr hlo.2) (sub_pos.mpr hlo.1)
        linarith
      have hδ_mem : δ ∈ openFibre q d x := by
        refine ⟨b, hb, ?_⟩
        intro c
        by_cases hc : c = d.axis
        · subst c
          change b.lo d.axis < x d.axis + d.displacement δ d.axis ∧
            x d.axis + d.displacement δ d.axis < b.hi d.axis
          have hxz : x = z := by simp [x, Dir.displacement_zero]
          rw [hxz, Dir.displacement_axis]
          have hm1 : min (b.hi d.axis - z d.axis) (z d.axis - b.lo d.axis) ≤
              b.hi d.axis - z d.axis := min_le_left _ _
          have hm2 : min (b.hi d.axis - z d.axis) (z d.axis - b.lo d.axis) ≤
              z d.axis - b.lo d.axis := min_le_right _ _
          have hδ1 : δ ≤ (b.hi d.axis - z d.axis) / 2 := by dsimp only [δ]; linarith
          have hδ2 : δ ≤ (z d.axis - b.lo d.axis) / 2 := by dsimp only [δ]; linarith
          rcases Dir.sign_eq_one_or_neg_one d with hs | hs <;> rw [hs] <;>
            constructor <;> linarith
        · change b.lo c < x c + d.displacement δ c ∧ x c + d.displacement δ c < b.hi c
          have hxc : x = z := by simp [x, Dir.displacement_zero]
          rw [hxc, Dir.displacement_of_ne d δ hc, add_zero]
          exact hzb' c
      have hsup : δ ≤ sSup (openFibre q d x) := le_csSup (openFibre_bddAbove q d x) hδ_mem
      linarith
    · have hsup : t ≤ sSup (openFibre q d x) := le_csSup (openFibre_bddAbove q d x) hxt
      linarith

theorem wholeMotionFree_straight_iff {P : Type*}
    {plates : P → Plate} {S T : Finset P} {d : Dir} :
    WholeMotionFree plates S T (AxisPath.straight d) ↔
      ∀ p ∈ S, ∀ q ∈ T, ∀ t : ℝ, 0 ≤ t → ¬ Collision (plates p) (plates q) (d.displacement t) := by
  constructor
  · intro h p hp q hq t ht
    exact h p hp q hq (d.displacement t) ((AxisPath.mem_trace_straight d _).mpr ⟨t, ht, rfl⟩)
  · intro h p hp q hq u hu
    obtain ⟨t, ht, rfl⟩ := (AxisPath.mem_trace_straight d u).mp hu
    exact h p hp q hq t ht

/-! ## 4. Hand rule and straight key extraction -/

/-- If `p` and `q` do not collide initially and `FrontRegion p d` is disjoint
from `q.solid`, then `p` can translate along the whole ray `d` without colliding
with `q`. -/
theorem frontRegion_disjoint_straight_free {p q : Plate} {d : Dir}
    (hnc : ¬ Collision p q 0) (hdisj : Disjoint (FrontRegion p d) q.solid) :
    ∀ t : ℝ, 0 ≤ t → ¬ Collision p q (d.displacement t) := by
  classical
  intro t ht hcol
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Dir.displacement_zero] at hcol
    exact hnc hcol
  obtain ⟨a, ha, b, hb, z, hz_tr, hz_b⟩ := hcol
  let x : Point := z - d.displacement t
  have hx_a : x ∈ a.openSet := (Box.mem_open_translate a (d.displacement t) z).mp hz_tr
  let c₁ : Axis := d.axis.tangent 0
  let c₂ : Axis := d.axis.tangent 1
  have hc₁_ne : c₁ ≠ d.axis := d.axis.tangent_ne 0
  have hc₂_ne : c₂ ≠ d.axis := d.axis.tangent_ne 1
  have hc₁₂ : c₁ ≠ c₂ := d.axis.tangent_zero_ne_one
  let bad : Axis → Finset ℝ := fun c =>
    (p.boxes.map (fun box => box.lo c)).toFinset ∪
    (p.boxes.map (fun box => box.hi c)).toFinset
  have pick : ∀ c : Axis, c ≠ d.axis →
      ∃ v : ℝ, max (a.lo c) (b.lo c) < v ∧ v < min (a.hi c) (b.hi c) ∧ v ∉ bad c := by
    intro c hc
    have hxc : x c = z c := by
      dsimp only [x]
      change z c - d.displacement t c = z c
      rw [Dir.displacement_of_ne d t hc, sub_zero]
    have h1 := hx_a c
    have h2 := hz_b c
    rw [hxc] at h1
    have hlt : max (a.lo c) (b.lo c) < min (a.hi c) (b.hi c) :=
      lt_min (max_lt (lt_trans h1.1 h1.2) (lt_trans h2.1 h1.2))
        (max_lt (lt_trans h1.1 h2.2) (lt_trans h2.1 h2.2))
    exact exists_mem_Ioo_notMem_finset hlt (bad c)
  obtain ⟨v₁, hv₁_lo, hv₁_hi, hv₁_bad⟩ := pick c₁ hc₁_ne
  obtain ⟨v₂, hv₂_lo, hv₂_hi, hv₂_bad⟩ := pick c₂ hc₂_ne
  let x' : Point := fun c => if c = c₁ then v₁ else if c = c₂ then v₂ else x c
  have hx'_ax : x' d.axis = x d.axis := by
    dsimp only [x']
    rw [if_neg hc₁_ne.symm, if_neg hc₂_ne.symm]
  have hx'_c₁ : x' c₁ = v₁ := by simp [x']
  have hx'_c₂ : x' c₂ = v₂ := by simp [x', hc₁₂.symm]
  have hx'_a : x' ∈ a.openSet := by
    intro c
    by_cases hc : c = d.axis
    · subst c; rw [hx'_ax]; exact hx_a d.axis
    · rcases Axis.eq_tangent_of_ne hc with rfl | rfl
      · rw [hx'_c₁]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hv₁_lo, lt_of_lt_of_le hv₁_hi (min_le_left _ _)⟩
      · rw [hx'_c₂]
        exact ⟨lt_of_le_of_lt (le_max_left _ _) hv₂_lo, lt_of_lt_of_le hv₂_hi (min_le_left _ _)⟩
  let γ : ℝ → Point := fun s => x' + d.displacement s
  have hγt_b : γ t ∈ b.openSet := by
    intro c
    by_cases hc : c = d.axis
    · subst c
      have hzd : z d.axis = x d.axis + d.displacement t d.axis := by
        change z d.axis = z d.axis - d.displacement t d.axis + d.displacement t d.axis
        ring
      have hzb' := hz_b d.axis
      rw [hzd] at hzb'
      change b.lo d.axis < x' d.axis + d.displacement t d.axis ∧
        x' d.axis + d.displacement t d.axis < b.hi d.axis
      rw [hx'_ax]
      exact hzb'
    · change b.lo c < x' c + d.displacement t c ∧ x' c + d.displacement t c < b.hi c
      rw [Dir.displacement_of_ne d t hc, add_zero]
      rcases Axis.eq_tangent_of_ne hc with rfl | rfl
      · rw [hx'_c₁]
        exact ⟨lt_of_le_of_lt (le_max_right _ _) hv₁_lo, lt_of_lt_of_le hv₁_hi (min_le_right _ _)⟩
      · rw [hx'_c₂]
        exact ⟨lt_of_le_of_lt (le_max_right _ _) hv₂_lo, lt_of_lt_of_le hv₂_hi (min_le_right _ _)⟩
  have hγt_not_solid : γ t ∉ p.solid :=
    Plate.not_solid_of_mem_openBox_of_not_collision hnc hb hγt_b
  have havoid : ∀ box ∈ p.boxes, ∀ c : Axis, c ≠ d.axis → x' c ≠ box.lo c ∧ x' c ≠ box.hi c := by
    intro box hbox c hc
    rcases Axis.eq_tangent_of_ne hc with rfl | rfl
    · rw [hx'_c₁]
      constructor <;> intro heq <;> apply hv₁_bad <;>
        simp only [bad, Finset.mem_union, List.mem_toFinset, List.mem_map]
      · exact Or.inl ⟨box, hbox, heq.symm⟩
      · exact Or.inr ⟨box, hbox, heq.symm⟩
    · rw [hx'_c₂]
      constructor <;> intro heq <;> apply hv₂_bad <;>
        simp only [bad, Finset.mem_union, List.mem_toFinset, List.mem_map]
      · exact Or.inl ⟨box, hbox, heq.symm⟩
      · exact Or.inr ⟨box, hbox, heq.symm⟩
  let startS : Box → ℝ := fun box =>
    if d.sign = 1 then box.lo d.axis - x' d.axis else x' d.axis - box.hi d.axis
  let endS : Box → ℝ := fun box =>
    if d.sign = 1 then box.hi d.axis - x' d.axis else x' d.axis - box.lo d.axis
  have hax_iff : ∀ (box : Box) (s : ℝ),
      (box.lo d.axis ≤ γ s d.axis ∧ γ s d.axis ≤ box.hi d.axis) ↔
        (startS box ≤ s ∧ s ≤ endS box) := by
    intro box s
    change (box.lo d.axis ≤ x' d.axis + d.displacement s d.axis ∧
      x' d.axis + d.displacement s d.axis ≤ box.hi d.axis) ↔ (startS box ≤ s ∧ s ≤ endS box)
    rw [Dir.displacement_axis]
    rcases Dir.sign_eq_one_or_neg_one d with hs | hs
    · simp only [startS, endS, hs, ite_True, mul_one]
      constructor <;> intro h <;> constructor <;> linarith
    · simp only [startS, endS, hs, ite_neg_one_eq_one, mul_neg_one]
      constructor <;> intro h <;> constructor <;> linarith
  let B_active : Finset Box := p.boxes.toFinset.filter (fun box =>
    (box.lo c₁ < x' c₁ ∧ x' c₁ < box.hi c₁) ∧
    (box.lo c₂ < x' c₂ ∧ x' c₂ < box.hi c₂) ∧
    startS box ≤ t ∧ 0 ≤ endS box)
  have ha_act : a ∈ B_active := by
    simp only [B_active, Finset.mem_filter, List.mem_toFinset]
    refine ⟨ha, ⟨hx'_a c₁, hx'_a c₂, ?_, ?_⟩⟩
    · have h0 := hx'_a d.axis
      have h0' : startS a ≤ 0 ∧ 0 ≤ endS a :=
        (hax_iff a 0).mp (by
          change a.lo d.axis ≤ x' d.axis + d.displacement 0 d.axis ∧
            x' d.axis + d.displacement 0 d.axis ≤ a.hi d.axis
          simpa [Dir.displacement_zero] using ⟨h0.1.le, h0.2.le⟩)
      linarith
    · have h0 := hx'_a d.axis
      have h0' : startS a ≤ 0 ∧ 0 ≤ endS a :=
        (hax_iff a 0).mp (by
          change a.lo d.axis ≤ x' d.axis + d.displacement 0 d.axis ∧
            x' d.axis + d.displacement 0 d.axis ≤ a.hi d.axis
          simpa [Dir.displacement_zero] using ⟨h0.1.le, h0.2.le⟩)
      exact h0'.2
  obtain ⟨box₀, hbox₀, hmax⟩ := B_active.exists_max_image endS ⟨a, ha_act⟩
  have hbox₀_mem : box₀ ∈ p.boxes := by
    simp only [B_active, Finset.mem_filter, List.mem_toFinset] at hbox₀
    exact hbox₀.1
  have hbox₀_tan : (box₀.lo c₁ < x' c₁ ∧ x' c₁ < box₀.hi c₁) ∧
      (box₀.lo c₂ < x' c₂ ∧ x' c₂ < box₀.hi c₂) := by
    simp only [B_active, Finset.mem_filter] at hbox₀
    exact ⟨hbox₀.2.1, hbox₀.2.2.1⟩
  have hbox₀_se : startS box₀ ≤ t ∧ 0 ≤ endS box₀ := by
    simp only [B_active, Finset.mem_filter] at hbox₀
    exact hbox₀.2.2.2
  let s₀ : ℝ := endS box₀
  have hs₀_lt : s₀ < t := by
    by_contra htle
    have hts : t ≤ s₀ := le_of_not_gt htle
    apply hγt_not_solid
    refine ⟨box₀, hbox₀_mem, ?_⟩
    intro c
    by_cases hc : c = d.axis
    · subst c
      exact (hax_iff box₀ t).mpr ⟨hbox₀_se.1, hts⟩
    · change box₀.lo c ≤ x' c + d.displacement t c ∧ x' c + d.displacement t c ≤ box₀.hi c
      rw [Dir.displacement_of_ne d t hc, add_zero]
      rcases Axis.eq_tangent_of_ne hc with rfl | rfl
      · exact ⟨hbox₀_tan.1.1.le, hbox₀_tan.1.2.le⟩
      · exact ⟨hbox₀_tan.2.1.le, hbox₀_tan.2.2.le⟩
  have hγ_out : ∀ s : ℝ, s₀ < s → s ≤ t → γ s ∉ p.solid := by
    intro s hs_gt hs_le ⟨box, hbox_mem, hbox_closed⟩
    have htan : ∀ c : Axis, c ≠ d.axis → box.lo c < x' c ∧ x' c < box.hi c := by
      intro c hc
      have hbc := hbox_closed c
      change box.lo c ≤ x' c + d.displacement s c ∧ x' c + d.displacement s c ≤ box.hi c at hbc
      rw [Dir.displacement_of_ne d s hc, add_zero] at hbc
      have hav := havoid box hbox_mem c hc
      exact ⟨lt_of_le_of_ne hbc.1 hav.1.symm, lt_of_le_of_ne hbc.2 hav.2⟩
    have hse := (hax_iff box s).mp (hbox_closed d.axis)
    have hbox_act : box ∈ B_active := by
      simp only [B_active, Finset.mem_filter, List.mem_toFinset]
      exact ⟨hbox_mem, htan c₁ hc₁_ne, htan c₂ hc₂_ne,
        by linarith [hse.1], by linarith [hse.2, hbox₀_se.2]⟩
    have hle_max : endS box ≤ s₀ := hmax box hbox_act
    linarith [hse.2]
  let y₀ : Point := γ s₀
  have hy₀_ax : y₀ d.axis = if d.sign = 1 then box₀.hi d.axis else box₀.lo d.axis := by
    dsimp only [y₀, γ, s₀, endS]
    change x' d.axis + d.displacement (if d.sign = 1 then box₀.hi d.axis - x' d.axis
      else x' d.axis - box₀.lo d.axis) d.axis = _
    rw [Dir.displacement_axis]
    rcases Dir.sign_eq_one_or_neg_one d with hs | hs
    · simp only [hs, ite_True, mul_one]; ring
    · simp only [hs, ite_neg_one_eq_one, mul_neg_one]; ring
  have hy₀_tan : ∀ c : Axis, c ≠ d.axis → y₀ c = x' c := by
    intro c hc
    change x' c + d.displacement s₀ c = x' c
    rw [Dir.displacement_of_ne d s₀ hc, add_zero]
  let margins : List ℝ :=
    p.boxes.map (fun box => |y₀ c₁ - box.lo c₁| / 2) ++
    p.boxes.map (fun box => |y₀ c₁ - box.hi c₁| / 2) ++
    p.boxes.map (fun box => |y₀ c₂ - box.lo c₂| / 2) ++
    p.boxes.map (fun box => |y₀ c₂ - box.hi c₂| / 2)
  have hmarg_pos : ∀ m ∈ margins, 0 < m := by
    intro m hm
    simp only [margins, List.mem_append, List.mem_map] at hm
    rcases hm with ((⟨box, hbox, rfl⟩ | ⟨box, hbox, rfl⟩) | ⟨box, hbox, rfl⟩) | ⟨box, hbox, rfl⟩
    · have hne : y₀ c₁ ≠ box.lo c₁ := by rw [hy₀_tan c₁ hc₁_ne]; exact (havoid box hbox c₁ hc₁_ne).1
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    · have hne : y₀ c₁ ≠ box.hi c₁ := by rw [hy₀_tan c₁ hc₁_ne]; exact (havoid box hbox c₁ hc₁_ne).2
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    · have hne : y₀ c₂ ≠ box.lo c₂ := by rw [hy₀_tan c₂ hc₂_ne]; exact (havoid box hbox c₂ hc₂_ne).1
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    · have hne : y₀ c₂ ≠ box.hi c₂ := by rw [hy₀_tan c₂ hc₂_ne]; exact (havoid box hbox c₂ hc₂_ne).2
      exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨δ, hδ_pos, hδ_le⟩ := list_min_pos margins hmarg_pos
  have hδ_sep : ∀ box ∈ p.boxes, ∀ c : Axis, c ≠ d.axis →
      (y₀ c < box.lo c → y₀ c + δ < box.lo c) ∧
      (box.lo c < y₀ c → box.lo c < y₀ c - δ) ∧
      (y₀ c < box.hi c → y₀ c + δ < box.hi c) ∧
      (box.hi c < y₀ c → box.hi c < y₀ c - δ) := by
    intro box hbox c hc
    have hlo_le : δ ≤ |y₀ c - box.lo c| / 2 := by
      apply hδ_le
      rcases Axis.eq_tangent_of_ne hc with rfl | rfl
      · simp only [margins, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inl ⟨box, hbox, rfl⟩))
      · simp only [margins, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨box, hbox, rfl⟩)
    have hhi_le : δ ≤ |y₀ c - box.hi c| / 2 := by
      apply hδ_le
      rcases Axis.eq_tangent_of_ne hc with rfl | rfl
      · simp only [margins, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨box, hbox, rfl⟩))
      · simp only [margins, List.mem_append, List.mem_map]
        exact Or.inr ⟨box, hbox, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hlt
      have habs : |y₀ c - box.lo c| = -(y₀ c - box.lo c) := abs_of_neg (sub_neg.mpr hlt)
      linarith
    · intro hlt
      have habs : |y₀ c - box.lo c| = y₀ c - box.lo c := abs_of_pos (sub_pos.mpr hlt)
      linarith
    · intro hlt
      have habs : |y₀ c - box.hi c| = -(y₀ c - box.hi c) := abs_of_neg (sub_neg.mpr hlt)
      linarith
    · intro hlt
      have habs : |y₀ c - box.hi c| = y₀ c - box.hi c := abs_of_pos (sub_pos.mpr hlt)
      linarith
  let fbox : Box :=
    { lo := fun c => if c = d.axis then y₀ d.axis else y₀ c - δ
      hi := fun c => if c = d.axis then y₀ d.axis else y₀ c + δ
      ordered := fun c => by split_ifs <;> linarith }
  let f : FacePatch d.axis :=
    { box := fbox
      flat := by simp [fbox]
      positive := fun c hc => by simp [fbox, hc]; linarith }
  have hf_sub_box₀ : f.box.closed ⊆ box₀.closed := by
    intro w hw c
    have hwc := hw c
    by_cases hc : c = d.axis
    · subst c
      simp [f, fbox] at hwc
      have heq : w d.axis = y₀ d.axis := le_antisymm hwc.2 hwc.1
      rw [heq, hy₀_ax]
      have hord := box₀.ordered d.axis
      rcases Dir.sign_eq_one_or_neg_one d with hs | hs
      · simp only [hs, ite_True]; constructor <;> linarith
      · simp only [hs, ite_neg_one_eq_one]; constructor <;> linarith
    · simp only [f, fbox, if_neg hc] at hwc
      have htan : box₀.lo c < y₀ c ∧ y₀ c < box₀.hi c := by
        rw [hy₀_tan c hc]
        rcases Axis.eq_tangent_of_ne hc with rfl | rfl
        · exact hbox₀_tan.1
        · exact hbox₀_tan.2
      have hsep := hδ_sep box₀ hbox₀_mem c hc
      exact ⟨(hsep.2.1 htan.1).le.trans hwc.1, hwc.2.trans (hsep.2.2.1 htan.2).le⟩
  have hf_outward : IsOutwardFace p d f := by
    refine ⟨fun w hw => ⟨box₀, hbox₀_mem, hf_sub_box₀ hw⟩, ?_⟩
    intro w hw
    have hbox₀_pos := Plate.boxes_pos p hbox₀_mem d.axis
    refine ⟨min (t - s₀) (box₀.hi d.axis - box₀.lo d.axis),
      lt_min (sub_pos.mpr hs₀_lt) (sub_pos.mpr hbox₀_pos), ?_⟩
    intro u hu hu_lt
    have hu1 : u < t - s₀ := lt_of_lt_of_le hu_lt (min_le_left _ _)
    have hu2 : u < box₀.hi d.axis - box₀.lo d.axis := lt_of_lt_of_le hu_lt (min_le_right _ _)
    have hw_sub : w ∈ f.box.closed := by
      intro c
      by_cases hc : c = d.axis
      · subst c
        have h1 : w d.axis = f.box.lo d.axis := hw.1
        rw [h1, f.flat]
        exact ⟨le_rfl, le_rfl⟩
      · exact ⟨(hw.2 c hc).1.le, (hw.2 c hc).2.le⟩
    constructor
    · apply Plate.openSet_subset_interior_solid p hbox₀_mem
      intro c
      by_cases hc : c = d.axis
      · subst c
        have h1 : w d.axis = y₀ d.axis := by simpa [f, fbox] using hw.1
        change box₀.lo d.axis < w d.axis - d.displacement u d.axis ∧
          w d.axis - d.displacement u d.axis < box₀.hi d.axis
        rw [h1, hy₀_ax, Dir.displacement_axis]
        rcases Dir.sign_eq_one_or_neg_one d with hs | hs
        · simp only [hs, ite_True, mul_one]; constructor <;> linarith
        · simp only [hs, ite_neg_one_eq_one, mul_neg_one]; constructor <;> linarith
      · change box₀.lo c < w c - d.displacement u c ∧ w c - d.displacement u c < box₀.hi c
        rw [Dir.displacement_of_ne d u hc, sub_zero]
        have hwc := hw_sub c
        simp only [f, fbox, if_neg hc] at hwc
        have htan : box₀.lo c < y₀ c ∧ y₀ c < box₀.hi c := by
          rw [hy₀_tan c hc]
          rcases Axis.eq_tangent_of_ne hc with rfl | rfl
          · exact hbox₀_tan.1
          · exact hbox₀_tan.2
        have hsep := hδ_sep box₀ hbox₀_mem c hc
        exact ⟨lt_of_lt_of_le (hsep.2.1 htan.1) hwc.1, lt_of_le_of_lt hwc.2 (hsep.2.2.1 htan.2)⟩
    · rintro ⟨box, hbox_mem, hbox_closed⟩
      apply hγ_out (s₀ + u) (by linarith) (by linarith)
      refine ⟨box, hbox_mem, ?_⟩
      intro c
      by_cases hc : c = d.axis
      · subst c
        have h1 : w d.axis = y₀ d.axis := by simpa [f, fbox] using hw.1
        have hbc := hbox_closed d.axis
        change box.lo d.axis ≤ w d.axis + d.displacement u d.axis ∧
          w d.axis + d.displacement u d.axis ≤ box.hi d.axis at hbc
        have heq : γ (s₀ + u) d.axis = w d.axis + d.displacement u d.axis := by
          dsimp only [γ]
          rw [Dir.displacement_add, ← add_assoc]
          change y₀ d.axis + d.displacement u d.axis = w d.axis + d.displacement u d.axis
          rw [h1]
        rw [heq]
        exact hbc
      · have hbc := hbox_closed c
        change box.lo c ≤ w c + d.displacement u c ∧ w c + d.displacement u c ≤ box.hi c at hbc
        rw [Dir.displacement_of_ne d u hc, add_zero] at hbc
        have hwc := hw_sub c
        simp only [f, fbox, if_neg hc] at hwc
        have hsep := hδ_sep box hbox_mem c hc
        have hlo : box.lo c ≤ y₀ c := by
          by_contra hlt
          have hgt : y₀ c < box.lo c := lt_of_not_ge hlt
          linarith [hsep.1 hgt, hwc.2, hbc.1]
        have hhi : y₀ c ≤ box.hi c := by
          by_contra hlt
          have hgt : box.hi c < y₀ c := lt_of_not_ge hlt
          linarith [hsep.2.2.2 hgt, hwc.1, hbc.2]
        have heq : γ (s₀ + u) c = y₀ c := by
          change x' c + d.displacement (s₀ + u) c = y₀ c
          rw [Dir.displacement_of_ne d (s₀ + u) hc, add_zero, hy₀_tan c hc]
        rw [heq]
        exact ⟨hlo, hhi⟩
  have hy₀_f : y₀ ∈ f.box.closed := by
    intro c
    by_cases hc : c = d.axis
    · subst c; simp [f, fbox]
    · simp only [f, fbox, if_neg hc]; constructor <;> linarith
  have hy₀_side : y₀ ∈ Side p d := ⟨f, hf_outward, hy₀_f⟩
  have hzt_front : γ t ∈ FrontRegion p d := by
    refine ⟨y₀, hy₀_side, t - s₀, sub_nonneg.mpr hs₀_lt.le, ?_⟩
    dsimp only [y₀, γ]
    rw [add_assoc, ← Dir.displacement_add, add_sub_cancel]
  exact Set.disjoint_left.mp hdisj hzt_front ⟨b, hb, b.openSet_subset_closed hγt_b⟩

theorem frontRegion_disjoint_mem_F {p q : Plate} {d : Dir}
    (hnc : ¬ Collision p q 0) (hdisj : Disjoint (FrontRegion p d) q.solid) :
    d ∈ F p q := by
  rw [mem_F]
  refine ⟨1, one_pos, ?_⟩
  intro t ht _
  exact frontRegion_disjoint_straight_free hnc hdisj t ht.le

@[simp] theorem mem_FreeRays {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {p : P} {d : Dir} :
    d ∈ FreeRays plates p ↔ ∀ q, q ≠ p → d ∈ F (plates p) (plates q) := by
  classical
  simp [FreeRays]

theorem handRule_mem_freeRays {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {k : P} {d : Dir}
    (hnc : ∀ q, q ≠ k → ¬ Collision (plates k) (plates q) 0)
    (hfront : ∀ q, q ≠ k → Disjoint (FrontRegion (plates k) d) (plates q).solid) :
    d ∈ FreeRays plates k :=
  mem_FreeRays.mpr (fun q hq => frontRegion_disjoint_mem_F (hnc q hq) (hfront q hq))

theorem handRule_unique_freeRay {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {k : P} {d : Dir}
    (hnc : ∀ q, q ≠ k → ¬ Collision (plates k) (plates q) 0)
    (hcard : (FreeRays plates k).card = 1)
    (hfront : ∀ q, q ≠ k → Disjoint (FrontRegion (plates k) d) (plates q).solid) :
    FreeRays plates k = {d} ∧
      ∀ d', (∀ q, q ≠ k → Disjoint (FrontRegion (plates k) d') (plates q).solid) → d' = d := by
  have hd : d ∈ FreeRays plates k := handRule_mem_freeRays hnc hfront
  have hset : FreeRays plates k = {d} := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have had : d ∈ ({a} : Finset Dir) := ha ▸ hd
    have hda : d = a := Finset.mem_singleton.mp had
    rw [hda]
    exact ha
  refine ⟨hset, ?_⟩
  intro d' hfront'
  have hd' : d' ∈ FreeRays plates k := handRule_mem_freeRays hnc hfront'
  rw [hset, Finset.mem_singleton] at hd'
  exact hd'

theorem handRule_straight_motion_free {P : Type*}
    {plates : P → Plate} {k : P} {d : Dir}
    (hnc : ∀ q, q ≠ k → ¬ Collision (plates k) (plates q) 0)
    (hfront : ∀ q, q ≠ k → Disjoint (FrontRegion (plates k) d) (plates q).solid)
    (T : Finset P) (hkT : k ∉ T) :
    WholeMotionFree plates {k} T (AxisPath.straight d) := by
  rw [wholeMotionFree_straight_iff]
  intro p hp q hq t ht
  have hpk : p = k := Finset.mem_singleton.mp hp
  subst p
  have hqk : q ≠ k := fun h => hkT (h ▸ hq)
  exact frontRegion_disjoint_straight_free (hnc q hqk) (hfront q hqk) t ht

/-- A separation witness in which keys in `K` are removed first, one at a time,
straight along a free ray (`FreeRays plates k = {d}` when unique), leaving the
remaining non-keys (if nonempty) separated afterward. -/
inductive KeysFirstSeparable {P : Type*} [Fintype P] [DecidableEq P]
    (plates : P → Plate) (K : Finset P) : Finset P → Prop
  | base {U : Finset P} : Disjoint U K → Separable plates U → KeysFirstSeparable plates K U
  | singleton_key (k : P) : k ∈ K → KeysFirstSeparable plates K {k}
  | peel_key {U : Finset P} (k : P) (d : Dir) :
      k ∈ U → k ∈ K → (U.erase k).Nonempty →
      d ∈ FreeRays plates k →
      ((FreeRays plates k).card = 1 → FreeRays plates k = {d}) →
      WholeMotionFree plates {k} (U.erase k) (AxisPath.straight d) →
      KeysFirstSeparable plates K (U.erase k) →
      KeysFirstSeparable plates K U

theorem KeysFirstSeparable.to_separable {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K U : Finset P} (h : KeysFirstSeparable plates K U) :
    Separable plates U := by
  induction h with
  | base _ hs => exact hs
  | singleton_key k _ => exact Separable.singleton k
  | @peel_key U k d hkU _ hne _ _ hfree _ ih =>
    have hdisj : Disjoint {k} (U.erase k) :=
      Finset.disjoint_left.mpr (fun x hx hxe => by
        rw [Finset.mem_singleton.mp hx] at hxe
        exact (Finset.mem_erase.mp hxe).1 rfl)
    have hunion : {k} ∪ U.erase k = U := by
      ext x
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, hx⟩)
        · exact hkU
        · exact hx
      · intro hx
        by_cases hxk : x = k
        · exact Or.inl hxk
        · exact Or.inr ⟨hxk, hx⟩
    exact Separable.split ⟨k, Finset.mem_singleton.mpr rfl⟩ hne hdisj hunion
      ⟨AxisPath.straight d, hfree⟩ (Separable.singleton k) ih

/-- (2) Keys satisfying the hand rule can be removed first in ANY prescribed
order `ks : List P`, one at a time, straight along their free ray, leaving any
disjoint separable non-key set `R`. -/
theorem keys_removable_first_list {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K R : Finset P}
    (hnc : ∀ p q, p ≠ q → ¬ Collision (plates p) (plates q) 0)
    (hhand : ∀ k ∈ K, HandRule plates k)
    (hRK : Disjoint R K)
    (hR : R.Nonempty → Separable plates R)
    (ks : List P) (hnodup : ks.Nodup) (hksK : ∀ k ∈ ks, k ∈ K)
    (hdisj : Disjoint ks.toFinset R)
    (hne : (ks.toFinset ∪ R).Nonempty) :
    KeysFirstSeparable plates K (ks.toFinset ∪ R) := by
  induction ks with
  | nil =>
    simp only [List.toFinset_nil, Finset.empty_union] at hne ⊢
    exact KeysFirstSeparable.base hRK (hR hne)
  | cons k rest ih =>
    have hk_not_rest : k ∉ rest := (List.nodup_cons.mp hnodup).1
    have hrest_nodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
    have hkK : k ∈ K := hksK k (List.mem_cons.mpr (Or.inl rfl))
    have hrestK : ∀ x ∈ rest, x ∈ K := fun x hx => hksK x (List.mem_cons.mpr (Or.inr hx))
    have hrest_disj : Disjoint rest.toFinset R := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx
      exact Finset.disjoint_left.mp hdisj
        (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp hx))))
    have hk_not_R : k ∉ R :=
      Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl rfl)))
    have hk_not_restR : k ∉ rest.toFinset ∪ R := by
      intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hk_not_rest (List.mem_toFinset.mp h1)
      · exact hk_not_R h2
    let U : Finset P := (k :: rest).toFinset ∪ R
    have hkU : k ∈ U := Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr (List.mem_cons.mpr (Or.inl rfl))))
    have herase : U.erase k = rest.toFinset ∪ R := by
      ext x
      simp only [U, Finset.mem_erase, Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      constructor
      · rintro ⟨hxne, (rfl | hxrest) | hxR⟩
        · exact absurd rfl hxne
        · exact Or.inl hxrest
        · exact Or.inr hxR
      · rintro (hxrest | hxR)
        · exact ⟨fun h => hk_not_rest (h ▸ List.mem_toFinset.mp hxrest), Or.inl (Or.inr hxrest)⟩
        · exact ⟨fun h => hk_not_R (h ▸ hxR), Or.inr hxR⟩
    by_cases hrem : (rest.toFinset ∪ R).Nonempty
    · obtain ⟨d, hfront⟩ := hhand k hkK
      have hnc_k : ∀ q, q ≠ k → ¬ Collision (plates k) (plates q) 0 :=
        fun q hqk => hnc k q hqk.symm
      have hd_free : d ∈ FreeRays plates k := handRule_mem_freeRays hnc_k hfront
      have hd_uniq : (FreeRays plates k).card = 1 → FreeRays plates k = {d} :=
        fun hcard => (handRule_unique_freeRay hnc_k hcard hfront).1
      have hstraight : WholeMotionFree plates {k} (U.erase k) (AxisPath.straight d) := by
        rw [herase]
        exact handRule_straight_motion_free hnc_k hfront (rest.toFinset ∪ R) hk_not_restR
      have ih_res : KeysFirstSeparable plates K (U.erase k) := by
        rw [herase]
        exact ih hrest_nodup hrestK hrest_disj hrem
      exact KeysFirstSeparable.peel_key k d hkU hkK (by rw [herase]; exact hrem)
        hd_free hd_uniq hstraight ih_res
    · have hUsingle : U = {k} := by
        ext x
        simp only [U, Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_singleton]
        constructor
        · rintro ((rfl | hxrest) | hxR)
          · rfl
          · exfalso
            exact hrem ⟨x, Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hxrest))⟩
          · exfalso
            exact hrem ⟨x, Finset.mem_union.mpr (Or.inr hxR)⟩
        · rintro rfl
          exact Or.inl (Or.inl rfl)
      change KeysFirstSeparable plates K U
      rw [hUsingle]
      exact KeysFirstSeparable.singleton_key k hkK

theorem keys_removable_first {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K U : Finset P}
    (hnc : ∀ p q, p ≠ q → ¬ Collision (plates p) (plates q) 0)
    (hhand : ∀ k ∈ K, HandRule plates k)
    (hne : U.Nonempty)
    (hrem : (U \ K).Nonempty → Separable plates (U \ K)) :
    KeysFirstSeparable plates K U := by
  have heq : (U ∩ K).toList.toFinset ∪ (U \ K) = U := by
    ext x
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList,
      Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj : Disjoint (U ∩ K).toList.toFinset (U \ K) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx
    simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_inter] at hx
    simp [hx.2]
  have hRK : Disjoint (U \ K) K :=
    Finset.disjoint_left.mpr (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  have hksK : ∀ k ∈ (U ∩ K).toList, k ∈ K := by
    intro k hk
    rw [Finset.mem_toList] at hk
    exact (Finset.mem_inter.mp hk).2
  rw [← heq]
  exact keys_removable_first_list hnc hhand hRK hrem (U ∩ K).toList
    (Finset.nodup_toList _) hksK hdisj (by rw [heq]; exact hne)

/-- Under the hand rule and initial interior disjointness, a family is
separable iff its non-key subfamily is separable (when non-keys exist). -/
theorem separable_iff_separable_sdiff_keys {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K U : Finset P}
    (hnc : ∀ p q, p ≠ q → ¬ Collision (plates p) (plates q) 0)
    (hhand : ∀ k ∈ K, HandRule plates k)
    (hne : (U \ K).Nonempty) :
    Separable plates U ↔ Separable plates (U \ K) := by
  constructor
  · intro h
    exact h.restrict Finset.sdiff_subset hne
  · intro hrem
    obtain ⟨x, hx⟩ := hne
    have hUne : U.Nonempty := ⟨x, (Finset.mem_sdiff.mp hx).1⟩
    exact (keys_removable_first hnc hhand hUne (fun _ => hrem)).to_separable

theorem design_keys_removable_first {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {frame : EndpointFrame V} (D : Design frame) :
    KeysFirstSeparable D.plate D.keys Finset.univ := by
  have hne : (Finset.univ : Finset D.Part).Nonempty := ⟨Sum.inl (Classical.arbitrary V), Finset.mem_univ _⟩
  exact keys_removable_first D.interior_disjoint D.hand_rule hne
    (fun hrem => D.separable.restrict (Finset.subset_univ _) hrem)

/-! ## 5. Immediate collisions and local lock obstructions -/

def ImmediateCollision (p q : Plate) (d : Dir) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η → Collision p q (d.displacement t)

def GroupImmediateCollision {P : Type*} (plates : P → Plate) (S T : Finset P) (d : Dir) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
    ∃ p ∈ S, ∃ q ∈ T, Collision (plates p) (plates q) (d.displacement t)

private theorem box_not_locallyFree_iff_immediate (a b : Box) (d : Dir) :
    (¬ ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
      ¬ ∃ x, x ∈ (a.translate (d.displacement t)).openSet ∧ x ∈ b.openSet) ↔
    (∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
      ∃ x, x ∈ (a.translate (d.displacement t)).openSet ∧ x ∈ b.openSet) := by
  constructor
  · intro hnot
    have h : ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧ t < η ∧
        ∃ x, x ∈ (a.translate (d.displacement t)).openSet ∧ x ∈ b.openSet := by
      intro η hη
      by_contra hn
      apply hnot
      refine ⟨η, hη, ?_⟩
      intro t ht hlt hcol
      exact hn ⟨t, ht, hlt, hcol⟩
    obtain ⟨t₀, ht₀_pos, _, x₀, hx₀a, hx₀b⟩ := h 1 one_pos
    have htan : ∀ c : Axis, c ≠ d.axis → max (a.lo c) (b.lo c) < min (a.hi c) (b.hi c) := by
      intro c hc
      have h1 := hx₀a c
      have h2 := hx₀b c
      change a.lo c + d.displacement t₀ c < x₀ c ∧ x₀ c < a.hi c + d.displacement t₀ c at h1
      rw [Dir.displacement_of_ne d t₀ hc, add_zero, add_zero] at h1
      exact lt_min (max_lt (lt_trans h1.1 h1.2) (lt_trans h2.1 h1.2))
        (max_lt (lt_trans h1.1 h2.2) (lt_trans h2.1 h2.2))
    have hx₀a_ax := hx₀a d.axis
    have hx₀b_ax := hx₀b d.axis
    change a.lo d.axis + d.displacement t₀ d.axis < x₀ d.axis ∧
      x₀ d.axis < a.hi d.axis + d.displacement t₀ d.axis at hx₀a_ax
    rw [Dir.displacement_axis] at hx₀a_ax
    have ha_ax : a.lo d.axis < a.hi d.axis := by linarith [hx₀a_ax.1, hx₀a_ax.2]
    have hb_ax : b.lo d.axis < b.hi d.axis := by linarith [hx₀b_ax.1, hx₀b_ax.2]
    rcases Dir.sign_eq_one_or_neg_one d with hs | hs
    · rw [hs, mul_one] at hx₀a_ax
      have hη_pos : 0 < b.hi d.axis - a.lo d.axis := by linarith [hx₀a_ax.1, hx₀b_ax.2]
      have hle : b.lo d.axis ≤ a.hi d.axis := by
        by_contra hlt
        have hgt : a.hi d.axis < b.lo d.axis := lt_of_not_ge hlt
        obtain ⟨t₁, _, ht₁_lt, x₁, hx₁a, hx₁b⟩ := h (b.lo d.axis - a.hi d.axis) (sub_pos.mpr hgt)
        have h1 := hx₁a d.axis
        have h2 := hx₁b d.axis
        change a.lo d.axis + d.displacement t₁ d.axis < x₁ d.axis ∧
          x₁ d.axis < a.hi d.axis + d.displacement t₁ d.axis at h1
        rw [Dir.displacement_axis, hs, mul_one] at h1
        linarith [h1.2, h2.1]
      refine ⟨b.hi d.axis - a.lo d.axis, hη_pos, ?_⟩
      intro t ht hlt
      apply exists_mem_open_inter_of_lt
      intro c
      by_cases hc : c = d.axis
      · subst c
        change max (a.lo d.axis + d.displacement t d.axis) (b.lo d.axis) <
          min (a.hi d.axis + d.displacement t d.axis) (b.hi d.axis)
        rw [Dir.displacement_axis, hs, mul_one]
        exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) hb_ax)
      · change max (a.lo c + d.displacement t c) (b.lo c) <
          min (a.hi c + d.displacement t c) (b.hi c)
        rw [Dir.displacement_of_ne d t hc, add_zero, add_zero]
        exact htan c hc
    · rw [hs, mul_neg_one] at hx₀a_ax
      have hη_pos : 0 < a.hi d.axis - b.lo d.axis := by linarith [hx₀a_ax.2, hx₀b_ax.1]
      have hle : a.lo d.axis ≤ b.hi d.axis := by
        by_contra hlt
        have hgt : b.hi d.axis < a.lo d.axis := lt_of_not_ge hlt
        obtain ⟨t₁, _, ht₁_lt, x₁, hx₁a, hx₁b⟩ := h (a.lo d.axis - b.hi d.axis) (sub_pos.mpr hgt)
        have h1 := hx₁a d.axis
        have h2 := hx₁b d.axis
        change a.lo d.axis + d.displacement t₁ d.axis < x₁ d.axis ∧
          x₁ d.axis < a.hi d.axis + d.displacement t₁ d.axis at h1
        rw [Dir.displacement_axis, hs, mul_neg_one] at h1
        linarith [h1.1, h2.2]
      refine ⟨a.hi d.axis - b.lo d.axis, hη_pos, ?_⟩
      intro t ht hlt
      apply exists_mem_open_inter_of_lt
      intro c
      by_cases hc : c = d.axis
      · subst c
        change max (a.lo d.axis + d.displacement t d.axis) (b.lo d.axis) <
          min (a.hi d.axis + d.displacement t d.axis) (b.hi d.axis)
        rw [Dir.displacement_axis, hs, mul_neg_one]
        exact lt_min (max_lt (by linarith) (by linarith)) (max_lt (by linarith) hb_ax)
      · change max (a.lo c + d.displacement t c) (b.lo c) <
          min (a.hi c + d.displacement t c) (b.hi c)
        rw [Dir.displacement_of_ne d t hc, add_zero, add_zero]
        exact htan c hc
  · rintro ⟨η₁, hη₁, h1⟩ ⟨η₂, hη₂, h2⟩
    let t : ℝ := min η₁ η₂ / 2
    have hmin : 0 < min η₁ η₂ := lt_min hη₁ hη₂
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have ht1 : t < η₁ := by dsimp only [t]; linarith [min_le_left η₁ η₂]
    have ht2 : t < η₂ := by dsimp only [t]; linarith [min_le_right η₁ η₂]
    exact h2 t ht_pos ht2 (h1 t ht_pos ht1)

/-- For plates, failing `LocallyFree` in direction `d` is equivalent to an
immediate collision on a whole open interval `(0, η)`. -/
theorem not_locallyFree_iff_immediateCollision (p q : Plate) (d : Dir) :
    ¬ LocallyFree p q d ↔ ImmediateCollision p q d := by
  constructor
  · intro hnot
    let pairs := p.boxes.product q.boxes
    have hbad : ∃ ab ∈ pairs, ¬ ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
        ¬ ∃ x, x ∈ (ab.1.translate (d.displacement t)).openSet ∧ x ∈ ab.2.openSet := by
      by_contra hall
      apply hnot
      have hwin : ∀ ab ∈ pairs, ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
          ¬ ∃ x, x ∈ (ab.1.translate (d.displacement t)).openSet ∧ x ∈ ab.2.openSet := by
        intro ab hab
        by_contra hneg
        exact hall ⟨ab, hab, hneg⟩
      obtain ⟨η, hη, hQ⟩ := list_window pairs _ hwin
      refine ⟨η, hη, ?_⟩
      intro t ht hlt ⟨a, ha, b, hb, x, hxa, hxb⟩
      exact hQ t ht hlt (a, b) (List.mem_product.mpr ⟨ha, hb⟩) ⟨x, hxa, hxb⟩
    obtain ⟨⟨a, b⟩, hab, hpair⟩ := hbad
    obtain ⟨ha, hb⟩ := List.mem_product.mp hab
    obtain ⟨η, hη, hcol⟩ := (box_not_locallyFree_iff_immediate a b d).mp hpair
    exact ⟨η, hη, fun t ht hlt =>
      let ⟨x, hxa, hxb⟩ := hcol t ht hlt
      ⟨a, ha, b, hb, x, hxa, hxb⟩⟩
  · rintro ⟨η₁, hη₁, h1⟩ ⟨η₂, hη₂, h2⟩
    let t : ℝ := min η₁ η₂ / 2
    have hmin : 0 < min η₁ η₂ := lt_min hη₁ hη₂
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have ht1 : t < η₁ := by dsimp only [t]; linarith [min_le_left η₁ η₂]
    have ht2 : t < η₂ := by dsimp only [t]; linarith [min_le_right η₁ η₂]
    exact h2 t ht_pos ht2 (h1 t ht_pos ht1)

theorem not_mem_F_iff_immediateCollision (p q : Plate) (d : Dir) :
    d ∉ F p q ↔ ImmediateCollision p q d := by
  rw [mem_F]
  exact not_locallyFree_iff_immediateCollision p q d

theorem localLock_cut_immediate_collision {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K : Finset P} (hlock : LocalLock plates K)
    {S : Finset P} (hSne : S.Nonempty) (hSuni : S ≠ Finset.univ)
    (hSK : ¬ S ⊆ K) (hCK : ¬ (Finset.univ \ S) ⊆ K) (d : Dir) :
    ∃ p ∈ S, ∃ q ∈ Finset.univ \ S, ImmediateCollision (plates p) (plates q) d := by
  classical
  have hncut := hlock S hSne hSuni hSK hCK d
  by_contra hnone
  apply hncut
  intro p hp q hq
  by_contra hnotF
  have himm := (not_mem_F_iff_immediateCollision (plates p) (plates q) d).mp hnotF
  exact hnone ⟨p, hp, q, hq, himm⟩

/-- (3) Under `LocalLock`, every nonempty non-key group not containing all
non-keys has, for every ray `d`, an immediate collision (both for a fixed pair
and for the group over an open interval `(0, η)`). -/
theorem localLock_nonkey_group_immediate_collision {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K : Finset P} (hlock : LocalLock plates K)
    {S : Finset P} (hSne : S.Nonempty) (hSnonkey : S ⊆ Finset.univ \ K)
    (hSnotAll : S ≠ Finset.univ \ K) (d : Dir) :
    (∃ p ∈ S, ∃ q ∈ Finset.univ \ S, ImmediateCollision (plates p) (plates q) d) ∧
      GroupImmediateCollision plates S (Finset.univ \ S) d := by
  have hSK : ¬ S ⊆ K := by
    intro hsub
    obtain ⟨p, hp⟩ := hSne
    exact (Finset.mem_sdiff.mp (hSnonkey hp)).2 (hsub hp)
  have hdiff : ((Finset.univ \ K) \ S).Nonempty := by
    refine Finset.sdiff_nonempty.mpr ?_
    intro hsub
    exact hSnotAll (Finset.Subset.antisymm hSnonkey hsub)
  obtain ⟨q, hq⟩ := hdiff
  obtain ⟨hqNK, hqS⟩ := Finset.mem_sdiff.mp hq
  have hqK : q ∉ K := (Finset.mem_sdiff.mp hqNK).2
  have hqC : q ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqS⟩
  have hSuni : S ≠ Finset.univ := fun heq => hqS (heq ▸ Finset.mem_univ q)
  have hCK : ¬ (Finset.univ \ S) ⊆ K := fun hsub => hqK (hsub hqC)
  obtain ⟨p, hp, q', hq', η, hη, hcol⟩ :=
    localLock_cut_immediate_collision hlock hSne hSuni hSK hCK d
  exact ⟨⟨p, hp, q', hq', η, hη, hcol⟩, ⟨η, hη, fun t ht hlt => ⟨p, hp, q', hq', hcol t ht hlt⟩⟩⟩

/-- Under `LocalLock`, local obstructions survive under arbitrary finite
coordinate polylines (`AxisPath`): no admissible non-key cut can start any
polyline separation. -/
theorem localLock_no_nonkey_polyline {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K : Finset P} (hlock : LocalLock plates K)
    {S : Finset P} (hSne : S.Nonempty) (hSuni : S ≠ Finset.univ)
    (hSK : ¬ S ⊆ K) (hCK : ¬ (Finset.univ \ S) ⊆ K) (γ : AxisPath) :
    ¬ WholeMotionFree plates S (Finset.univ \ S) γ := by
  intro hfree
  obtain ⟨p, hp, q, hq, η₁, hη₁, hcol⟩ :=
    localLock_cut_immediate_collision hlock hSne hSuni hSK hCK γ.firstDirection
  obtain ⟨η₂, hη₂, htrace⟩ := γ.firstDirection_trace
  let t : ℝ := min η₁ η₂ / 2
  have hmin : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht1 : t < η₁ := by dsimp only [t]; linarith [min_le_left η₁ η₂]
  have ht2 : t ≤ η₂ := by dsimp only [t]; linarith [min_le_right η₁ η₂]
  exact hfree p hp q hq _ (htrace t ht_pos.le ht2) (hcol t ht_pos ht1)

theorem localLock_no_pure_nonkey_polyline {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K : Finset P} (hlock : LocalLock plates K)
    {S : Finset P} (hSne : S.Nonempty) (hSnonkey : S ⊆ Finset.univ \ K)
    (hSnotAll : S ≠ Finset.univ \ K) (γ : AxisPath) :
    ¬ WholeMotionFree plates S (Finset.univ \ S) γ := by
  intro hfree
  obtain ⟨⟨p, hp, q, hq, η₁, hη₁, hcol⟩, _⟩ :=
    localLock_nonkey_group_immediate_collision hlock hSne hSnonkey hSnotAll γ.firstDirection
  obtain ⟨η₂, hη₂, htrace⟩ := γ.firstDirection_trace
  let t : ℝ := min η₁ η₂ / 2
  have hmin : 0 < min η₁ η₂ := lt_min hη₁ hη₂
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht1 : t < η₁ := by dsimp only [t]; linarith [min_le_left η₁ η₂]
  have ht2 : t ≤ η₂ := by dsimp only [t]; linarith [min_le_right η₁ η₂]
  exact hfree p hp q hq _ (htrace t ht_pos.le ht2) (hcol t ht_pos ht1)

/-- In any locally locked assembly, the first split of `Finset.univ` in a
`Separable` tree must put all parts on at least one shore inside `K`. -/
theorem localLock_first_split_shore_keys {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {K S T : Finset P} (hlock : LocalLock plates K)
    (hSne : S.Nonempty) (hTne : T.Nonempty) (hDisj : Disjoint S T)
    (hUnion : S ∪ T = Finset.univ) {γ : AxisPath} (hfree : WholeMotionFree plates S T γ) :
    S ⊆ K ∨ T ⊆ K := by
  classical
  have hT_eq : Finset.univ \ S = T := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro hxS
      rcases Finset.mem_union.mp (hUnion.symm ▸ Finset.mem_univ x) with h | h
      · exact absurd h hxS
      · exact h
    · intro hxT hxS
      exact Finset.disjoint_left.mp hDisj hxS hxT
  have hSuni : S ≠ Finset.univ := by
    intro heq
    obtain ⟨q, hqT⟩ := hTne
    exact Finset.disjoint_left.mp hDisj (heq.symm ▸ Finset.mem_univ q) hqT
  by_cases hSK : S ⊆ K
  · exact Or.inl hSK
  · right
    by_contra hTK
    have hCK : ¬ (Finset.univ \ S) ⊆ K := hT_eq ▸ hTK
    exact localLock_no_nonkey_polyline hlock hSne hSuni hSK hCK γ (by rw [hT_eq]; exact hfree)

/-! ## 6. CutFree and LowerBound helper lemmas -/

@[simp] theorem mem_M {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U S : Finset P} {d : Dir} :
    d ∈ M plates U S ↔ CutFree plates U S d := by
  classical
  simp [M]

theorem cutFree_symm {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U S : Finset P} (hSU : S ⊆ U) (d : Dir) :
    CutFree plates U S d ↔ CutFree plates U (U \ S) (-d) := by
  constructor
  · intro h p hp q hq
    obtain ⟨hqU, hqUS⟩ := Finset.mem_sdiff.mp hq
    have hqS : q ∈ S := by
      by_contra hnot
      exact hqUS (Finset.mem_sdiff.mpr ⟨hqU, hnot⟩)
    rw [mem_F_reverse, Dir.neg_neg]
    exact h q hqS p hp
  · intro h p hp q hq
    rw [mem_F_reverse]
    exact h q hq p (Finset.mem_sdiff.mpr ⟨hSU hp, fun hq' => (Finset.mem_sdiff.mp hq').2 hp⟩)

theorem cutFree_mono {P : Type*} [DecidableEq P]
    {plates : P → Plate} {U U' S : Finset P} {d : Dir}
    (hUU : U' ⊆ U) (h : CutFree plates U S d) : CutFree plates U' S d :=
  fun p hp q hq =>
    let ⟨hqU', hqS⟩ := Finset.mem_sdiff.mp hq
    h p hp q (Finset.mem_sdiff.mpr ⟨hUU hqU', hqS⟩)

theorem cutFree_of_freeRay {P : Type*} [Fintype P] [DecidableEq P]
    {plates : P → Plate} {S : Finset P} {k : P} {d : Dir}
    (hkS : k ∈ S) (hray : d ∈ FreeRays plates k)
    (hother : ∀ p ∈ S, p ≠ k → ∀ q ∈ Finset.univ \ S, d ∈ F (plates p) (plates q)) :
    CutFree plates Finset.univ S d := by
  intro p hp q hq
  by_cases hpk : p = k
  · subst p
    have hqk : q ≠ k := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hkS)
    exact mem_FreeRays.mp hray q hqk
  · exact hother p hp hpk q hq

end Conj1
