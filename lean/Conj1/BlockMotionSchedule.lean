import Mathlib
import Conj1.BlockGeomPaths
import Conj1.BlockGeom

/-!
# Literal block paths and their rank-ordered removal schedule

This module depends only on the already independent model/path/lock layer.
The actual plate family is a parameter. Ordinary global material bounds and
the support gap imply every X/Y tail and every Z-vs-X/Z tail; only the finite
prefixes and the remaining Z-vs-Y box classification are geometric inputs.
No existence of those inputs, or of a completed routed construction, is
asserted here. The key is removed first, so its larger 6h material bound is
never used as though it were the ordinary 3h bound.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

variable {P : Type*} [DecidableEq P]

/-- Trace inclusions used to extract finite segments or the tail from a
whole routed-path theorem. Endpoints are included. -/
theorem twoStep_first_mem (s1 s2 : AxisSegment) (dir : Dir)
    (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ s1.length) :
    s1.direction.displacement t ∈ (twoStepPath s1 s2 dir).trace := by
  exact Or.inl (Or.inl ⟨t, ht, htop, rfl⟩)

theorem twoStep_second_mem (s1 s2 : AxisSegment) (dir : Dir)
    (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ s2.length) :
    s1.offset+s2.direction.displacement t ∈ (twoStepPath s1 s2 dir).trace := by
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨t, ht, htop, ?_⟩
  abel

theorem twoStep_tail_mem (s1 s2 : AxisSegment) (dir : Dir)
    (t : ℝ) (ht : 0 ≤ t) :
    s1.offset+s2.offset+dir.displacement t ∈ (twoStepPath s1 s2 dir).trace := by
  apply Or.inr
  refine ⟨t, ht, ?_⟩
  simp only [twoStepPath, prefixEnd, add_zero, add_assoc]

theorem zTail_mem_zPath (h Delta : ℝ) (hh : 0 < h) (hD : 0 < Delta)
    (t : ℝ) (ht : 0 ≤ t) : zTail h Delta t ∈ (zPath h Delta hh hD).trace := by
  exact twoStep_tail_mem _ _ _ t ht

/-- Two z-normal plates with the same support have a common interior normal
coordinate. If a horizontal translate is free, its xy projections are
disjoint, and every subsequent z translation is free as well. -/
theorem same_z_support_free_normal_shift {p q : Plate}
    (hp : p.normal = .z) (hq : q.normal = .z) (hs : p.support = q.support)
    (u : Point) (huz : u .z = 0) (hfree : ¬ Collision p q u) (t : ℝ) :
    ¬ Collision p q (u+Dir.posZ.displacement t) := by
  rintro ⟨a, ha, b, hb, x, hxa, hxb⟩
  apply hfree
  refine ⟨a, ha, b, hb, (fun i => if i = .z then p.support else x i), ?_, ?_⟩
  · intro i
    cases i with
    | x => simpa [Box.translate, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hxa .x
    | y => simpa [Box.translate, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hxa .y
    | z =>
      have hlo := box_normal_lo p a ha
      have hhi := box_normal_hi p a ha
      rw [hp] at hlo hhi
      change a.lo .z+u .z < p.support ∧ p.support < a.hi .z+u .z
      rw [hlo, hhi, huz]
      constructor <;> linarith [p.thickness_pos]
  · intro i
    cases i with
    | x => simpa using hxb .x
    | y => simpa using hxb .y
    | z =>
      have hlo := box_normal_lo q b hb
      have hhi := box_normal_hi q b hb
      rw [hq] at hlo hhi
      change b.lo .z < p.support ∧ p.support < b.hi .z
      rw [hlo, hhi, hs]
      constructor <;> linarith [q.thickness_pos]

/-- Scalar data of an actual plate family. Every bound ranges over complete
constituent lists, including all residual receiver and connector material. -/
structure ScheduleParameters (plates : P → Plate) where
  key : P
  h : ℝ
  aMin : ℝ
  aMax : ℝ
  bMax : ℝ
  hpos : 0 < h
  hsmall : h < 1/4
  a_order : aMin ≤ aMax
  thickness : ∀ p, (plates p).halfThickness = h
  x_supports : ∀ p, (plates p).normal = .x →
    aMin ≤ (plates p).support ∧ (plates p).support ≤ aMax
  y_supports : ∀ p, (plates p).normal = .y → (plates p).support ≤ bMax
  nonX_upper_x : ∀ p, p ≠ key → (plates p).normal ≠ .x →
    UpperBound (plates p) .x (aMax+3*h)
  cap_upper_y : ∀ p, p ≠ key → (plates p).normal = .z →
    UpperBound (plates p) .y (bMax+3*h)
  z_support_gap : ∀ p q, (plates p).normal = .z → (plates q).normal = .z →
    (plates p).support ≠ (plates q).support →
      20*h < |(plates p).support-(plates q).support|

namespace ScheduleParameters

variable {plates : P → Plate} (d : ScheduleParameters plates)

def delta : ℝ := d.aMax-d.aMin+1

theorem delta_pos : 0 < d.delta := by
  dsimp [delta]
  linarith [d.a_order]

def path (p : P) : AxisPath :=
  if p = d.key then keyPath
  else if hx : (plates p).normal = .x then
    xPath (plates p).support d.aMax d.h d.hpos (d.x_supports p hx).2
  else if hy : (plates p).normal = .y then
    yPath (plates p).support d.bMax d.h d.delta d.hpos (d.y_supports p hy) d.delta_pos
  else zPath d.h d.delta d.hpos d.delta_pos

@[simp] theorem path_key : d.path d.key = keyPath := by simp [path]

theorem path_x (p : P) (hp : p ≠ d.key) (hn : (plates p).normal = .x) :
    d.path p = xPath (plates p).support d.aMax d.h d.hpos (d.x_supports p hn).2 := by
  simp [path, hp, hn]

theorem path_y (p : P) (hp : p ≠ d.key) (hn : (plates p).normal = .y) :
    d.path p = yPath (plates p).support d.bMax d.h d.delta d.hpos
      (d.y_supports p hn) d.delta_pos := by
  simp [path, hp, hn]

theorem path_z (p : P) (hp : p ≠ d.key) (hn : (plates p).normal = .z) :
    d.path p = zPath d.h d.delta d.hpos d.delta_pos := by
  simp [path, hp, hn]

theorem normal_lo (p : P) :
    LowerBound (plates p) (plates p).normal ((plates p).support-d.h) := by
  simpa only [d.thickness p] using normal_lowerBound (plates p)

theorem normal_hi (p : P) :
    UpperBound (plates p) (plates p).normal ((plates p).support+d.h) := by
  simpa only [d.thickness p] using normal_upperBound (plates p)

theorem ordinary_upper_x (p : P) (hp : p ≠ d.key) :
    UpperBound (plates p) .x (d.aMax+3*d.h) := by
  by_cases hn : (plates p).normal = .x
  · intro b hb
    have h := d.normal_hi p b hb
    rw [hn] at h
    linarith [(d.x_supports p hn).2, d.hpos]
  · exact d.nonX_upper_x p hp hn

theorem x_lower (p : P) (hn : (plates p).normal = .x) :
    LowerBound (plates p) .x (d.aMin-d.h) := by
  intro b hb
  have h := d.normal_lo p b hb
  rw [hn] at h
  linarith [(d.x_supports p hn).1]

theorem ordinary_nonX_upper_y (p : P) (hp : p ≠ d.key)
    (hn : (plates p).normal ≠ .x) :
    UpperBound (plates p) .y (d.bMax+3*d.h) := by
  cases ha : (plates p).normal with
  | x => exact (hn ha).elim
  | y =>
    intro b hb
    have h := d.normal_hi p b hb
    rw [ha] at h
    linarith [d.y_supports p ha, d.hpos]
  | z => exact d.cap_upper_y p hp ha

theorem x_tail (p q : P) (hp : (plates p).normal = .x)
    (hq : q ≠ d.key) (t : ℝ) :
    ¬ Collision (plates p) (plates q)
      (xTail (plates p).support d.aMax d.h t) := by
  apply x_tail_free d.hpos
  · simpa only [hp] using d.normal_lo p
  · exact d.ordinary_upper_x q hq

theorem y_tail (p q : P) (hpk : p ≠ d.key) (hp : (plates p).normal = .y)
    (hqk : q ≠ d.key) (t : ℝ) :
    ¬ Collision (plates p) (plates q)
      (yTail (plates p).support d.bMax d.h d.delta t) := by
  apply y_tail_free d.hpos d.hsmall (d.ordinary_upper_x p hpk)
  · simpa only [hp] using d.normal_lo p
  · by_cases hq : (plates q).normal = .x
    · exact Or.inl (d.x_lower q hq)
    · exact Or.inr (d.ordinary_nonX_upper_y q hqk hq)

theorem z_tail_x (p q : P) (hpk : p ≠ d.key)
    (hq : (plates q).normal = .x) (t : ℝ) :
    ¬ Collision (plates p) (plates q) (zTail d.h d.delta t) :=
  z_tail_avoids_x d.hsmall (d.ordinary_upper_x p hpk) (d.x_lower q hq) t

theorem z_tail_z (p q : P) (hp : (plates p).normal = .z)
    (hq : (plates q).normal = .z) (t : ℝ) :
    ¬ Collision (plates p) (plates q) (zTail d.h d.delta t) := by
  have hmargin : ∃ g : ℝ, 20*d.h < g ∧
      ((plates p).support ≠ (plates q).support →
        g ≤ |(plates p).support-(plates q).support|) := by
    by_cases he : (plates p).support = (plates q).support
    · refine ⟨20*d.h+1, by linarith, ?_⟩
      intro hne
      exact (hne he).elim
    · exact ⟨|(plates p).support-(plates q).support|,
        d.z_support_gap p q hp hq he, fun _ => le_rfl⟩
  obtain ⟨g, hg, hgap⟩ := hmargin
  apply z_tail_avoids_z d.hpos hg hgap
  · simpa only [hp] using d.normal_lo p
  · simpa only [hp] using d.normal_hi p
  · simpa only [hq] using d.normal_lo q
  · simpa only [hq] using d.normal_hi q

/-- A direct constructor for the Z--Y tail input from the full pairwise
material classification. A whole-path transport theorem may supply the
same input without recovering box inequalities from collision freedom. -/
theorem z_y_tail_of_boxes (p q : P)
    (hboxes : ∀ a ∈ (plates p).boxes, ∀ b ∈ (plates q).boxes,
      a.hi .x-d.delta ≤ b.lo .x ∨ b.hi .x ≤ a.lo .x-d.delta ∨
      b.hi .z ≤ a.lo .z+5*d.h ∨ a.hi .z+5*d.h ≤ b.lo .z ∨ a.hi .y ≤ b.lo .y) :
    ∀ t : ℝ, 0 ≤ t → ¬ Collision (plates p) (plates q) (zTail d.h d.delta t) := by
  intro t ht
  exact z_tail_avoids_y ht hboxes

/-- After the common -Delta first stage, any further displacement with zero
x component stays to the left of every complete X plate. -/
theorem negX_endpoint_free (p q : P) (hpk : p ≠ d.key)
    (hq : (plates q).normal = .x) (u : Point) (hu : u .x = -d.delta) :
    ¬ Collision (plates p) (plates q) u := by
  apply noCollision_of_upper_lower (d.ordinary_upper_x p hpk) (d.x_lower q hq)
  rw [hu]
  dsimp [delta]
  linarith [d.hsmall]

/-- A Z--Z finite lift follows from the already proved horizontal endpoint.
Different supports use the strict support gap; repeated supports use actual
xy projection separation recovered from endpoint collision freedom. -/
theorem z_lift_z (p q : P) (hp : (plates p).normal = .z)
    (hq : (plates q).normal = .z)
    (hfirst : ¬ Collision (plates p) (plates q) (Dir.negX.displacement d.delta))
    (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 5*d.h) :
    ¬ Collision (plates p) (plates q)
      (Dir.negX.displacement d.delta+Dir.posZ.displacement t) := by
  by_cases hs : (plates p).support = (plates q).support
  · exact same_z_support_free_normal_shift hp hq hs
      (Dir.negX.displacement d.delta)
      (by simp [Dir.displacement, Dir.vec, Dir.axis]) hfirst t
  · have hsep := unequal_support_lift_sweep d.hpos (d.z_support_gap p q hp hq hs)
      hs le_rfl ht htop
    rcases hsep with hsep | hsep
    · apply noCollision_of_upper_lower
        (show UpperBound (plates p) .z ((plates p).support+d.h) by
          simpa only [hp] using d.normal_hi p)
        (show LowerBound (plates q) .z ((plates q).support-d.h) by
          simpa only [hq] using d.normal_lo q)
      simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hsep.le
    · apply noCollision_of_lower_upper
        (show LowerBound (plates p) .z ((plates p).support-d.h) by
          simpa only [hp] using d.normal_lo p)
        (show UpperBound (plates q) .z ((plates q).support+d.h) by
          simpa only [hq] using d.normal_hi q)
      simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hsep.le

end ScheduleParameters

/-- Explicit geometric obligations remaining after all universal whole-tail
bounds have been discharged. These inputs must be proved from actual routed
material; this structure has no asserted inhabitant. -/
structure PrefixGeometry {plates : P → Plate}
    (d : ScheduleParameters plates) (rank : P → ℕ) : Prop where
  x_first : ∀ p q, p ≠ d.key → q ≠ d.key → rank p < rank q →
    (plates p).normal = .x → ∀ t : ℝ, 0 ≤ t → t ≤ 12*d.h →
      ¬ Collision (plates p) (plates q) (Dir.posY.displacement t)
  x_second : ∀ p q, p ≠ d.key → q ≠ d.key → rank p < rank q →
    (plates p).normal = .x → ∀ t : ℝ, 0 ≤ t → t ≤ d.aMax-(plates p).support+5*d.h →
      ¬ Collision (plates p) (plates q)
        (Dir.posY.displacement (12*d.h)+Dir.posX.displacement t)
  y_first : ∀ p q, p ≠ d.key → q ≠ d.key → rank p < rank q →
    (plates p).normal = .y → ∀ t : ℝ, 0 ≤ t → t ≤ d.delta →
      ¬ Collision (plates p) (plates q) (Dir.negX.displacement t)
  y_second : ∀ p q, p ≠ d.key → q ≠ d.key → rank p < rank q →
    (plates p).normal = .y → ∀ t : ℝ, 0 ≤ t → t ≤ d.bMax-(plates p).support+5*d.h →
      ¬ Collision (plates p) (plates q)
        (Dir.negX.displacement d.delta+Dir.posY.displacement t)
  z_first : ∀ p q, p ≠ d.key → q ≠ d.key → rank p < rank q →
    (plates p).normal = .z → ∀ t : ℝ, 0 ≤ t → t ≤ d.delta →
      ¬ Collision (plates p) (plates q) (Dir.negX.displacement t)
  z_second : ∀ p q, p ≠ d.key → q ≠ d.key → rank p < rank q →
    (plates p).normal = .z → ∀ t : ℝ, 0 ≤ t → t ≤ 5*d.h →
      ¬ Collision (plates p) (plates q)
        (Dir.negX.displacement d.delta+Dir.posZ.displacement t)
  z_y_tail : ∀ p q, p ≠ d.key → q ≠ d.key → rank p < rank q →
    (plates p).normal = .z → (plates q).normal = .y →
    ∀ t : ℝ, 0 ≤ t → ¬ Collision (plates p) (plates q) (zTail d.h d.delta t)

theorem ordinary_pair_path_free {plates : P → Plate}
    (d : ScheduleParameters plates) (rank : P → ℕ) (geom : PrefixGeometry d rank)
    (p q : P) (hpk : p ≠ d.key) (hqk : q ≠ d.key) (hr : rank p < rank q) :
    ∀ u ∈ (d.path p).trace, ¬ Collision (plates p) (plates q) u := by
  cases hp : (plates p).normal with
  | x =>
    rw [d.path_x p hpk hp]
    unfold xPath
    apply twoStepPath_free
    · exact geom.x_first p q hpk hqk hr hp
    · exact geom.x_second p q hpk hqk hr hp
    · intro t _
      exact d.x_tail p q hp hqk t
  | y =>
    rw [d.path_y p hpk hp]
    unfold yPath
    apply twoStepPath_free
    · exact geom.y_first p q hpk hqk hr hp
    · exact geom.y_second p q hpk hqk hr hp
    · intro t _
      exact d.y_tail p q hpk hp hqk t
  | z =>
    rw [d.path_z p hpk hp]
    unfold zPath
    apply twoStepPath_free
    · exact geom.z_first p q hpk hqk hr hp
    · exact geom.z_second p q hpk hqk hr hp
    · intro t ht
      cases hq : (plates q).normal with
      | x => exact d.z_tail_x p q hpk hq t
      | y => exact geom.z_y_tail p q hpk hqk hr hp hq t ht
      | z => exact d.z_tail_z p q hp hq t

theorem ordinary_order_pairwise {plates : P → Plate}
    (d : ScheduleParameters plates) (rank : P → ℕ) (geom : PrefixGeometry d rank)
    (order : List P) (hnonkey : ∀ p ∈ order, p ≠ d.key)
    (hranks : order.Pairwise (fun p q => rank p < rank q)) :
    order.Pairwise (fun p q => ∀ u ∈ (d.path p).trace,
      ¬ Collision (plates p) (plates q) u) := by
  induction order with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨hp, hrest⟩ := List.pairwise_cons.mp hranks
    apply List.pairwise_cons.mpr
    constructor
    · intro q hq
      exact ordinary_pair_path_free d rank geom p q
        (hnonkey p (by simp)) (hnonkey q (by simp [hq])) (hp q hq)
    · exact ih (fun q hq => hnonkey q (by simp [hq])) hrest

/- -/
theorem rank_order_nodup (rank : P → ℕ) (order : List P)
    (hranks : order.Pairwise (fun p q => rank p < rank q)) : order.Nodup := by
  induction order with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨hp, hrest⟩ := List.pairwise_cons.mp hranks
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hrest⟩
    intro hmem
    exact Nat.lt_irrefl (rank p) (hp p hmem)

theorem key_path_free_of_ray {p q : Plate}
    (h : ∀ t : ℝ, 0 ≤ t → ¬ Collision p q (Dir.posZ.displacement t)) :
    ∀ u ∈ keyPath.trace, ¬ Collision p q u := by
  intro u hu
  change u ∈ ({0} : Set Point) ∪
    {u | ∃ t : ℝ, 0 ≤ t ∧ u = 0+Dir.posZ.displacement t} at hu
  rcases hu with hu | ⟨t, ht, rfl⟩
  · have hu' : u = 0 := hu
    subst u
    simpa only [Dir.displacement_zero] using h 0 le_rfl
  · simpa only [zero_add] using h t ht

/-- The complete key-first rank schedule. The key ray is independently
provided by its actual whole closed-front proof, including initial freedom. -/
theorem complete_order_pairwise {plates : P → Plate}
    (d : ScheduleParameters plates) (rank : P → ℕ) (geom : PrefixGeometry d rank)
    (order : List P) (hnonkey : ∀ p ∈ order, p ≠ d.key)
    (hranks : order.Pairwise (fun p q => rank p < rank q))
    (hkey : ∀ q, q ≠ d.key → ∀ t : ℝ, 0 ≤ t →
      ¬ Collision (plates d.key) (plates q) (Dir.posZ.displacement t)) :
    (d.key::order).Pairwise (fun p q => ∀ u ∈ (d.path p).trace,
      ¬ Collision (plates p) (plates q) u) := by
  apply List.pairwise_cons.mpr
  constructor
  · intro q hq
    rw [d.path_key]
    exact key_path_free_of_ray (hkey q (hnonkey q hq))
  · exact ordinary_order_pairwise d rank geom order hnonkey hranks

theorem complete_schedule_separable {plates : P → Plate}
    (d : ScheduleParameters plates) (rank : P → ℕ) (geom : PrefixGeometry d rank)
    (order : List P) (hnonkey : ∀ p ∈ order, p ≠ d.key)
    (hranks : order.Pairwise (fun p q => rank p < rank q))
    (hkey : ∀ q, q ≠ d.key → ∀ t : ℝ, 0 ≤ t →
      ¬ Collision (plates d.key) (plates q) (Dir.posZ.displacement t)) :
    Separable plates (d.key::order).toFinset := by
  apply separable_of_schedule plates d.path (d.key::order)
  · exact List.nodup_cons.mpr
      ⟨by intro hk; exact hnonkey d.key hk rfl, rank_order_nodup rank order hranks⟩
  · simp
  · exact complete_order_pairwise d rank geom order hnonkey hranks hkey

theorem complete_schedule_univ [Fintype P] {plates : P → Plate}
    (d : ScheduleParameters plates) (rank : P → ℕ) (geom : PrefixGeometry d rank)
    (order : List P) (hnonkey : ∀ p ∈ order, p ≠ d.key)
    (hranks : order.Pairwise (fun p q => rank p < rank q))
    (hcover : ∀ p, p = d.key ∨ p ∈ order)
    (hkey : ∀ q, q ≠ d.key → ∀ t : ℝ, 0 ≤ t →
      ¬ Collision (plates d.key) (plates q) (Dir.posZ.displacement t)) :
    Separable plates Finset.univ := by
  have heq : (d.key::order).toFinset = Finset.univ := by
    ext p
    simp only [List.mem_toFinset, List.mem_cons, Finset.mem_univ, iff_true]
    exact hcover p
  rw [← heq]
  exact complete_schedule_separable d rank geom order hnonkey hranks hkey

/-- The non-key list is constructed by finite sorting of the injective
geometric rank. Coverage and strict Pairwise order are conclusions. -/
theorem exists_increasing_nonkey_order [Fintype P] (rank : P → ℕ)
    (hinj : Function.Injective rank) (key : P) :
    ∃ order : List P, (∀ p ∈ order, p ≠ key) ∧
      order.Pairwise (fun p q => rank p < rank q) ∧
      (∀ p, p = key ∨ p ∈ order) := by
  classical
  let rel : P → P → Prop := fun p q => rank p ≤ rank q
  letI : IsTrans P rel := ⟨fun _ _ _ => Nat.le_trans⟩
  letI : Std.Antisymm rel := ⟨fun _ _ hpq hqp => hinj (Nat.le_antisymm hpq hqp)⟩
  letI : Std.Total rel := ⟨fun _ _ => Nat.le_total _ _⟩
  let order := (Finset.univ \ {key}).sort rel
  have hmem : ∀ p, p ∈ order ↔ p ≠ key := by
    intro p
    simp [order]
  have hle : order.Pairwise rel := Finset.pairwise_sort _ _
  have hne : order.Pairwise (fun p q => p ≠ q) := Finset.sort_nodup _ _
  refine ⟨order, fun p hp => (hmem p).mp hp, ?_, ?_⟩
  · apply (hle.and hne).imp
    intro p q hpq
    have hw : rank p ≤ rank q := hpq.1
    have hs : rank p ≠ rank q := fun he => hpq.2 (hinj he)
    omega
  · intro p
    by_cases hp : p = key
    · exact Or.inl hp
    · exact Or.inr ((hmem p).mpr hp)

theorem complete_schedule_of_injective_rank [Fintype P] {plates : P → Plate}
    (d : ScheduleParameters plates) (rank : P → ℕ) (hinj : Function.Injective rank)
    (geom : PrefixGeometry d rank)
    (hkey : ∀ q, q ≠ d.key → ∀ t : ℝ, 0 ≤ t →
      ¬ Collision (plates d.key) (plates q) (Dir.posZ.displacement t)) :
    Separable plates Finset.univ := by
  obtain ⟨order, hnonkey, hranks, hcover⟩ := exists_increasing_nonkey_order rank hinj d.key
  exact complete_schedule_univ d rank geom order hnonkey hranks hcover hkey

#print axioms ScheduleParameters.x_tail
#print axioms ScheduleParameters.y_tail
#print axioms ScheduleParameters.z_tail_z
#print axioms ordinary_pair_path_free
#print axioms complete_schedule_univ
#print axioms complete_schedule_of_injective_rank

end BlockMotion
end Conj1
