import Conj1.LetterASeparation

/-!
# Compact protection zones for the common-thickness construction

The clearance outside a contact guard is proved for the entire compact pair
space, including pairs with one point inside and one point outside the guard.
The two compact sets `P \\ U` and `Q \\ U` suffice; no compactness of a
punctured open collar is assumed. These lemmas do not construct the profiles.
-/

namespace Conj1.LetterA

theorem compact_closed_clearance {X : Type*} [MetricSpace X]
    {S T : Set X} (hS : IsCompact S) (hT : IsClosed T)
    (hd : Disjoint S T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ∀ y ∈ T, ε ≤ dist x y := by
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hS hT hd
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro x hx y hy
  have hh := h x hx y hy
  rw [edist_nndist, ENNReal.coe_lt_coe] at hh
  have hh' : (r : ℝ) < dist x y := by
    rw [← coe_nndist]
    exact_mod_cast hh
  exact hh'.le

/-- A compact subset of an open guard has a uniform exterior clearance. -/
theorem compact_guard_margin {X : Type*} [MetricSpace X]
    {K V : Set X} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K, ∀ x, dist x p < ε → x ∈ V := by
  have hd : Disjoint K Vᶜ := Set.disjoint_left.mpr (by
    intro p hp hn
    exact hn (hKV hp))
  obtain ⟨ε, hε, hdist⟩ := compact_closed_clearance hK hV.isClosed_compl hd
  refine ⟨ε, hε, ?_⟩
  intro p hp x hx
  by_contra hn
  have hh := hdist p hp x hn
  rw [dist_comm] at hh
  exact (not_lt_of_ge hh) hx

/-- Close points of two compact sets must both be inside a guard covering
their entire intersection. This is exactly the pair-space exclusion step. -/
theorem compact_pair_guard {X : Type*} [MetricSpace X]
    {P Q U : Set X} (hP : IsCompact P) (hQ : IsCompact Q)
    (hU : IsOpen U) (hcontact : P ∩ Q ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ P, ∀ q ∈ Q,
      dist p q < δ → p ∈ U ∧ q ∈ U := by
  have hPU : IsCompact (P ∩ Uᶜ) := hP.inter_right hU.isClosed_compl
  have hQU : IsCompact (Q ∩ Uᶜ) := hQ.inter_right hU.isClosed_compl
  have hdP : Disjoint (P ∩ Uᶜ) Q := Set.disjoint_left.mpr (by
    intro p hp hq
    exact hp.2 (hcontact ⟨hp.1, hq⟩))
  have hdQ : Disjoint (Q ∩ Uᶜ) P := Set.disjoint_left.mpr (by
    intro q hq hp
    exact hq.2 (hcontact ⟨hp, hq.1⟩))
  obtain ⟨a, ha, hda⟩ := compact_closed_clearance hPU hQ.isClosed hdP
  obtain ⟨b, hb, hdb⟩ := compact_closed_clearance hQU hP.isClosed hdQ
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro p hp q hq hpq
  constructor
  · by_contra hnot
    exact (not_lt_of_ge (hda p ⟨hp, hnot⟩ q hq))
      (hpq.trans_le (min_le_left _ _))
  · by_contra hnot
    have hh := hdb q ⟨hq, hnot⟩ p hp
    rw [dist_comm] at hh
    exact (not_lt_of_ge hh) (hpq.trans_le (min_le_right _ _))

/-- Normal thickening, and any trimming followed by normal thickening, lies
in this metric neighbourhood of the original zero-thickness profile. -/
def nearSet {X : Type*} [MetricSpace X] (h : ℝ) (P : Set X) : Set X :=
  {x | ∃ p ∈ P, dist x p ≤ h}

theorem nearSet_mono {X : Type*} [MetricSpace X] {P Q : Set X}
    {h k : ℝ} (hPQ : P ⊆ Q) (hhk : h ≤ k) : nearSet h P ⊆ nearSet k Q := by
  rintro x ⟨p, hp, hxp⟩
  exact ⟨p, hPQ hp, hxp.trans hhk⟩

/-- Nested guards localize every intersection after a sufficiently small
thickening. The deformed sets may be arbitrary subsets of the metric tubes. -/
theorem guarded_thickening_localization {X : Type*} [MetricSpace X]
    {P Q U V : Set X} (hP : IsCompact P) (hQ : IsCompact Q)
    (hU : IsOpen U) (hV : IsOpen V) (hUc : IsCompact (closure U))
    (hUV : closure U ⊆ V) (hcontact : P ∩ Q ⊆ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 ≤ h → h < η →
      nearSet h P ∩ nearSet h Q ⊆ V := by
  obtain ⟨δ, hδ, hpair⟩ := compact_pair_guard hP hQ hU hcontact
  obtain ⟨ε, hε, hguard⟩ := compact_guard_margin hUc hV hUV
  refine ⟨min (δ / 3) ε, lt_min (by positivity) hε, ?_⟩
  intro h hh hsmall x hx
  obtain ⟨p, hp, hxp⟩ := hx.1
  obtain ⟨q, hq, hxq⟩ := hx.2
  have hhd : h < δ / 3 := hsmall.trans_le (min_le_left _ _)
  have hpq : dist p q < δ := by
    have ht := dist_triangle p x q
    rw [dist_comm p x] at ht
    linarith
  have hpU := (hpair p hp q hq hpq).1
  exact hguard p (subset_closure hpU) x
    (hxp.trans_lt (hsmall.trans_le (min_le_right _ _)))

/-- Positive separation survives both normal thickenings, with an explicit
remaining margin. In particular this includes equal-support coplanar pairs. -/
theorem nearSet_separation {P Q : Set Point} {δ h : ℝ}
    (hgap : ∀ p ∈ P, ∀ q ∈ Q, δ ≤ dist p q) (hh : 2 * h < δ) :
    StrictlySeparated (nearSet h P) (nearSet h Q) := by
  refine ⟨δ - 2 * h, by linarith, ?_⟩
  rintro x ⟨p, hp, hxp⟩ y ⟨q, hq, hyq⟩
  have ht₁ := dist_triangle p x q
  have ht₂ := dist_triangle x y q
  have hg := hgap p hp q hq
  rw [dist_comm p x] at ht₁
  linarith

/-- Restore the normal coordinate to the prescribed supporting plane. -/
def normalFoot (a : Axis) (s : ℝ) (x : Point) : Point :=
  fun b => if b = a then s else x b

@[simp] theorem normalFoot_normal (a : Axis) (s : ℝ) (x : Point) :
    normalFoot a s x a = s := by simp [normalFoot]

@[simp] theorem normalFoot_project (a : Axis) (s : ℝ) (x : Point) :
    a.project (normalFoot a s x) = a.project x := by
  funext j
  simp [Axis.project, normalFoot, Axis.tangent_ne]

/-- Exact bridge from Model's solid to its zero-thickness midplane carrier. -/
theorem plate_subset_near_polygon (p : Plate) :
    p.solid ⊆ nearSet p.halfThickness
      (polygonSet p.normal p.support p.profile) := by
  intro x hx
  obtain ⟨hn, ht⟩ := (BlockTwoNormalCycle.solid_iff p x).mp hx
  refine ⟨normalFoot p.normal p.support x, ⟨by simp, by simpa using ht⟩, ?_⟩
  apply (dist_pi_le_iff p.thickness_pos.le).mpr
  intro a
  by_cases ha : a = p.normal
  · subst a
    simp only [normalFoot_normal, Real.dist_eq]
    exact abs_le.mpr ⟨by linarith [hn.1], by linarith [hn.2]⟩
  · simpa [normalFoot, ha] using p.thickness_pos.le

/-- Trimming may delete material but cannot invalidate the metric control. -/
theorem trimmed_plate_subset_near_polygon (p : Plate) (q : Profile)
    (htrim : p.profile.carrier ⊆ q.carrier) :
    p.solid ⊆ nearSet p.halfThickness (polygonSet p.normal p.support q) := by
  apply (plate_subset_near_polygon p).trans
  apply nearSet_mono _ le_rfl
  exact fun _ hx => ⟨hx.1, htrim hx.2⟩

/-- The inverse of projection on a fixed supporting plane. -/
def planeLift (a : Axis) (s : ℝ) (u : PlanePoint) : Point :=
  fun b => if b = a then s else if b = a.tangent 0 then u 0 else u 1

theorem continuous_planeLift (a : Axis) (s : ℝ) : Continuous (planeLift a s) := by
  apply continuous_pi
  intro b
  change Continuous (fun u : PlanePoint =>
    if b = a then s else if b = a.tangent 0 then u 0 else u 1)
  split_ifs <;> fun_prop

@[simp] theorem planeLift_normal (a : Axis) (s : ℝ) (u : PlanePoint) :
    planeLift a s u a = s := by simp [planeLift]

@[simp] theorem planeLift_project (a : Axis) (s : ℝ) (u : PlanePoint) :
    a.project (planeLift a s u) = u := by
  funext j
  cases a <;> fin_cases j <;> simp [Axis.project, Axis.tangent, planeLift]

theorem planeLift_project_eq (a : Axis) (s : ℝ) (x : Point) (hx : x a = s) :
    planeLift a s (a.project x) = x := by
  funext b
  cases a <;> cases b <;> simp_all [Axis.project, Axis.tangent, planeLift]

theorem polygonSet_eq_image (a : Axis) (s : ℝ) (q : Profile) :
    polygonSet a s q = planeLift a s '' q.carrier := by
  ext x
  constructor
  · intro hx
    exact ⟨a.project x, hx.2, planeLift_project_eq a s x hx.1⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨by simp, by simpa using hu⟩

theorem polygonSet_compact (a : Axis) (s : ℝ) (q : Profile) :
    IsCompact (polygonSet a s q) := by
  rw [polygonSet_eq_image]
  exact (BlockTwoNormalCycle.profileSet_compact q.rectangles).image
    (continuous_planeLift a s)

/-- One thickness threshold works for a finite family of compact sets and
all their assigned pair guards, including the empty family. -/
theorem finite_guarded_thickening {I : Type*} [Fintype I]
    (P U V : I → Set Point) (Q : I → Set Point)
    (hP : ∀ i, IsCompact (P i)) (hQ : ∀ i, IsCompact (Q i))
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (hUc : ∀ i, IsCompact (closure (U i)))
    (hUV : ∀ i, closure (U i) ⊆ V i)
    (hc : ∀ i, P i ∩ Q i ⊆ U i) :
    ∃ η : ℝ, 0 < η ∧ ∀ h : ℝ, 0 ≤ h → h < η → ∀ i,
      nearSet h (P i) ∩ nearSet h (Q i) ⊆ V i := by
  have hex (i : I) := guarded_thickening_localization
    (hP i) (hQ i) (hU i) (hV i) (hUc i) (hUV i) (hc i)
  choose η hη hloc using hex
  obtain ⟨ε, hε, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound η hη
  exact ⟨ε, hε, fun h hh hsmall i =>
    hloc i h hh (hsmall.trans_le (hmin i))⟩

#print axioms compact_pair_guard
#print axioms guarded_thickening_localization
#print axioms nearSet_separation
#print axioms plate_subset_near_polygon
#print axioms trimmed_plate_subset_near_polygon
#print axioms polygonSet_compact
#print axioms finite_guarded_thickening

end Conj1.LetterA
