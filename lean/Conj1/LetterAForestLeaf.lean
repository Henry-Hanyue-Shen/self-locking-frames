import Conj1.LetterAForestCutoff

/-! An actual ambient, supported rectangle-leaf attachment. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem expansion_radial (h : PlanePoint ≃ₜ PlanePoint) (hr : Leaf.Radial h) :
    Leaf.Radial (Leaf.radialExpansion h hr) := by
  constructor
  · intro a ha x
    obtain ⟨c, hc, he⟩ := hr.positive x
    have hae : h (a • x) = c • (a • x) := by
      rw [hr.homogeneous a ha x, he, smul_comm]
    change Leaf.farther (a • x) (h (a • x)) = a • Leaf.farther x (h x)
    rw [hae, he]
    by_cases hcl : 1 ≤ c
    · rw [Leaf.farther_large _ c hcl, Leaf.farther_large _ c hcl, smul_comm]
    · rw [Leaf.farther_small _ c hc.le (lt_of_not_ge hcl).le,
        Leaf.farther_small _ c hc.le (lt_of_not_ge hcl).le]
  · intro x
    obtain ⟨c, hc, he⟩ := hr.positive x
    change ∃ a : ℝ, 0 < a ∧ Leaf.farther x (h x) = a • x
    rw [he]
    by_cases hcl : 1 ≤ c
    · exact ⟨c, hc, Leaf.farther_large x c hcl⟩
    · refine ⟨1, by norm_num, ?_⟩
      rw [Leaf.farther_small x c hc.le (lt_of_not_ge hcl).le, one_smul]

def rectangleRadial (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) : PlanePoint ≃ₜ PlanePoint :=
  gaugeRescaleHomeomorph r.closed s.closed (Leaf.rect_convex r) (mem_interior_iff_mem_nhds.mp hr)
    (NormedSpace.isVonNBounded_of_isBounded ℝ (Leaf.rect_compact r).isBounded)
    (Leaf.rect_convex s) (mem_interior_iff_mem_nhds.mp hs)
    (NormedSpace.isVonNBounded_of_isBounded ℝ (Leaf.rect_compact s).isBounded)

theorem rectangleRadial_law (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) : Leaf.Radial (rectangleRadial r s hr hs) :=
  Leaf.gaugeRadial _ _ _ _ _ _ _ _

def rectangleExpansion (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) : PlanePoint ≃ₜ PlanePoint :=
  Leaf.radialExpansion (rectangleRadial r s hr hs) (rectangleRadial_law r s hr hs)

theorem rectangleExpansion_law (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) : Leaf.Radial (rectangleExpansion r s hr hs) :=
  expansion_radial _ _

theorem rectangleRadial_image (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) :
    rectangleRadial r s hr hs '' r.closed = s.closed := by
  simpa only [(Leaf.rect_compact r).isClosed.closure_eq, (Leaf.rect_compact s).isClosed.closure_eq]
    using (image_gaugeRescaleHomeomorph_closure (Leaf.rect_convex r)
      (mem_interior_iff_mem_nhds.mp hr)
      (NormedSpace.isVonNBounded_of_isBounded ℝ (Leaf.rect_compact r).isBounded)
      (Leaf.rect_convex s) (mem_interior_iff_mem_nhds.mp hs)
      (NormedSpace.isVonNBounded_of_isBounded ℝ (Leaf.rect_compact s).isBounded))

theorem rectangleExpansion_image (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) :
    rectangleExpansion r s hr hs '' r.closed = r.closed ∪ s.closed := by
  change Leaf.radialExpansion _ _ '' _ = _
  rw [Leaf.expansion_image _ _ r.closed
    ((Leaf.rect_convex r).starConvex (interior_subset hr)), rectangleRadial_image r s hr hs]

theorem rectangleGauge_le_iff (r : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (x : PlanePoint) : (rectangleGauge r hr).value x ≤ 1 ↔ x ∈ r.closed := by
  change gauge r.closed x ≤ 1 ↔ x ∈ r.closed
  simpa only [(Leaf.rect_compact r).isClosed.closure_eq] using
    (gauge_le_one_iff_mem_closure (Leaf.rect_convex r) (mem_interior_iff_mem_nhds.mp hr))

theorem gauge_guard_bound (r w : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hw : (0 : PlanePoint) ∈ interior w.closed) (h : PlanePoint ≃ₜ PlanePoint)
    (hhom : Leaf.Radial h) (hsub : Set.MapsTo h r.closed (interior w.closed))
    (x : PlanePoint) (hx : x ≠ 0) :
    (rectangleGauge w hw).value (h x) < (rectangleGauge r hr).value x := by
  let q := rectangleGauge r hr
  have hq : 0 < q.value x := q.positive x hx
  have hnorm : q.value ((q.value x)⁻¹ • x) = 1 := by
    rw [q.homogeneous _ (inv_pos.mpr hq).le, inv_mul_cancel₀ hq.ne']
  have hm : (q.value x)⁻¹ • x ∈ r.closed :=
    (rectangleGauge_le_iff r hr _).mp hnorm.le
  have hw' : gauge w.closed (h ((q.value x)⁻¹ • x)) < 1 :=
    (gauge_lt_one_iff_mem_interior (Leaf.rect_convex w)
      (mem_interior_iff_mem_nhds.mp hw)).mpr (hsub hm)
  rw [hhom.homogeneous _ (inv_pos.mpr hq).le,
    gauge_smul_of_nonneg (inv_pos.mpr hq).le] at hw'
  change (q.value x)⁻¹ * gauge w.closed (h x) < 1 at hw'
  rw [← div_eq_inv_mul] at hw'
  have hh := (div_lt_iff₀ hq).mp hw'
  simpa only [one_mul] using hh

/- -/
def rectangleCutoffData (r s w : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed)
    (hw : (0 : PlanePoint) ∈ interior w.closed)
    (hsub : r.closed ∪ s.closed ⊆ interior w.closed) : CutoffData where
  inner := rectangleGauge r hr
  outer := rectangleGauge w hw
  radial := rectangleExpansion r s hr hs
  radial_law := rectangleExpansion_law r s hr hs
  inner_guard := by
    intro x hx
    exact gauge_guard_bound r w hr hw (Homeomorph.refl _) (by
      constructor
      · intro a ha z; rfl
      · intro z; exact ⟨1, by norm_num, (one_smul ℝ z).symm⟩)
      (fun z hz => hsub (Or.inl hz)) x hx
  image_guard := by
    intro x hx
    apply gauge_guard_bound r w hr hw (rectangleExpansion r s hr hs)
      (rectangleExpansion_law r s hr hs) _ x hx
    intro z hz
    apply hsub
    rw [← rectangleExpansion_image r s hr hs]
    exact ⟨z, hz, rfl⟩

def supportedRectangleExpansion (r s w : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed)
    (hw : (0 : PlanePoint) ∈ interior w.closed)
    (hsub : r.closed ∪ s.closed ⊆ interior w.closed) : PlanePoint ≃ₜ PlanePoint :=
  (rectangleCutoffData r s w hr hs hw hsub).homeomorph

theorem supportedRectangleExpansion_image (r s w : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed)
    (hw : (0 : PlanePoint) ∈ interior w.closed)
    (hsub : r.closed ∪ s.closed ⊆ interior w.closed) :
    supportedRectangleExpansion r s w hr hs hw hsub '' r.closed = r.closed ∪ s.closed := by
  rw [← rectangleExpansion_image r s hr hs]
  apply Set.image_congr
  intro x hx
  exact (rectangleCutoffData r s w hr hs hw hsub).forward_eq_radial x
    ((rectangleGauge_le_iff r hr x).mpr hx)

theorem supportedRectangleExpansion_fixed_outside (r s w : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed)
    (hw : (0 : PlanePoint) ∈ interior w.closed)
    (hsub : r.closed ∪ s.closed ⊆ interior w.closed) (x : PlanePoint)
    (hx : x ∉ interior w.closed) :
    supportedRectangleExpansion r s w hr hs hw hsub x = x := by
  apply CutoffData.homeomorph_fixed_outside
  change 1 ≤ gauge w.closed x
  exact le_of_not_gt (fun he => hx ((gauge_lt_one_iff_mem_interior (Leaf.rect_convex w)
    (mem_interior_iff_mem_nhds.mp hw)).mp he))

theorem rectangleExpansion_fixed_side (r s : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed)
    (p : PlanePoint) (hp : p ∈ r.closed) (j : Fin 2)
    (hside : (p j = r.hi j ∧ s.hi j ≤ r.hi j) ∨
      (p j = r.lo j ∧ r.lo j ≤ s.lo j)) :
    rectangleExpansion r s hr hs p = p := by
  exact Leaf.rectangleUnionHomeomorphZero_fixed_side r s hr hs ⟨p, hp⟩ j hside

/-- The whole ray through any of the unchanged collar sides is fixed, including
points beyond the collar. This is what protects the incoming tube and the rest
of the old polygon while a leaf grows through the remaining side. -/
theorem supportedRectangleExpansion_fixed_side_ray (r s w : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed)
    (hw : (0 : PlanePoint) ∈ interior w.closed)
    (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (p : PlanePoint) (hp : p ∈ r.closed) (j : Fin 2)
    (hside : (p j = r.hi j ∧ s.hi j ≤ r.hi j) ∨
      (p j = r.lo j ∧ r.lo j ≤ s.lo j)) (a : ℝ) (ha : 0 ≤ a) :
    supportedRectangleExpansion r s w hr hs hw hsub (a • p) = a • p := by
  apply CutoffData.homeomorph_fixed_ray
  change rectangleExpansion r s hr hs (a • p) = a • p
  rw [(rectangleExpansion_law r s hr hs).homogeneous a ha p,
    rectangleExpansion_fixed_side r s hr hs p hp j hside]

/-- Any remainder fixed by this explicit map is preserved as a closed set;
the complete new carrier is the exact old carrier plus the leaf rectangle. -/
theorem supportedRectangleExpansion_image_union (r s w : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed)
    (hw : (0 : PlanePoint) ∈ interior w.closed)
    (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (E : Set PlanePoint)
    (hfix : ∀ x ∈ E, supportedRectangleExpansion r s w hr hs hw hsub x = x) :
    supportedRectangleExpansion r s w hr hs hw hsub '' (r.closed ∪ E) =
      (r.closed ∪ s.closed) ∪ E := by
  rw [Set.image_union, supportedRectangleExpansion_image r s w hr hs hw hsub]
  have he : supportedRectangleExpansion r s w hr hs hw hsub '' E = E := by
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      rw [hfix z hz] at he
      exact he ▸ hz
    · intro hx
      exact ⟨x, hx, hfix x hx⟩
  rw [he]

#print axioms rectangleExpansion_image
#print axioms supportedRectangleExpansion_image
#print axioms supportedRectangleExpansion_fixed_outside
#print axioms supportedRectangleExpansion_fixed_side_ray
#print axioms supportedRectangleExpansion_image_union

end Conj1.LetterA.Forest

end
