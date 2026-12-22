import Conj1.LetterALeaf

/-! Positive homogeneous gauges for a local ambient leaf modification. -/

noncomputable section

namespace Conj1.LetterA.Forest

structure RadialGauge where
  value : PlanePoint → ℝ
  continuous : Continuous value
  zero : value 0 = 0
  homogeneous : ∀ (a : ℝ), 0 ≤ a → ∀ x, value (a • x) = a * value x
  positive : ∀ x, x ≠ 0 → 0 < value x

theorem RadialGauge.nonneg (q : RadialGauge) (x : PlanePoint) : 0 ≤ q.value x := by
  by_cases hx : x = 0
  · rw [hx, q.zero]
  · exact (q.positive x hx).le

def convexGauge (S : Set PlanePoint) (hc : Convex ℝ S) (hn : S ∈ nhds 0)
    (hb : Bornology.IsVonNBounded ℝ S) : RadialGauge where
  value := gauge S
  continuous := continuous_gauge hc hn
  zero := gauge_zero
  homogeneous := fun _ ha x => gauge_smul_of_nonneg ha x
  positive := fun x hx => (gauge_pos (absorbent_nhds_zero hn) hb).mpr hx

def rectangleGauge (r : Rect) (h0 : (0 : PlanePoint) ∈ interior r.closed) : RadialGauge :=
  convexGauge r.closed (Leaf.rect_convex r) (mem_interior_iff_mem_nhds.mp h0)
    (NormedSpace.isVonNBounded_of_isBounded ℝ (Leaf.rect_compact r).isBounded)

theorem radial_zero (h : PlanePoint ≃ₜ PlanePoint) (hr : Leaf.Radial h) : h 0 = 0 := by
  obtain ⟨a, _, he⟩ := hr.positive 0
  simpa using he

theorem radial_ne_zero (h : PlanePoint ≃ₜ PlanePoint) (hr : Leaf.Radial h)
    {x : PlanePoint} (hx : x ≠ 0) : h x ≠ 0 := by
  intro he
  exact hx (h.injective (he.trans (radial_zero h hr).symm))

def radialFactor (q : RadialGauge) (h : PlanePoint ≃ₜ PlanePoint) (x : PlanePoint) : ℝ :=
  q.value (h x) / q.value x

theorem radialFactor_pos (q : RadialGauge) (h : PlanePoint ≃ₜ PlanePoint) (hr : Leaf.Radial h)
    (x : PlanePoint) (hx : x ≠ 0) : 0 < radialFactor q h x :=
  div_pos (q.positive (h x) (radial_ne_zero h hr hx)) (q.positive x hx)

theorem radialFactor_apply (q : RadialGauge) (h : PlanePoint ≃ₜ PlanePoint) (hr : Leaf.Radial h)
    (x : PlanePoint) (hx : x ≠ 0) : h x = radialFactor q h x • x := by
  obtain ⟨a, ha, he⟩ := hr.positive x
  have hq : q.value x ≠ 0 := (q.positive x hx).ne'
  have hc : radialFactor q h x = a := by
    unfold radialFactor
    rw [he, q.homogeneous a ha.le x, mul_div_cancel_right₀ _ hq]
  rw [hc]
  exact he

theorem radialFactor_smul (q : RadialGauge) (h : PlanePoint ≃ₜ PlanePoint) (hr : Leaf.Radial h)
    (a : ℝ) (ha : 0 < a) (x : PlanePoint) :
    radialFactor q h (a • x) = radialFactor q h x := by
  unfold radialFactor
  rw [hr.homogeneous a ha.le x, q.homogeneous a ha.le, q.homogeneous a ha.le]
  exact mul_div_mul_left _ _ ha.ne'

def outerRadius (q w : RadialGauge) (x : PlanePoint) : ℝ := q.value x / w.value x

theorem outerRadius_smul (q w : RadialGauge) (a : ℝ) (ha : 0 < a) (x : PlanePoint) :
    outerRadius q w (a • x) = outerRadius q w x := by
  unfold outerRadius
  rw [q.homogeneous a ha.le, w.homogeneous a ha.le]
  exact mul_div_mul_left _ _ ha.ne'

/-- Analytic input obtained from strict containment in an outer rectangular
guard. It describes the local radial map and the two actual gauge functions. -/
structure CutoffData where
  inner : RadialGauge
  outer : RadialGauge
  radial : PlanePoint ≃ₜ PlanePoint
  radial_law : Leaf.Radial radial
  inner_guard : ∀ x, x ≠ 0 → outer.value x < inner.value x
  image_guard : ∀ x, x ≠ 0 → outer.value (radial x) < inner.value x

namespace CutoffData

def factor (D : CutoffData) : PlanePoint → ℝ := radialFactor D.inner D.radial
def radius (D : CutoffData) : PlanePoint → ℝ := outerRadius D.inner D.outer

theorem factor_pos (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) : 0 < D.factor x :=
  radialFactor_pos D.inner D.radial D.radial_law x hx

theorem one_lt_radius (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) : 1 < D.radius x := by
  apply (lt_div_iff₀ (D.outer.positive x hx)).mpr
  simpa using D.inner_guard x hx

theorem factor_lt_radius (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.factor x < D.radius x := by
  apply (lt_div_iff₀ (D.outer.positive x hx)).mpr
  have h := D.image_guard x hx
  rw [radialFactor_apply D.inner D.radial D.radial_law x hx] at h
  change D.outer.value (D.factor x • x) < D.inner.value x at h
  rw [D.outer.homogeneous _ (D.factor_pos x hx).le x] at h
  exact h

theorem factor_smul (D : CutoffData) (a : ℝ) (ha : 0 < a) (x : PlanePoint) :
    D.factor (a • x) = D.factor x :=
  radialFactor_smul D.inner D.radial D.radial_law a ha x

theorem radius_smul (D : CutoffData) (a : ℝ) (ha : 0 < a) (x : PlanePoint) :
    D.radius (a • x) = D.radius x := outerRadius_smul D.inner D.outer a ha x

theorem factor_continuousAt (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    ContinuousAt D.factor x :=
  ((D.inner.continuous.comp D.radial.continuous).continuousAt).div
    D.inner.continuous.continuousAt (D.inner.positive x hx).ne'

theorem radius_continuousAt (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    ContinuousAt D.radius x :=
  D.inner.continuous.continuousAt.div D.outer.continuous.continuousAt
    (D.outer.positive x hx).ne'

end CutoffData

#print axioms rectangleGauge
#print axioms radialFactor_apply
#print axioms CutoffData.factor_lt_radius

end Conj1.LetterA.Forest

end
