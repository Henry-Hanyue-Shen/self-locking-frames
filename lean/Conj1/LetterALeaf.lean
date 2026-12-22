import Conj1.LetterATopology
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Letter A: radial expansion for a single leaf collar

For two overlapping convex rectangles, translate an interior overlap point
to zero. A positive homogeneous radial homeomorphism sends the first rectangle
to the second. Taking the farther point on each ray maps the first rectangle
onto their union. The coordinate lattice formula below makes continuity at zero
explicit and does not assume that an entire multi-tooth comb is star-convex.

To attach leaves repeatedly one must additionally prove that the local collar
map fixes the collar's other three sides, then paste it with the identity on
the remainder of the existing polygon. Those are separate geometric obligations.
-/

noncomputable section

namespace Conj1.LetterA.Leaf

def far (x y : ℝ) : ℝ := max 0 (max x y) + min 0 (min x y)

def near (x y : ℝ) : ℝ :=
  min (max 0 x) (max 0 y) + max (min 0 x) (min 0 y)

theorem far_comm (x y : ℝ) : far x y = far y x := by simp [far, max_comm, min_comm]
theorem near_comm (x y : ℝ) : near x y = near y x := by simp [near, max_comm, min_comm]

theorem far_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : far x y = y := by
  simp [far, max_eq_right hxy, min_eq_left hxy,
    max_eq_right (hx.trans hxy), min_eq_left hx]

theorem far_nonpos {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) : far x y = x := by
  simp [far, max_eq_right hxy, min_eq_left hxy,
    max_eq_left hy, min_eq_right (hxy.trans hy)]

theorem near_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : near x y = x := by
  simp [near, max_eq_right hx, max_eq_right (hx.trans hxy),
    min_eq_left hx, min_eq_left (hx.trans hxy), min_eq_left hxy]

theorem near_nonpos {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 0) : near x y = y := by
  simp [near, max_eq_left (hxy.trans hy), max_eq_left hy,
    min_eq_right (hxy.trans hy), min_eq_right hy, max_eq_right hxy]

theorem far_mul_large (x c : ℝ) (hc : 1 ≤ c) : far x (c * x) = c * x := by
  by_cases hx : 0 ≤ x
  · exact far_nonneg hx (by nlinarith [mul_nonneg (sub_nonneg.mpr hc) hx])
  · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
    rw [far_comm]
    exact far_nonpos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) hx']) hx'

theorem near_mul_large (x c : ℝ) (hc : 1 ≤ c) : near x (c * x) = x := by
  by_cases hx : 0 ≤ x
  · exact near_nonneg hx (by nlinarith [mul_nonneg (sub_nonneg.mpr hc) hx])
  · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
    rw [near_comm]
    exact near_nonpos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) hx']) hx'

theorem far_mul_small (x c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    far x (c * x) = x := by
  by_cases hx : 0 ≤ x
  · rw [far_comm]
    exact far_nonneg (mul_nonneg hc₀ hx)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) hx])
  · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
    exact far_nonpos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc₁) hx'])
      (mul_nonpos_of_nonneg_of_nonpos hc₀ hx')

theorem near_mul_small (x c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    near x (c * x) = c * x := by
  by_cases hx : 0 ≤ x
  · rw [near_comm]
    exact near_nonneg (mul_nonneg hc₀ hx)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hc₁) hx])
  · have hx' : x ≤ 0 := (lt_of_not_ge hx).le
    exact near_nonpos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc₁) hx'])
      (mul_nonpos_of_nonneg_of_nonpos hc₀ hx')

def farther (p q : PlanePoint) : PlanePoint := fun j => far (p j) (q j)
def nearer (p q : PlanePoint) : PlanePoint := fun j => near (p j) (q j)

theorem farther_comm (p q : PlanePoint) : farther p q = farther q p := by
  funext j
  exact far_comm _ _

theorem nearer_comm (p q : PlanePoint) : nearer p q = nearer q p := by
  funext j
  exact near_comm _ _

theorem farther_large (p : PlanePoint) (c : ℝ) (hc : 1 ≤ c) :
    farther p (c • p) = c • p := by
  funext j
  exact far_mul_large (p j) c hc

theorem nearer_large (p : PlanePoint) (c : ℝ) (hc : 1 ≤ c) :
    nearer p (c • p) = p := by
  funext j
  exact near_mul_large (p j) c hc

theorem farther_small (p : PlanePoint) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    farther p (c • p) = p := by
  funext j
  exact far_mul_small (p j) c hc₀ hc₁

theorem nearer_small (p : PlanePoint) (c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    nearer p (c • p) = c • p := by
  funext j
  exact near_mul_small (p j) c hc₀ hc₁

/- -/
structure Radial (h : PlanePoint ≃ₜ PlanePoint) : Prop where
  homogeneous : ∀ c : ℝ, 0 ≤ c → ∀ x, h (c • x) = c • h x
  positive : ∀ x, ∃ c : ℝ, 0 < c ∧ h x = c • x

theorem inverse_factor (h : PlanePoint ≃ₜ PlanePoint) (hr : Radial h)
    (x : PlanePoint) (c : ℝ) (hc : 0 < c) (he : h x = c • x) :
    h.symm x = c⁻¹ • x := by
  apply h.injective
  rw [h.apply_symm_apply, hr.homogeneous c⁻¹ (inv_pos.mpr hc).le x,
    he, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem Radial.symm {h : PlanePoint ≃ₜ PlanePoint} (hr : Radial h) : Radial h.symm := by
  constructor
  · intro c hc x
    apply h.injective
    rw [h.apply_symm_apply, hr.homogeneous c hc, h.apply_symm_apply]
  · intro x
    obtain ⟨c, hc, he⟩ := hr.positive x
    exact ⟨c⁻¹, inv_pos.mpr hc, inverse_factor h hr x c hc he⟩

theorem contract_expand (h : PlanePoint ≃ₜ PlanePoint) (hr : Radial h) (x : PlanePoint) :
    nearer (farther x (h x)) (h.symm (farther x (h x))) = x := by
  obtain ⟨c, hc, he⟩ := hr.positive x
  by_cases hc₁ : 1 ≤ c
  · have hf : farther x (h x) = h x := by rw [he, farther_large x c hc₁]
    rw [hf, h.symm_apply_apply, nearer_comm, he, nearer_large x c hc₁]
  · have hc' : c ≤ 1 := (lt_of_not_ge hc₁).le
    have hi : 1 ≤ c⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hc).mpr
      linarith
    rw [he, farther_small x c hc.le hc', inverse_factor h hr x c hc he,
      nearer_large x c⁻¹ hi]

theorem expand_contract (h : PlanePoint ≃ₜ PlanePoint) (hr : Radial h) (x : PlanePoint) :
    farther (nearer x (h.symm x)) (h (nearer x (h.symm x))) = x := by
  obtain ⟨c, hc, he⟩ := hr.symm.positive x
  by_cases hc₁ : 1 ≤ c
  · have hn : nearer x (h.symm x) = x := by rw [he, nearer_large x c hc₁]
    have hi : c⁻¹ ≤ 1 := by
      rw [inv_eq_one_div]
      apply (div_le_iff₀ hc).mpr
      linarith
    have hi' : h x = c⁻¹ • x := inverse_factor h.symm hr.symm x c hc he
    rw [hn, hi', farther_small x c⁻¹ (inv_pos.mpr hc).le hi]
  · have hc' : c ≤ 1 := (lt_of_not_ge hc₁).le
    have hn : nearer x (h.symm x) = h.symm x := by
      rw [he, nearer_small x c hc.le hc']
    rw [hn, h.apply_symm_apply, farther_comm, he, farther_small x c hc.le hc']

def radialExpansion (h : PlanePoint ≃ₜ PlanePoint) (hr : Radial h) :
    PlanePoint ≃ₜ PlanePoint where
  toFun x := farther x (h x)
  invFun x := nearer x (h.symm x)
  left_inv := contract_expand h hr
  right_inv := expand_contract h hr
  continuous_toFun := by
    unfold farther far
    fun_prop
  continuous_invFun := by
    unfold nearer near
    fun_prop

/-- A supporting upper side is fixed whenever the second body does not
extend beyond it. This is the condition needed on three collar sides. -/
theorem expansion_fixed_upper (h : PlanePoint ≃ₜ PlanePoint) (hr : Radial h)
    (x : PlanePoint) (j : Fin 2) (hx : 0 < x j) (hb : h x j ≤ x j) :
    radialExpansion h hr x = x := by
  obtain ⟨c, hc, he⟩ := hr.positive x
  have hc₁ : c ≤ 1 := by
    rw [he] at hb
    change c * x j ≤ x j at hb
    nlinarith
  change farther x (h x) = x
  rw [he, farther_small x c hc.le hc₁]

/-- The analogous fixed-side fact for a negative lower supporting side. -/
theorem expansion_fixed_lower (h : PlanePoint ≃ₜ PlanePoint) (hr : Radial h)
    (x : PlanePoint) (j : Fin 2) (hx : x j < 0) (hb : x j ≤ h x j) :
    radialExpansion h hr x = x := by
  obtain ⟨c, hc, he⟩ := hr.positive x
  have hc₁ : c ≤ 1 := by
    rw [he] at hb
    change x j ≤ c * x j at hb
    nlinarith
  change farther x (h x) = x
  rw [he, farther_small x c hc.le hc₁]

theorem nearer_mem_left {S : Set PlanePoint} (hS : StarConvex ℝ 0 S)
    (x : PlanePoint) (hx : x ∈ S) (c : ℝ) (hc : 0 < c) :
    nearer x (c • x) ∈ S := by
  by_cases hc₁ : 1 ≤ c
  · rw [nearer_large x c hc₁]
    exact hx
  · rw [nearer_small x c hc.le (lt_of_not_ge hc₁).le]
    exact hS.smul_mem hx hc.le (lt_of_not_ge hc₁).le

theorem expansion_image (h : PlanePoint ≃ₜ PlanePoint) (hr : Radial h)
    (S : Set PlanePoint) (hS : StarConvex ℝ 0 S) :
    radialExpansion h hr '' S = S ∪ h '' S := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    change farther x (h x) ∈ S ∪ h '' S
    obtain ⟨c, hc, he⟩ := hr.positive x
    by_cases hc₁ : 1 ≤ c
    · have hf : farther x (h x) = h x := by rw [he, farther_large x c hc₁]
      rw [hf]
      exact Or.inr ⟨x, hx, rfl⟩
    · rw [he, farther_small x c hc.le (lt_of_not_ge hc₁).le]
      exact Or.inl hx
  · intro y hy
    refine ⟨(radialExpansion h hr).symm y, ?_, (radialExpansion h hr).apply_symm_apply y⟩
    change nearer y (h.symm y) ∈ S
    rcases hy with hy | ⟨x, hx, rfl⟩
    · obtain ⟨c, hc, he⟩ := hr.symm.positive y
      rw [he]
      exact nearer_mem_left hS y hy c hc
    · rw [h.symm_apply_apply, nearer_comm]
      obtain ⟨c, hc, he⟩ := hr.positive x
      rw [he]
      exact nearer_mem_left hS x hx c hc

/-- The expansion restricts to an actual homeomorphism onto the union. -/
def unionHomeomorph (h : PlanePoint ≃ₜ PlanePoint) (hr : Radial h)
    (S : Set PlanePoint) (hS : StarConvex ℝ 0 S) : S ≃ₜ ↥(S ∪ h '' S) :=
  ((radialExpansion h hr).image S).trans (Homeomorph.setCongr (expansion_image h hr S hS))

theorem gaugeRadial (S T : Set PlanePoint) (hSc : Convex ℝ S) (hS₀ : S ∈ nhds 0)
    (hSb : Bornology.IsVonNBounded ℝ S) (hTc : Convex ℝ T) (hT₀ : T ∈ nhds 0)
    (hTb : Bornology.IsVonNBounded ℝ T) :
    Radial (gaugeRescaleHomeomorph S T hSc hS₀ hSb hTc hT₀ hTb) := by
  constructor
  · intro c hc x
    exact gaugeRescale_smul S T hc x
  · intro x
    by_cases hx : x = 0
    · subst x
      refine ⟨1, by norm_num, ?_⟩
      change gaugeRescale S T 0 = (1 : ℝ) • (0 : PlanePoint)
      simp
    · have hs : 0 < gauge S x := (gauge_pos (absorbent_nhds_zero hS₀) hSb).mpr hx
      have ht : 0 < gauge T x := (gauge_pos (absorbent_nhds_zero hT₀) hTb).mpr hx
      exact ⟨gauge S x / gauge T x, div_pos hs ht, rfl⟩

/-- Union of two closed bounded convex neighbourhoods of the origin is
homeomorphic to the first set. Convexity is required separately for each
input, not incorrectly assumed for their union. -/
def convexUnionHomeomorph (S T : Set PlanePoint) (hSc : Convex ℝ S) (hS₀ : S ∈ nhds 0)
    (hSb : Bornology.IsVonNBounded ℝ S) (hSs : IsClosed S)
    (hTc : Convex ℝ T) (hT₀ : T ∈ nhds 0)
    (hTb : Bornology.IsVonNBounded ℝ T) (hTs : IsClosed T) : S ≃ₜ ↥(S ∪ T) := by
  let h := gaugeRescaleHomeomorph S T hSc hS₀ hSb hTc hT₀ hTb
  have hr : Radial h := gaugeRadial S T hSc hS₀ hSb hTc hT₀ hTb
  have hstar : StarConvex ℝ 0 S := hSc.starConvex (mem_of_mem_nhds hS₀)
  have himage : h '' S = T := by
    simpa only [hSs.closure_eq, hTs.closure_eq] using
      (image_gaugeRescaleHomeomorph_closure hSc hS₀ hSb hTc hT₀ hTb)
  exact (unionHomeomorph h hr S hstar).trans (Homeomorph.setCongr (by rw [himage]))

theorem convexUnionHomeomorph_apply (S T : Set PlanePoint) (hSc : Convex ℝ S)
    (hS₀ : S ∈ nhds 0) (hSb : Bornology.IsVonNBounded ℝ S) (hSs : IsClosed S)
    (hTc : Convex ℝ T) (hT₀ : T ∈ nhds 0)
    (hTb : Bornology.IsVonNBounded ℝ T) (hTs : IsClosed T) (x : S) :
    ((convexUnionHomeomorph S T hSc hS₀ hSb hSs hTc hT₀ hTb hTs x) : PlanePoint) =
      farther x (gaugeRescale S T x) := rfl

theorem rect_convex (r : Rect) : Convex ℝ r.closed := by
  rw [GlueGeom.rect_closed_eq_pi]
  exact convex_pi (fun _ _ => convex_Icc _ _)

theorem rect_compact (r : Rect) : IsCompact r.closed := by
  rw [GlueGeom.rect_closed_eq_pi]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

/-- Actual one-leaf disk building block when the shared interior point is
the origin. Translation to a general overlap point is a separate transport. -/
def rectangleUnionHomeomorphZero (r s : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) : r.closed ≃ₜ ↥(r.closed ∪ s.closed) :=
  convexUnionHomeomorph r.closed s.closed (rect_convex r) (mem_interior_iff_mem_nhds.mp hr)
    (NormedSpace.isVonNBounded_of_isBounded ℝ (rect_compact r).isBounded)
    (rect_compact r).isClosed (rect_convex s) (mem_interior_iff_mem_nhds.mp hs)
    (NormedSpace.isVonNBounded_of_isBounded ℝ (rect_compact s).isBounded)
    (rect_compact s).isClosed

theorem rectangleUnionHomeomorphZero_fixed_side (r s : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) (x : r.closed) (j : Fin 2)
    (hside : ((x : PlanePoint) j = r.hi j ∧ s.hi j ≤ r.hi j) ∨
      ((x : PlanePoint) j = r.lo j ∧ r.lo j ≤ s.lo j)) :
    ((rectangleUnionHomeomorphZero r s hr hs x) : PlanePoint) = x := by
  let hr₀ := mem_interior_iff_mem_nhds.mp hr
  let hs₀ := mem_interior_iff_mem_nhds.mp hs
  let hrb := NormedSpace.isVonNBounded_of_isBounded ℝ (rect_compact r).isBounded
  let hsb := NormedSpace.isVonNBounded_of_isBounded ℝ (rect_compact s).isBounded
  let H := gaugeRescaleHomeomorph r.closed s.closed (rect_convex r) hr₀ hrb
    (rect_convex s) hs₀ hsb
  have hH : Radial H := gaugeRadial r.closed s.closed (rect_convex r) hr₀ hrb
    (rect_convex s) hs₀ hsb
  have himage : H '' r.closed = s.closed := by
    simpa only [(rect_compact r).isClosed.closure_eq, (rect_compact s).isClosed.closure_eq] using
      (image_gaugeRescaleHomeomorph_closure (rect_convex r) hr₀ hrb (rect_convex s) hs₀ hsb)
  have hm : H x ∈ s.closed := by
    rw [← himage]
    exact ⟨x, x.property, rfl⟩
  have hstrict := hr
  rw [GlueGeom.rect_interior_eq_pi] at hstrict
  have hj := hstrict j (Set.mem_univ j)
  change r.lo j < 0 ∧ 0 < r.hi j at hj
  change radialExpansion H hH x = x
  rcases hside with ⟨hx, hb⟩ | ⟨hx, hb⟩
  · apply expansion_fixed_upper H hH x j (by rw [hx]; exact hj.2)
    exact ((hm j).2.trans hb).trans hx.symm.le
  · apply expansion_fixed_lower H hH x j (by rw [hx]; exact hj.1)
    exact hx.le.trans (hb.trans (hm j).1)

theorem rectangleUnion_simple_zero (r s : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) :
    Nonempty (↥(r.closed ∪ s.closed) ≃ₜ unitSquare) :=
  ⟨(rectangleUnionHomeomorphZero r s hr hs).symm.trans (rectangleHomeomorphUnitSquare r)⟩

def recenter (o : PlanePoint) : PlanePoint ≃ₜ PlanePoint where
  toFun p := p - o
  invFun p := p + o
  left_inv p := sub_add_cancel p o
  right_inv p := add_sub_cancel_right p o
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def recenteredRect (o : PlanePoint) (r : Rect) : Rect where
  lo j := r.lo j - o j
  hi j := r.hi j - o j
  positive j := sub_lt_sub_right (r.positive j) (o j)

theorem recenter_image_rect (o : PlanePoint) (r : Rect) :
    recenter o '' r.closed = (recenteredRect o r).closed := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩ j
    change r.lo j - o j ≤ q j - o j ∧ q j - o j ≤ r.hi j - o j
    exact ⟨sub_le_sub_right (hq j).1 _, sub_le_sub_right (hq j).2 _⟩
  · intro hp
    refine ⟨p + o, ?_, ?_⟩
    · intro j
      have hj := hp j
      change r.lo j - o j ≤ p j ∧ p j ≤ r.hi j - o j at hj
      change r.lo j ≤ p j + o j ∧ p j + o j ≤ r.hi j
      constructor <;> linarith [hj.1, hj.2]
    · exact add_sub_cancel_right p o

theorem recentered_zero_interior (o : PlanePoint) (r : Rect) (ho : o ∈ interior r.closed) :
    (0 : PlanePoint) ∈ interior (recenteredRect o r).closed := by
  rw [GlueGeom.rect_interior_eq_pi] at ho ⊢
  intro j hj
  have h := ho j hj
  change r.lo j - o j < 0 ∧ 0 < r.hi j - o j
  constructor <;> linarith [h.1, h.2]

/- -/
def rectangleUnionHomeomorph (r s : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed) :
    r.closed ≃ₜ ↥(r.closed ∪ s.closed) := by
  let r' := recenteredRect o r
  let s' := recenteredRect o s
  let hr' : r.closed ≃ₜ r'.closed :=
    ((recenter o).image r.closed).trans (Homeomorph.setCongr (recenter_image_rect o r))
  have hu : recenter o '' (r.closed ∪ s.closed) = r'.closed ∪ s'.closed := by
    rw [Set.image_union, recenter_image_rect, recenter_image_rect]
  let hu' : ↥(r.closed ∪ s.closed) ≃ₜ ↥(r'.closed ∪ s'.closed) :=
    ((recenter o).image (r.closed ∪ s.closed)).trans (Homeomorph.setCongr hu)
  exact hr'.trans ((rectangleUnionHomeomorphZero r' s'
    (recentered_zero_interior o r hr) (recentered_zero_interior o s hs)).trans hu'.symm)

/-- Fixed-side guarantee in the original coordinates. At a core side past
which the new rectangle does not extend, the local union map is the identity. -/
theorem rectangleUnionHomeomorph_fixed_side (r s : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (x : r.closed) (j : Fin 2)
    (hside : ((x : PlanePoint) j = r.hi j ∧ s.hi j ≤ r.hi j) ∨
      ((x : PlanePoint) j = r.lo j ∧ r.lo j ≤ s.lo j)) :
    ((rectangleUnionHomeomorph r s o hr hs x) : PlanePoint) = x := by
  let r' := recenteredRect o r
  let s' := recenteredRect o s
  let x' : r'.closed := ⟨(x : PlanePoint) - o, by
    rw [← recenter_image_rect o r]
    exact ⟨x, x.property, rfl⟩⟩
  have hside' : ((x' : PlanePoint) j = r'.hi j ∧ s'.hi j ≤ r'.hi j) ∨
      ((x' : PlanePoint) j = r'.lo j ∧ r'.lo j ≤ s'.lo j) := by
    rcases hside with ⟨hx, hb⟩ | ⟨hx, hb⟩
    · left
      constructor
      · change (x : PlanePoint) j - o j = r.hi j - o j
        rw [hx]
      · exact sub_le_sub_right hb (o j)
    · right
      constructor
      · change (x : PlanePoint) j - o j = r.lo j - o j
        rw [hx]
      · exact sub_le_sub_right hb (o j)
  have hfix := rectangleUnionHomeomorphZero_fixed_side r' s'
    (recentered_zero_interior o r hr) (recentered_zero_interior o s hs) x' j hside'
  change ((rectangleUnionHomeomorphZero r' s'
    (recentered_zero_interior o r hr) (recentered_zero_interior o s hs) x') : PlanePoint) + o = x
  rw [hfix]
  exact sub_add_cancel (x : PlanePoint) o

theorem rectangleUnion_simple (r s : Rect)
    (hov : (interior r.closed ∩ interior s.closed).Nonempty) :
    Nonempty (↥(r.closed ∪ s.closed) ≃ₜ unitSquare) := by
  obtain ⟨o, hr, hs⟩ := hov
  exact ⟨(rectangleUnionHomeomorph r s o hr hs).symm.trans (rectangleHomeomorphUnitSquare r)⟩

theorem profile_of_two_rectangles_simple (q : Profile) (r s : Rect)
    (he : q.carrier = r.closed ∪ s.closed)
    (hov : (interior r.closed ∩ interior s.closed).Nonempty) : IsSimpleProfile q := by
  unfold IsSimpleProfile
  rw [he]
  exact rectangleUnion_simple r s hov

def patchFunction (A B : Set PlanePoint) (h : A ≃ₜ B) (x : PlanePoint) : PlanePoint := by
  classical
  exact if hx : x ∈ A then h ⟨x, hx⟩ else x

theorem patch_mem (A B : Set PlanePoint) (h : A ≃ₜ B) (x : PlanePoint) (hx : x ∈ A) :
    patchFunction A B h x = h ⟨x, hx⟩ := by simp [patchFunction, hx]

theorem patch_mapsTo (A B E : Set PlanePoint) (h : A ≃ₜ B) :
    Set.MapsTo (patchFunction A B h) (A ∪ E) (B ∪ E) := by
  intro x hx
  by_cases ha : x ∈ A
  · rw [patch_mem A B h x ha]
    exact Or.inl (h ⟨x, ha⟩).property
  · simpa [patchFunction, ha] using (Or.inr (hx.resolve_left ha) : x ∈ B ∪ E)

theorem patch_continuous_source (A B : Set PlanePoint) (h : A ≃ₜ B) :
    ContinuousOn (patchFunction A B h) A := by
  rw [continuousOn_iff_continuous_restrict]
  change Continuous (fun x : A => patchFunction A B h x)
  have he : (fun x : A => patchFunction A B h x) = fun x : A => (h x : PlanePoint) := by
    funext x
    exact patch_mem A B h x x.property
  rw [he]
  exact continuous_subtype_val.comp h.continuous

theorem patch_continuous_union (A B E : Set PlanePoint) (h : A ≃ₜ B)
    (hA : IsClosed A) (hE : IsClosed E)
    (hfix : ∀ x (hx : x ∈ A), x ∈ E → (h ⟨x, hx⟩ : PlanePoint) = x) :
    ContinuousOn (patchFunction A B h) (A ∪ E) := by
  apply (patch_continuous_source A B h).union_of_isClosed _ hA hE
  apply continuous_id.continuousOn.congr
  intro x hx
  change patchFunction A B h x = x
  by_cases ha : x ∈ A
  · rw [patch_mem A B h x ha]
    exact hfix x ha hx
  · simp [patchFunction, ha]

theorem inverse_fixes_overlap (A B E : Set PlanePoint) (h : A ≃ₜ B)
    (hi : A ∩ E = B ∩ E)
    (hfix : ∀ x (hx : x ∈ A), x ∈ E → (h ⟨x, hx⟩ : PlanePoint) = x) :
    ∀ x (hx : x ∈ B), x ∈ E → (h.symm ⟨x, hx⟩ : PlanePoint) = x := by
  intro x hx hxe
  have hxae : x ∈ A ∩ E := by
    rw [hi]
    exact ⟨hx, hxe⟩
  have hxa : x ∈ A := hxae.1
  have he : h ⟨x, hxa⟩ = ⟨x, hx⟩ := Subtype.ext (hfix x hxa hxe)
  rw [← he, h.symm_apply_apply]

theorem patch_left_inverse (A B E : Set PlanePoint) (h : A ≃ₜ B)
    (hi : A ∩ E = B ∩ E) (x : PlanePoint) (hx : x ∈ A ∪ E) :
    patchFunction B A h.symm (patchFunction A B h x) = x := by
  by_cases ha : x ∈ A
  · rw [patch_mem A B h x ha, patch_mem B A h.symm _ (h ⟨x, ha⟩).property]
    exact congrArg Subtype.val (h.symm_apply_apply ⟨x, ha⟩)
  · have hb : x ∉ B := by
      intro hxb
      have hxe := hx.resolve_left ha
      have hxae : x ∈ A ∩ E := by
        rw [hi]
        exact ⟨hxb, hxe⟩
      exact ha hxae.1
    simp [patchFunction, ha, hb]

/-- Closed-cover pasting of a local homeomorphism with the identity.
`E` is the unchanged remainder. Its overlap with the old and new collar
must be exactly the same fixed set; this prevents collisions and gaps. -/
def pasteHomeomorph (A B E : Set PlanePoint) (h : A ≃ₜ B)
    (hA : IsClosed A) (hB : IsClosed B) (hE : IsClosed E)
    (hi : A ∩ E = B ∩ E)
    (hfix : ∀ x (hx : x ∈ A), x ∈ E → (h ⟨x, hx⟩ : PlanePoint) = x) :
    ↥(A ∪ E) ≃ₜ ↥(B ∪ E) where
  toFun x := ⟨patchFunction A B h x, patch_mapsTo A B E h x.property⟩
  invFun x := ⟨patchFunction B A h.symm x, patch_mapsTo B A E h.symm x.property⟩
  left_inv x := Subtype.ext (patch_left_inverse A B E h hi x x.property)
  right_inv x := Subtype.ext (patch_left_inverse B A E h.symm hi.symm x x.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_restrict.mp (patch_continuous_union A B E h hA hE hfix)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_restrict.mp (patch_continuous_union B A E h.symm hB hE
      (inverse_fixes_overlap A B E h hi hfix))

theorem disk_preserved_by_paste (A B E : Set PlanePoint) (h : A ≃ₜ B)
    (hA : IsClosed A) (hB : IsClosed B) (hE : IsClosed E)
    (hi : A ∩ E = B ∩ E)
    (hfix : ∀ x (hx : x ∈ A), x ∈ E → (h ⟨x, hx⟩ : PlanePoint) = x)
    (hsimple : Nonempty (↥(A ∪ E) ≃ₜ unitSquare)) :
    Nonempty (↥(B ∪ E) ≃ₜ unitSquare) := by
  obtain ⟨e⟩ := hsimple
  exact ⟨(pasteHomeomorph A B E h hA hB hE hi hfix).symm.trans e⟩

#print axioms radialExpansion
#print axioms expansion_image
#print axioms unionHomeomorph
#print axioms convexUnionHomeomorph
#print axioms rectangleUnion_simple_zero
#print axioms rectangleUnion_simple
#print axioms rectangleUnionHomeomorph_fixed_side
#print axioms profile_of_two_rectangles_simple
#print axioms pasteHomeomorph
#print axioms disk_preserved_by_paste

end Conj1.LetterA.Leaf

end
