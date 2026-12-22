import Conj1.LetterAModel

/-! A scalar radial interpolation with fixed outer boundary. The increasing
piecewise-linear map sends `a` to `b`, fixes zero, and fixes every `t ≥ R`.
Its explicit inverse swaps `a` and `b`. -/

noncomputable section

namespace Conj1.LetterA.ScalarWarp

def warp (a b R t : ℝ) : ℝ :=
  if t ≤ a then b / a * t
  else if t ≤ R then b + (R - b) / (R - a) * (t - a)
  else t

theorem warp_lower {a b R t : ℝ} (ht : t ≤ a) :
    warp a b R t = b / a * t := by simp [warp, ht]

theorem warp_middle {a b R t : ℝ} (ha : a < t) (hR : t ≤ R) :
    warp a b R t = b + (R - b) / (R - a) * (t - a) := by
  simp [warp, not_le.mpr ha, hR]

theorem warp_upper {a b R t : ℝ} (haR : a < R) (hR : R < t) :
    warp a b R t = t := by
  simp [warp, not_le.mpr (haR.trans hR), not_le.mpr hR]

theorem warp_formula {a b R : ℝ} (ha : 0 < a) (haR : a < R) (t : ℝ) :
    warp a b R t = b / a * t +
      ((R - b) / (R - a) - b / a) * max 0 (t - a) +
      (1 - (R - b) / (R - a)) * max 0 (t - R) := by
  have hRa : R - a ≠ 0 := by linarith
  by_cases hta : t ≤ a
  · rw [warp_lower hta, max_eq_left (by linarith : t - a ≤ 0),
      max_eq_left (by linarith : t - R ≤ 0)]
    ring
  · have hat : a < t := lt_of_not_ge hta
    by_cases htR : t ≤ R
    · rw [warp_middle hat htR, max_eq_right (by linarith : 0 ≤ t - a),
        max_eq_left (by linarith : t - R ≤ 0)]
      field_simp [ha.ne', hRa]
      <;> ring
    · rw [warp_upper haR (lt_of_not_ge htR),
        max_eq_right (by linarith : 0 ≤ t - a),
        max_eq_right (by linarith : 0 ≤ t - R)]
      field_simp [ha.ne', hRa]
      <;> ring

theorem continuous_warp {a b R : ℝ} (ha : 0 < a) (haR : a < R) :
    Continuous (warp a b R) := by
  have he : warp a b R = fun t => b / a * t +
      ((R - b) / (R - a) - b / a) * max 0 (t - a) +
      (1 - (R - b) / (R - a)) * max 0 (t - R) :=
    funext (warp_formula ha haR)
  rw [he]
  fun_prop

theorem middle_bounds {a b R t : ℝ} (haR : a < R) (hbR : b < R)
    (hat : a < t) (htR : t ≤ R) :
    b < b + (R - b) / (R - a) * (t - a) ∧
      b + (R - b) / (R - a) * (t - a) ≤ R := by
  have hc : 0 < (R - b) / (R - a) := div_pos (by linarith) (by linarith)
  constructor
  · have hp := mul_pos hc (sub_pos.mpr hat)
    linarith
  · have hm := mul_le_mul_of_nonneg_left
      (show t - a ≤ R - a by linarith) hc.le
    rw [div_mul_cancel₀ _ (by linarith : R - a ≠ 0)] at hm
    linarith

theorem warp_inverse {a b R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haR : a < R) (hbR : b < R) (t : ℝ) :
    warp b a R (warp a b R t) = t := by
  have hRa : R - a ≠ 0 := by linarith
  have hRb : R - b ≠ 0 := by linarith
  by_cases hta : t ≤ a
  · have htb : b / a * t ≤ b := by
      have hm := mul_le_mul_of_nonneg_left hta (div_pos hb ha).le
      rw [div_mul_cancel₀ _ ha.ne'] at hm
      exact hm
    rw [warp_lower hta, warp_lower htb]
    field_simp [ha.ne', hb.ne']
    <;> ring
  · have hat : a < t := lt_of_not_ge hta
    by_cases htR : t ≤ R
    · obtain ⟨hbm, hmR⟩ := middle_bounds haR hbR hat htR
      rw [warp_middle hat htR, warp_middle hbm hmR]
      field_simp [hRa, hRb]
      <;> ring
    · have hRt := lt_of_not_ge htR
      rw [warp_upper haR hRt, warp_upper hbR hRt]

def homeomorph (a b R : ℝ) (ha : 0 < a) (hb : 0 < b)
    (haR : a < R) (hbR : b < R) : ℝ ≃ₜ ℝ where
  toFun := warp a b R
  invFun := warp b a R
  left_inv := warp_inverse ha hb haR hbR
  right_inv := warp_inverse hb ha hbR haR
  continuous_toFun := continuous_warp ha haR
  continuous_invFun := continuous_warp hb hbR

theorem warp_zero {a b R : ℝ} (ha : 0 < a) : warp a b R 0 = 0 := by
  simp [warp, ha.le]

theorem warp_inner {a b R : ℝ} (ha : 0 < a) : warp a b R a = b := by
  rw [warp_lower le_rfl, div_mul_cancel₀ _ ha.ne']

theorem warp_outer {a b R : ℝ} (haR : a < R) : warp a b R R = R := by
  rw [warp_middle haR le_rfl, div_mul_cancel₀ _ (by linarith : R - a ≠ 0)]
  ring

theorem warp_fixed_above {a b R t : ℝ} (haR : a < R) (ht : R ≤ t) :
    warp a b R t = t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact warp_outer haR
  · exact warp_upper haR ht

theorem warp_identity {a R : ℝ} (ha : 0 < a) (haR : a < R) (t : ℝ) :
    warp a a R t = t := by
  by_cases hta : t ≤ a
  · rw [warp_lower hta, div_self ha.ne', one_mul]
  · by_cases htR : t ≤ R
    · rw [warp_middle (lt_of_not_ge hta) htR,
        div_self (by linarith : R - a ≠ 0)]
      ring
    · exact warp_upper haR (lt_of_not_ge htR)

theorem warp_pos {a b R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haR : a < R) (hbR : b < R) (ht : 0 < t) : 0 < warp a b R t := by
  by_cases hta : t ≤ a
  · rw [warp_lower hta]
    exact mul_pos (div_pos hb ha) ht
  · by_cases htR : t ≤ R
    · rw [warp_middle (lt_of_not_ge hta) htR]
      exact hb.trans (middle_bounds haR hbR (lt_of_not_ge hta) htR).1
    · rw [warp_upper haR (lt_of_not_ge htR)]
      exact ht

theorem warp_le_inner_iff {a b R t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haR : a < R) (hbR : b < R) : warp a b R t ≤ b ↔ t ≤ a := by
  by_cases hta : t ≤ a
  · rw [warp_lower hta]
    have hm := mul_le_mul_of_nonneg_left hta (div_pos hb ha).le
    rw [div_mul_cancel₀ _ ha.ne'] at hm
    exact iff_of_true hm hta
  · have hat := lt_of_not_ge hta
    have hbw : b < warp a b R t := by
      by_cases htR : t ≤ R
      · rw [warp_middle hat htR]
        exact (middle_bounds haR hbR hat htR).1
      · rw [warp_upper haR (lt_of_not_ge htR)]
        exact hbR.trans (lt_of_not_ge htR)
    exact iff_of_false (not_le.mpr hbw) hta

/-- Joint continuity, needed when the inner and outer radii vary with the ray. -/
theorem continuousOn_parameters {X : Type*} [TopologicalSpace X] {U : Set X}
    {a b R t : X → ℝ} (ha : ContinuousOn a U) (hb : ContinuousOn b U)
    (hR : ContinuousOn R U) (ht : ContinuousOn t U)
    (hapos : ∀ x ∈ U, 0 < a x) (haR : ∀ x ∈ U, a x < R x) :
    ContinuousOn (fun x => warp (a x) (b x) (R x) (t x)) U := by
  have hba : ContinuousOn (fun x => b x / a x) U :=
    hb.div ha (fun x hx => (hapos x hx).ne')
  have hs : ContinuousOn (fun x => (R x - b x) / (R x - a x)) U :=
    (hR.sub hb).div (hR.sub ha) (fun x hx => sub_ne_zero.mpr (haR x hx).ne')
  have hformula : ContinuousOn (fun x => b x / a x * t x +
      ((R x - b x) / (R x - a x) - b x / a x) * max 0 (t x - a x) +
      (1 - (R x - b x) / (R x - a x)) * max 0 (t x - R x)) U :=
    ((hba.mul ht).add ((hs.sub hba).mul (continuousOn_const.sup (ht.sub ha)))).add
      ((continuousOn_const.sub hs).mul (continuousOn_const.sup (ht.sub hR)))
  apply hformula.congr
  intro x hx
  exact warp_formula (hapos x hx) (haR x hx) (t x)

#print axioms homeomorph
#print axioms warp_fixed_above
#print axioms warp_identity
#print axioms warp_pos
#print axioms continuousOn_parameters

end Conj1.LetterA.ScalarWarp

end
