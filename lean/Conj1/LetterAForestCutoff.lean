import Conj1.LetterAForestRadialData
import Conj1.LetterAScalarWarp

/-! Compactly supported radial modification. A clear outer guard can have a
different radial shape from the source collar. The map agrees with the original
radial homeomorphism on the collar and fixes the exterior of the guard. -/

noncomputable section

namespace Conj1.LetterA.Forest.CutoffData

open ScalarWarp

def forward (D : CutoffData) (x : PlanePoint) : PlanePoint :=
  (warp 1 (D.factor x) (D.radius x) (D.inner.value x) / D.inner.value x) • x

def backward (D : CutoffData) (x : PlanePoint) : PlanePoint :=
  (warp (D.factor x) 1 (D.radius x) (D.inner.value x) / D.inner.value x) • x

theorem forward_zero (D : CutoffData) : D.forward 0 = 0 := by simp [forward]
theorem backward_zero (D : CutoffData) : D.backward 0 = 0 := by simp [backward]

theorem forward_scale_pos (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    0 < warp 1 (D.factor x) (D.radius x) (D.inner.value x) / D.inner.value x :=
  div_pos (warp_pos (by norm_num) (D.factor_pos x hx) (D.one_lt_radius x hx)
    (D.factor_lt_radius x hx) (D.inner.positive x hx)) (D.inner.positive x hx)

theorem backward_scale_pos (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    0 < warp (D.factor x) 1 (D.radius x) (D.inner.value x) / D.inner.value x :=
  div_pos (warp_pos (D.factor_pos x hx) (by norm_num) (D.factor_lt_radius x hx)
    (D.one_lt_radius x hx) (D.inner.positive x hx)) (D.inner.positive x hx)

theorem forward_ne_zero (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.forward x ≠ 0 := by
  exact smul_ne_zero (D.forward_scale_pos x hx).ne' hx

theorem backward_ne_zero (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.backward x ≠ 0 := by
  exact smul_ne_zero (D.backward_scale_pos x hx).ne' hx

theorem inner_forward (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.inner.value (D.forward x) = warp 1 (D.factor x) (D.radius x) (D.inner.value x) := by
  rw [forward, D.inner.homogeneous _ (D.forward_scale_pos x hx).le x,
    div_mul_cancel₀ _ (D.inner.positive x hx).ne']

theorem inner_backward (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.inner.value (D.backward x) = warp (D.factor x) 1 (D.radius x) (D.inner.value x) := by
  rw [backward, D.inner.homogeneous _ (D.backward_scale_pos x hx).le x,
    div_mul_cancel₀ _ (D.inner.positive x hx).ne']

theorem factor_forward (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.factor (D.forward x) = D.factor x :=
  D.factor_smul _ (D.forward_scale_pos x hx) x

theorem radius_forward (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.radius (D.forward x) = D.radius x :=
  D.radius_smul _ (D.forward_scale_pos x hx) x

theorem factor_backward (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.factor (D.backward x) = D.factor x :=
  D.factor_smul _ (D.backward_scale_pos x hx) x

theorem radius_backward (D : CutoffData) (x : PlanePoint) (hx : x ≠ 0) :
    D.radius (D.backward x) = D.radius x :=
  D.radius_smul _ (D.backward_scale_pos x hx) x

theorem backward_forward (D : CutoffData) (x : PlanePoint) : D.backward (D.forward x) = x := by
  by_cases hx : x = 0
  · simp [hx, D.forward_zero, D.backward_zero]
  · unfold backward
    rw [D.factor_forward x hx, D.radius_forward x hx, D.inner_forward x hx,
      warp_inverse (by norm_num) (D.factor_pos x hx) (D.one_lt_radius x hx)
        (D.factor_lt_radius x hx)]
    rw [forward, smul_smul]
    have hn := (D.inner.positive x hx).ne'
    have hw := (warp_pos (by norm_num) (D.factor_pos x hx) (D.one_lt_radius x hx)
      (D.factor_lt_radius x hx) (D.inner.positive x hx)).ne'
    have he : D.inner.value x / warp 1 (D.factor x) (D.radius x) (D.inner.value x) *
        (warp 1 (D.factor x) (D.radius x) (D.inner.value x) / D.inner.value x) = 1 := by
      field_simp
    rw [he, one_smul]

theorem forward_backward (D : CutoffData) (x : PlanePoint) : D.forward (D.backward x) = x := by
  by_cases hx : x = 0
  · simp [hx, D.forward_zero, D.backward_zero]
  · unfold forward
    rw [D.factor_backward x hx, D.radius_backward x hx, D.inner_backward x hx,
      warp_inverse (D.factor_pos x hx) (by norm_num) (D.factor_lt_radius x hx)
        (D.one_lt_radius x hx)]
    rw [backward, smul_smul]
    have hn := (D.inner.positive x hx).ne'
    have hw := (warp_pos (D.factor_pos x hx) (by norm_num) (D.factor_lt_radius x hx)
      (D.one_lt_radius x hx) (D.inner.positive x hx)).ne'
    have he : D.inner.value x / warp (D.factor x) 1 (D.radius x) (D.inner.value x) *
        (warp (D.factor x) 1 (D.radius x) (D.inner.value x) / D.inner.value x) = 1 := by
      field_simp
    rw [he, one_smul]

theorem forward_eq_radial (D : CutoffData) (x : PlanePoint) (hx : D.inner.value x ≤ 1) :
    D.forward x = D.radial x := by
  by_cases hx0 : x = 0
  · rw [hx0, D.forward_zero, radial_zero D.radial D.radial_law]
  · rw [forward, warp_lower hx, div_one, mul_div_cancel_right₀ _ (D.inner.positive x hx0).ne']
    exact (radialFactor_apply D.inner D.radial D.radial_law x hx0).symm

theorem backward_eq_radial_inverse (D : CutoffData) (x : PlanePoint)
    (hx : D.inner.value (D.radial.symm x) ≤ 1) : D.backward x = D.radial.symm x := by
  by_cases hx0 : x = 0
  · rw [hx0, D.backward_zero, radial_zero D.radial.symm D.radial_law.symm]
  · have hc := D.factor_pos x hx0
    have he : D.radial.symm x = (D.factor x)⁻¹ • x :=
      Leaf.inverse_factor D.radial D.radial_law x (D.factor x) hc
        (radialFactor_apply D.inner D.radial D.radial_law x hx0)
    have hl : D.inner.value x ≤ D.factor x := by
      rw [he, D.inner.homogeneous _ (inv_pos.mpr hc).le, ← div_eq_inv_mul] at hx
      exact (div_le_iff₀ hc).mp hx |>.trans_eq (one_mul _)
    rw [backward, warp_lower hl, mul_div_cancel_right₀ _ (D.inner.positive x hx0).ne',
      one_div, he]

theorem continuousOn_forward (D : CutoffData) :
    ContinuousOn D.forward ({0}ᶜ : Set PlanePoint) := by
  have hf : ContinuousOn D.factor ({0}ᶜ : Set PlanePoint) := fun x hx =>
    (D.factor_continuousAt x (by simpa using hx)).continuousWithinAt
  have hR : ContinuousOn D.radius ({0}ᶜ : Set PlanePoint) := fun x hx =>
    (D.radius_continuousAt x (by simpa using hx)).continuousWithinAt
  have hw := continuousOn_parameters continuousOn_const hf hR D.inner.continuous.continuousOn
    (fun _ _ => by norm_num : ∀ x ∈ ({0}ᶜ : Set PlanePoint), (0 : ℝ) < 1)
    (fun x hx => D.one_lt_radius x (by simpa using hx))
  exact (hw.div D.inner.continuous.continuousOn
    (fun x hx => (D.inner.positive x (by simpa using hx)).ne')).smul continuous_id.continuousOn

theorem continuousOn_backward (D : CutoffData) :
    ContinuousOn D.backward ({0}ᶜ : Set PlanePoint) := by
  have hf : ContinuousOn D.factor ({0}ᶜ : Set PlanePoint) := fun x hx =>
    (D.factor_continuousAt x (by simpa using hx)).continuousWithinAt
  have hR : ContinuousOn D.radius ({0}ᶜ : Set PlanePoint) := fun x hx =>
    (D.radius_continuousAt x (by simpa using hx)).continuousWithinAt
  have hw := continuousOn_parameters (b := fun _ => (1 : ℝ)) hf continuousOn_const hR D.inner.continuous.continuousOn
    (fun x hx => D.factor_pos x (by simpa using hx))
    (fun x hx => D.factor_lt_radius x (by simpa using hx))
  exact (hw.div D.inner.continuous.continuousOn
    (fun x hx => (D.inner.positive x (by simpa using hx)).ne')).smul continuous_id.continuousOn

theorem continuous_forward (D : CutoffData) : Continuous D.forward := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hn : ∀ᶠ z in nhds (0 : PlanePoint), D.inner.value z < 1 :=
      (isOpen_lt D.inner.continuous continuous_const).mem_nhds (by
        change D.inner.value 0 < 1
        rw [D.inner.zero]
        norm_num)
    have he : D.forward =ᶠ[nhds (0 : PlanePoint)] D.radial :=
      hn.mono (fun z hz => D.forward_eq_radial z hz.le)
    exact D.radial.continuous.continuousAt.congr_of_eventuallyEq he
  · exact (D.continuousOn_forward x (by simpa using hx)).continuousAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hx))

theorem continuous_backward (D : CutoffData) : Continuous D.backward := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hh : Continuous (fun z => D.inner.value (D.radial.symm z)) :=
      D.inner.continuous.comp D.radial.symm.continuous
    have hn : ∀ᶠ z in nhds (0 : PlanePoint), D.inner.value (D.radial.symm z) < 1 :=
      (isOpen_lt hh continuous_const).mem_nhds (by
        change D.inner.value (D.radial.symm 0) < 1
        rw [radial_zero D.radial.symm D.radial_law.symm, D.inner.zero]
        norm_num)
    have he : D.backward =ᶠ[nhds (0 : PlanePoint)] D.radial.symm :=
      hn.mono (fun z hz => D.backward_eq_radial_inverse z hz.le)
    exact D.radial.symm.continuous.continuousAt.congr_of_eventuallyEq he
  · exact (D.continuousOn_backward x (by simpa using hx)).continuousAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hx))

/-- An ambient homeomorphism, derived from scalar interpolation; there is no
unproved extension or disk theorem among its premises. -/
def homeomorph (D : CutoffData) : PlanePoint ≃ₜ PlanePoint where
  toFun := D.forward
  invFun := D.backward
  left_inv := D.backward_forward
  right_inv := D.forward_backward
  continuous_toFun := D.continuous_forward
  continuous_invFun := D.continuous_backward

theorem homeomorph_fixed_outside (D : CutoffData) (x : PlanePoint)
    (hx : 1 ≤ D.outer.value x) : D.homeomorph x = x := by
  have hx0 : x ≠ 0 := by
    intro he
    rw [he, D.outer.zero] at hx
    norm_num at hx
  have hR : D.radius x ≤ D.inner.value x := by
    apply (div_le_iff₀ (D.outer.positive x hx0)).mpr
    nlinarith [D.inner.positive x hx0]
  change D.forward x = x
  rw [forward, warp_fixed_above (D.one_lt_radius x hx0) hR,
    div_self (D.inner.positive x hx0).ne', one_smul]

theorem homeomorph_fixed_ray (D : CutoffData) (x : PlanePoint) (hx : D.radial x = x) :
    D.homeomorph x = x := by
  by_cases hx0 : x = 0
  · exact hx0 ▸ D.forward_zero
  · have hc : D.factor x = 1 := by
      change D.inner.value (D.radial x) / D.inner.value x = 1
      rw [hx, div_self (D.inner.positive x hx0).ne']
    change D.forward x = x
    rw [forward, hc, warp_identity (by norm_num) (D.one_lt_radius x hx0),
      div_self (D.inner.positive x hx0).ne', one_smul]

#print axioms homeomorph
#print axioms homeomorph_fixed_outside
#print axioms homeomorph_fixed_ray

end Conj1.LetterA.Forest.CutoffData

end
