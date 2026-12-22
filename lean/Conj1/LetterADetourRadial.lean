import Conj1.LetterALeaf
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Local radial detours

The punctured radial map pushes the interior of a closed ball to its sphere,
and fixes the exterior. Conjugation by an ambient homeomorphism gives a detour
around any ambient disk, with a controlled surrounding disk as its support.
These maps will be composed for a finite disjoint family; they are not assumed
to exist as a replacement for the geometric routing theorem.
-/

noncomputable section

namespace Conj1.LetterA.Detour

def radialPush (R : ℝ) (x : PlanePoint) : PlanePoint :=
  (max 1 (R / ‖x‖)) • x

theorem radialPush_continuousOn (R : ℝ) :
    ContinuousOn (radialPush R) ({0}ᶜ : Set PlanePoint) := by
  intro x hx
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hx)
  apply ContinuousAt.continuousWithinAt
  unfold radialPush
  fun_prop

theorem radialPush_norm (R : ℝ) (x : PlanePoint) (hx : x ≠ 0) :
    ‖radialPush R x‖ = max ‖x‖ R := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [radialPush, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _))]
  rw [max_mul_of_nonneg _ _ hn.le, one_mul, div_mul_cancel₀ _ hn.ne']

theorem radialPush_fixed (R : ℝ) (x : PlanePoint) (h : R ≤ ‖x‖)
    (hx : x ≠ 0) : radialPush R x = x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr : R / ‖x‖ ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using h)
  simp [radialPush, max_eq_left hr]

theorem radialPush_avoids (R r : ℝ) (h : r < R) (x : PlanePoint) (hx : x ≠ 0) :
    r < ‖radialPush R x‖ := by
  rw [radialPush_norm R x hx]
  exact h.trans_le (le_max_right _ _)

theorem radialPush_local (R : ℝ) (x : PlanePoint) (hx : x ≠ 0)
    (h : ‖x‖ ≤ R) : ‖radialPush R x‖ ≤ R := by
  rw [radialPush_norm R x hx, max_eq_right h]

/-- An actual continuous detour map with controlled support. The obstacle and
the support are different sets: the image must miss the former and may meet
the boundary of the latter. -/
structure LocalPush (K U : Set PlanePoint) where
  center : PlanePoint
  center_mem : center ∈ K
  subset : K ⊆ U
  map : PlanePoint → PlanePoint
  continuous : ContinuousOn map ({center}ᶜ : Set PlanePoint)
  avoids : ∀ x, x ≠ center → map x ∉ K
  fixed : ∀ x, x ∉ U → map x = x
  mapsWithin : ∀ x, x ≠ center → x ∈ U → map x ∈ U

def ambientBall (h : PlanePoint ≃ₜ PlanePoint) (r : ℝ) : Set PlanePoint :=
  {x | ‖h x‖ ≤ r}

def ambientPush (h : PlanePoint ≃ₜ PlanePoint) (R : ℝ) (x : PlanePoint) : PlanePoint :=
  h.symm (radialPush R (h x))

theorem ambientPush_continuousOn (h : PlanePoint ≃ₜ PlanePoint) (R : ℝ) :
    ContinuousOn (ambientPush h R) ({h.symm 0}ᶜ : Set PlanePoint) := by
  apply h.symm.continuous.continuousOn.comp
    ((radialPush_continuousOn R).comp h.continuous.continuousOn ?_) (fun _ _ => Set.mem_univ _)
  intro x hx
  change h x ∉ ({0} : Set PlanePoint)
  intro he
  apply hx
  have he' : h x = 0 := Set.mem_singleton_iff.mp he
  simpa only [Set.mem_singleton_iff, ← he', h.symm_apply_apply]

/-- Concrete radial construction of a local detour for an ambient disk. -/
def ambientLocalPush (h : PlanePoint ≃ₜ PlanePoint) (r R : ℝ)
    (hr : 0 ≤ r) (hR : r < R) : LocalPush (ambientBall h r) (ambientBall h R) where
  center := h.symm 0
  center_mem := by simp [ambientBall, hr]
  subset := fun _ hx => hx.trans hR.le
  map := ambientPush h R
  continuous := ambientPush_continuousOn h R
  avoids := by
    intro x hx hm
    have hn : h x ≠ 0 := fun he => hx (by rw [← he, h.symm_apply_apply])
    have hh := radialPush_avoids R r hR (h x) hn
    have hm' : ‖radialPush R (h x)‖ ≤ r := by
      simpa only [ambientBall, Set.mem_setOf_eq, ambientPush, h.apply_symm_apply] using hm
    exact (not_le_of_gt hh) hm'
  fixed := by
    intro x hx
    have hnR : R < ‖h x‖ := lt_of_not_ge hx
    have hn : h x ≠ 0 := by
      intro he
      rw [he, norm_zero] at hnR
      linarith
    simp only [ambientPush, radialPush_fixed R (h x) hnR.le hn, h.symm_apply_apply]
  mapsWithin := by
    intro x hx hm
    have hn : h x ≠ 0 := fun he => hx (by rw [← he, h.symm_apply_apply])
    change ‖h (h.symm (radialPush R (h x)))‖ ≤ R
    rw [h.apply_symm_apply]
    exact radialPush_local R (h x) hn hm

#print axioms radialPush_continuousOn
#print axioms radialPush_norm
#print axioms ambientLocalPush

end Conj1.LetterA.Detour

end
