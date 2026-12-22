import Conj1.LetterAModel

/-! Finite support bounds for the explicit comb, including empty colour classes. -/

namespace Conj1.LetterA

theorem exists_support_radius {V : Type*} [Fintype V] (s : V → ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ v, |s v| < R := by
  classical
  let R : ℝ := 1 + ∑ v : V, |s v|
  refine ⟨R, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ v : V, |s v| :=
      Finset.sum_nonneg (fun v _ => abs_nonneg (s v))
    dsimp [R]
    linarith
  · intro v
    have hv : |s v| ≤ ∑ w : V, |s w| :=
      Finset.single_le_sum (fun w _ => abs_nonneg (s w)) (Finset.mem_univ v)
    dsimp [R]
    linarith

/-- No separation hypothesis is imposed on different colours. Empty and
singleton colour classes contribute no constraint to the finite minimum. -/
theorem exists_support_separation {V : Type*} [Fintype V]
    (χ : V → Axis) (s : V → ℝ) (hs : DistinctSupports χ s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ u v, u ≠ v → χ u = χ v → δ ≤ |s u - s v| := by
  classical
  let P := {p : V × V // p.1 ≠ p.2 ∧ χ p.1 = χ p.2}
  have hp : ∀ p : P, 0 < |s p.val.1 - s p.val.2| := by
    intro p
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    intro he
    exact p.property.1 (hs _ _ p.property.2 he)
  obtain ⟨r, hr, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound
    (fun p : P => |s p.val.1 - s p.val.2|) hp
  refine ⟨min 1 r, lt_min one_pos hr, min_le_left _ _, ?_⟩
  intro u v huv hχ
  exact (min_le_right 1 r).trans (hmin ⟨(u, v), huv, hχ⟩)

/-- Exact numerical choices in the letter: rho=delta/100 and h=rho/100.
All local gaps used by the thick comb stay strictly positive. -/
theorem comb_width_bounds {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let ρ := δ / 100
    let h := ρ / 100
    0 < ρ ∧ ρ ≤ 1 / 100 ∧ 0 < h ∧ h < ρ ∧
      2 * h < δ ∧ 2 * h < δ - 3 * ρ / 2 ∧ 2 * h < 1 - 2 * ρ := by
  dsimp
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Parameters exist for every finite instance with injective supports in
each colour class; there is no hidden nonemptiness assumption. -/
theorem exists_comb_parameters {V : Type*} [Fintype V]
    (χ : V → Axis) (s : V → ℝ) (hs : DistinctSupports χ s) :
    ∃ R δ : ℝ, 1 ≤ R ∧ (∀ v, |s v| < R) ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ u v, u ≠ v → χ u = χ v → δ ≤ |s u - s v| := by
  obtain ⟨R, hR, hsR⟩ := exists_support_radius s
  obtain ⟨δ, hδ, hδ1, hsep⟩ := exists_support_separation χ s hs
  exact ⟨R, δ, hR, hsR, hδ, hδ1, hsep⟩

#print axioms exists_support_radius
#print axioms exists_support_separation
#print axioms comb_width_bounds
#print axioms exists_comb_parameters

end Conj1.LetterA
