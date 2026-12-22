import Conj1.LetterATerminalsGeneric

/-! Fresh terminal disks for labels with no prescribed terminal. Their entire
rectangles avoid the existing compact material and every critical line. -/

noncomputable section

namespace Conj1.LetterA

theorem exists_free_terminal_rectangles {I : Type*} [Fintype I]
    (K : Set PlanePoint) (hK : IsCompact K) (C : Fin 2 → Finset ℝ) :
    ∃ r : I → Rect,
      (∀ i, Disjoint (r i).closed K) ∧
      (∀ i k, i ≠ k → Disjoint (r i).closed (r k).closed) ∧
      (∀ i j c, c ∈ C j → c < (r i).lo j) := by
  classical
  have hbdd : BddAbove ((fun p : PlanePoint => p 0) '' K) :=
    (hK.image (continuous_apply 0)).bddAbove
  obtain ⟨R, hR⟩ := hbdd
  let L := (j : Fin 2) × ↥(C j)
  obtain ⟨B, hB, hCB⟩ := exists_support_radius (fun l : L => (l.2 : ℝ))
  let A := max R B
  let tag (i : I) : ℕ := (Fintype.equivFin I i).val
  let p (i : I) : PlanePoint := ![A + 4 * (tag i : ℝ) + 4, B + 4]
  let r (i : I) : Rect := centeredRect (p i) (1 / 4) (by norm_num)
  have hcrit : ∀ i j c, c ∈ C j → c < (r i).lo j := by
    intro i j c hc
    have hcB : c < B := (le_abs_self c).trans_lt (hCB ⟨j, ⟨c, hc⟩⟩)
    have hBA : B ≤ A := le_max_right _ _
    have ht : (0 : ℝ) ≤ tag i := by positivity
    fin_cases j
    · change c < A + 4 * (tag i : ℝ) + 4 - 1 / 4
      linarith
    · change c < B + 4 - 1 / 4
      linarith
  refine ⟨r, ?_, ?_, hcrit⟩
  · intro i
    apply Set.disjoint_left.mpr
    intro x hx hxin
    have hxR : x 0 ≤ R := hR ⟨x, hxin, rfl⟩
    have hx0 := (hx 0).1
    change A + 4 * (tag i : ℝ) + 4 - 1 / 4 ≤ x 0 at hx0
    have hRA : R ≤ A := le_max_left _ _
    have ht : (0 : ℝ) ≤ tag i := by positivity
    linarith
  · intro i k hik
    have htne : tag i ≠ tag k := fun he => hik ((Fintype.equivFin I).injective (Fin.ext he))
    apply Set.disjoint_left.mpr
    intro x hxi hxk
    have hix := hxi 0
    have hkx := hxk 0
    change (A + 4 * (tag i : ℝ) + 4 - 1 / 4 ≤ x 0 ∧
      x 0 ≤ A + 4 * (tag i : ℝ) + 4 + 1 / 4) at hix
    change (A + 4 * (tag k : ℝ) + 4 - 1 / 4 ≤ x 0 ∧
      x 0 ≤ A + 4 * (tag k : ℝ) + 4 + 1 / 4) at hkx
    rcases lt_or_gt_of_ne htne with h | h
    · have hh : (tag i : ℝ) + 1 ≤ tag k := by exact_mod_cast h
      linarith [hix.2, hkx.1]
    · have hh : (tag k : ℝ) + 1 ≤ tag i := by exact_mod_cast h
      linarith [hkx.2, hix.1]

#print axioms exists_free_terminal_rectangles

end Conj1.LetterA

end
