import Conj1.LetterATerminals
import Conj1.LetterATrace

/- -/

noncomputable section

namespace Conj1.LetterA

theorem finite_center_clearance {I : Type*} [Fintype I]
    (p : I → PlanePoint) (C : Fin 2 → Finset ℝ) (bound : ℝ) (hbound : 0 < bound) :
    ∃ ε : ℝ, 0 < ε ∧ ε < bound ∧ ∀ i j c, c ∈ C j → c ≠ p i j →
      2 * ε < |c - p i j| := by
  classical
  let L := (j : Fin 2) × ↥(C j)
  let E := {e : I × L // (e.2.2 : ℝ) ≠ p e.1 e.2.1}
  have hpos (e : E) : 0 < |(e.val.2.2 : ℝ) - p e.val.1 e.val.2.1| :=
    abs_pos.mpr (sub_ne_zero.mpr e.property)
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound
    (fun e : E => |(e.val.2.2 : ℝ) - p e.val.1 e.val.2.1|) hpos
  let ε := min bound δ / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_, ?_⟩
  · have hm := min_le_left bound δ
    dsimp [ε]
    linarith
  · intro i j c hc hcp
    have hm := hmin ⟨(i, ⟨j, ⟨c, hc⟩⟩), hcp⟩
    have hd := min_le_right bound δ
    dsimp [ε]
    linarith

def centeredRect (p : PlanePoint) (ε : ℝ) (hε : 0 < ε) : Rect where
  lo j := p j - ε
  hi j := p j + ε
  positive j := by linarith

theorem centeredRect_center (p : PlanePoint) (ε : ℝ) (hε : 0 < ε) :
    p ∈ interior (centeredRect p ε hε).closed := by
  rw [GlueGeom.rect_interior_eq_pi]
  intro j _
  change p j - ε < p j ∧ p j < p j + ε
  constructor <;> linarith

/-- A single width makes all rectangles generic relative to every critical
line, without asking different input supports to be different numbers. -/
theorem exists_generic_terminal_rectangles {I : Type*} [Fintype I]
    (p : I → PlanePoint) (C : Fin 2 → Finset ℝ) (bound : ℝ) (hbound : 0 < bound) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε < bound ∧
      (∀ i j c, c ∈ C j →
        c ≠ (centeredRect (p i) ε hε).lo j ∧ c ≠ (centeredRect (p i) ε hε).hi j) ∧
      (∀ i j c, c ∈ C j →
        ((centeredRect (p i) ε hε).lo j ≤ c ∧
          c ≤ (centeredRect (p i) ε hε).hi j ↔ c = p i j)) := by
  obtain ⟨ε, hε, he, hgap⟩ := finite_center_clearance p C bound hbound
  refine ⟨ε, hε, he, ?_, ?_⟩
  · intro i j c hc
    by_cases hcp : c = p i j
    · constructor
      · change c ≠ p i j - ε
        rw [hcp]
        linarith
      · change c ≠ p i j + ε
        rw [hcp]
        linarith
    · have hg := hgap i j c hc hcp
      constructor
      · intro hl
        change c = p i j - ε at hl
        rw [hl, show p i j - ε - p i j = -ε by ring, abs_neg, abs_of_pos hε] at hg
        linarith
      · intro hu
        change c = p i j + ε at hu
        rw [hu, show p i j + ε - p i j = ε by ring, abs_of_pos hε] at hg
        linarith
  · intro i j c hc
    change (p i j - ε ≤ c ∧ c ≤ p i j + ε) ↔ c = p i j
    constructor
    · intro hm
      by_contra hcp
      have hg := hgap i j c hc hcp
      have habs : |c - p i j| ≤ ε := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      linarith
    · intro hcp
      rw [hcp]
      constructor <;> linarith

namespace TerminalData

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}

theorem centeredRect_subset_receiver (D : TerminalData G χ s)
    (e : OrderedEdge G χ) (ε : ℝ) (hε : 0 < ε) (he : ε ≤ 1 / 10) :
    (centeredRect (D.center e) ε hε).closed ⊆ (D.receiver e).closed := by
  intro p hp
  apply (D.mem_receiver e p).mpr
  have hp0 := hp 0
  have hp1 := hp 1
  change D.center e 0 - ε ≤ p 0 ∧ p 0 ≤ D.center e 0 + ε at hp0
  change D.center e 1 - ε ≤ p 1 ∧ p 1 ≤ D.center e 1 + ε at hp1
  constructor <;> constructor <;> linarith [hp0.1, hp0.2, hp1.1, hp1.2]

end TerminalData

#print axioms finite_center_clearance
#print axioms exists_generic_terminal_rectangles
#print axioms TerminalData.centeredRect_subset_receiver

end Conj1.LetterA

end
