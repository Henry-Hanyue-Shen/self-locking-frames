import Mathlib
import Conj1.BlockGeomRouteLow

/-! Quantitative separation of the actual unbounded macro terminal packages.
The bus width is the same `channelWidth (N*N)` used by all block terminals. -/

namespace Conj1
namespace BlockGeom
namespace RouteLow

noncomputable section

theorem macro_poles_reverse_separated (base cMin : ℝ) {N : ℕ}
    (j k : Fin N) (hjk : j < k) :
    (macroTerminal base cMin k).pole+2*channelWidth (N*N) <
      (macroTerminal base cMin j).pole := by
  have hN : 1 ≤ N := by have hj := j.isLt; omega
  have hNN : N ≤ N*N := by simpa using Nat.mul_le_mul_left N hN
  have hw := channelWidth_antitone hNN
  have hp := poles_reverse_separated (N := N) base (show j.val < k.val from hjk)
  change pole base N k.val+2*channelWidth (N*N) < pole base N j.val
  linarith

theorem macro_levels_separated (base cMin : ℝ) {N : ℕ}
    (j k : Fin N) (hjk : j < k) :
    (macroTerminal base cMin j).level+(macroTerminal base cMin j).radius+
      2*channelWidth (N*N) <
      (macroTerminal base cMin k).level-(macroTerminal base cMin k).radius := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hstep : (j.val : ℝ)+1 ≤ (k.val : ℝ) := by
    exact_mod_cast (show j.val+1 ≤ k.val from hjk)
  have hdiff : (1 : ℝ) ≤ (k.val : ℝ)-(j.val : ℝ) := by linarith
  have hprod : (N : ℝ)+1 ≤ ((N : ℝ)+1)*((k.val : ℝ)-(j.val : ℝ)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff
      (show (0 : ℝ) ≤ (N : ℝ)+1 by positivity)
  have hw := (channelWidth_bounds (N*N)).2
  dsimp [macroTerminal, xyBandBase]
  nlinarith

theorem macro_poles_separated (base cMin : ℝ) {N : ℕ}
    (j k : Fin N) (hne : j ≠ k) :
    (macroTerminal base cMin j).pole+2*channelWidth (N*N) <
        (macroTerminal base cMin k).pole ∨
    (macroTerminal base cMin k).pole+2*channelWidth (N*N) <
        (macroTerminal base cMin j).pole := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inr (macro_poles_reverse_separated base cMin j k h)
  · exact Or.inl (macro_poles_reverse_separated base cMin k j h)

theorem macro_pole_lt_gate (base cMin : ℝ) {N : ℕ} (j k : Fin N) :
    (macroTerminal base cMin j).pole+channelWidth (N*N) <
      (macroTerminal base cMin k).gateX := by
  have hp := (pole_bounds base j.isLt).2
  have hw := (channelWidth_bounds (N*N)).2
  change pole base N j.val+channelWidth (N*N) < base-2-1/5
  linarith

theorem macro_width_le_radius (base cMin : ℝ) {N : ℕ} (j : Fin N) :
    channelWidth (N*N) ≤ (macroTerminal base cMin j).radius := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hw := (channelWidth_bounds (N*N)).2
  change channelWidth (N*N) ≤ 10*(N : ℝ)+2
  linarith

theorem macro_packages_disjoint (base cMin : ℝ) {N : ℕ}
    (j k : Fin N) (hne : j ≠ k) (Y : ℝ) :
    Disjoint ((macroTerminal base cMin j).package (channelWidth (N*N)) Y)
      ((macroTerminal base cMin k).package (channelWidth (N*N)) Y) := by
  have hw := (channelWidth_bounds (N*N)).1.le
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Terminal.packages_disjoint _ _ hw
      (macro_width_le_radius base cMin k) (macro_width_le_radius base cMin j)
      (macro_poles_reverse_separated base cMin j k h)
      (macro_pole_lt_gate base cMin j k) (macro_pole_lt_gate base cMin k j)
      (macro_levels_separated base cMin j k h)).symm
  · exact Terminal.packages_disjoint _ _ hw
      (macro_width_le_radius base cMin j) (macro_width_le_radius base cMin k)
      (macro_poles_reverse_separated base cMin k j h)
      (macro_pole_lt_gate base cMin k j) (macro_pole_lt_gate base cMin j k)
      (macro_levels_separated base cMin k j h)

#print axioms macro_poles_reverse_separated
#print axioms macro_levels_separated
#print axioms macro_packages_disjoint

end
end RouteLow
end BlockGeom
end Conj1
