import Mathlib
import Conj1.BlockMotion
import Conj1.BlockGeomLayoutBoxes

/-! Turning actual closed route-window exclusions into constituent inequalities.
This module imports no cap, host, gadget or routing-existence implementation. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

def motionWindow (xi c : ℝ) : Rect :=
  rectangle (xi-1) (xi+1) (c-1) (c+1) (by linarith) (by linarith)

def OutsideColumn (b : Box) (xi c : ℝ) : Prop :=
  b.hi .x ≤ xi-1 ∨ xi+1 ≤ b.lo .x ∨ b.hi .z ≤ c-1 ∨ c+1 ≤ b.lo .z

theorem outsideColumn_of_rect_disjoint (r : Rect) (s h xi c : ℝ) (hh : 0 ≤ h)
    (hd : Disjoint r.closed (motionWindow xi c).closed) :
    OutsideColumn (r.extrude .y s h hh) xi c := by
  by_contra hn
  have hn' : ¬ (r.hi 0 ≤ xi-1 ∨ xi+1 ≤ r.lo 0 ∨
      r.hi 1 ≤ c-1 ∨ c+1 ≤ r.lo 1) := by
    simpa [OutsideColumn, Rect.extrude, Axis.tangent] using hn
  push_neg at hn'
  let x : PlanePoint := ![max (r.lo 0) (xi-1), max (r.lo 1) (c-1)]
  have hr : x ∈ r.closed := by
    intro j
    fin_cases j
    · exact ⟨le_max_left _ _, max_le (r.positive 0).le hn'.1.le⟩
    · exact ⟨le_max_left _ _, max_le (r.positive 1).le hn'.2.2.1.le⟩
  have hw : x ∈ (motionWindow xi c).closed := by
    intro j
    fin_cases j
    · exact ⟨le_max_right _ _, max_le hn'.2.1.le
        (by dsimp [motionWindow, rectangle]; linarith)⟩
    · exact ⟨le_max_right _ _, max_le hn'.2.2.2.le
        (by dsimp [motionWindow, rectangle]; linarith)⟩
  exact Set.disjoint_left.mp hd hr hw

/- -/
theorem outside_or_low_of_window_low (r : Rect) (s h xi c : ℝ)
    (hh : 0 ≤ h) (hs : h < 1)
    (hlow : ∀ x ∈ r.closed, x ∈ (motionWindow xi c).closed → x 1 ≤ c-h) :
    OutsideColumn (r.extrude .y s h hh) xi c ∨ r.hi 1 ≤ c-h := by
  by_cases ho : OutsideColumn (r.extrude .y s h hh) xi c
  · exact Or.inl ho
  right
  by_contra hh'
  have htop : c-h < r.hi 1 := lt_of_not_ge hh'
  have hn : ¬ (r.hi 0 ≤ xi-1 ∨ xi+1 ≤ r.lo 0 ∨
      r.hi 1 ≤ c-1 ∨ c+1 ≤ r.lo 1) := by
    simpa [OutsideColumn, Rect.extrude, Axis.tangent] using ho
  push_neg at hn
  have hgap : max (r.lo 1) (c-h) < min (r.hi 1) (c+1) := by
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨r.positive 1, hn.2.2.2⟩, ⟨htop, by linarith⟩⟩
  obtain ⟨z, hzlo, hzhi⟩ := exists_between hgap
  have hrlo : r.lo 1 < z := (le_max_left _ _).trans_lt hzlo
  have hzlow : c-h < z := (le_max_right _ _).trans_lt hzlo
  have hrhi : z < r.hi 1 := hzhi.trans_le (min_le_left _ _)
  have hzhi : z < c+1 := hzhi.trans_le (min_le_right _ _)
  let x : PlanePoint := ![max (r.lo 0) (xi-1), z]
  have hr : x ∈ r.closed := by
    intro j
    fin_cases j
    · exact ⟨le_max_left _ _, max_le (r.positive 0).le hn.1.le⟩
    · exact ⟨hrlo.le, hrhi.le⟩
  have hw : x ∈ (motionWindow xi c).closed := by
    intro j
    fin_cases j
    · exact ⟨le_max_right _ _, max_le hn.2.1.le
        (by dsimp [motionWindow, rectangle]; linarith)⟩
    · exact ⟨by dsimp [x, motionWindow, rectangle]; linarith, hzhi.le⟩
  have he := hlow x hr hw
  change z ≤ c-h at he
  linarith

theorem outsideColumn_of_center_gap (r : Rect) (s h xi c row : ℝ) (hh : 0 ≤ h)
    (hlo : row-1 ≤ r.lo 0) (hhi : r.hi 0 ≤ row+1)
    (hgap : xi+4 < row ∨ row+4 < xi) :
    OutsideColumn (r.extrude .y s h hh) xi c := by
  rcases hgap with hgap | hgap
  · right; left
    change xi+1 ≤ r.lo 0
    linarith
  · left
    change r.hi 0 ≤ xi-1
    linarith

#print axioms outsideColumn_of_rect_disjoint
#print axioms outside_or_low_of_window_low

end BlockMotion
end Conj1
