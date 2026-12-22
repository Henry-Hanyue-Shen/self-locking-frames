import Mathlib
import Conj1.GadgetsBoxes

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

namespace Full

private theorem bridgeXYX_bridgeXYY_window_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (h) (5*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (1/2) (1) (-1/10) (1/10) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-5*h) (-4*h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-2*h) (-h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep5 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-5*h) (-h) (-1/4-2*h) (-1/4-h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep6 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-5*h) (-h) (-1/4+h) (-1/4+2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep7 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-2*h) (8*h) (-1/4-2*h) (-1/4-h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep8 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (7*h) (8*h) (-1/4-2*h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep9 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (11/20) (13/20) (0) (3/5) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYX_bridgeXYY_window_sep10 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-1) (13/20) (1/2) (3/5) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

theorem bridgeXYX_bridgeXYY_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (bridgeXYX o h hh hs L hL) (bridgeXYY o h hh hs L hL) .posY h := by
  constructor
  · intro t ht hbound
    apply not_hits_of_boxSeparated
    intro b hb c hc
    simp only [bridgeXYX, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bridgeXYX_bridgeXYY_window_sep0 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep1 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep2 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep3 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep4 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep5 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep6 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep7 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep8 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep9 o h hh hs L hL t ht hbound c hc
    · exact bridgeXYX_bridgeXYY_window_sep10 o h hh hs L hL t ht hbound c hc
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX],
        rawBrick o (h) (2*h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX],
        rawBrick o (-2*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (5*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX],
        rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX],
        rawBrick o (-2*h) (2*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX],
        rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem bridgeXYW_bridgeXYX_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (bridgeXYW o h hh hs L hL) (bridgeXYX o h hh hs L hL) .posX h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [bridgeXYX, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW],
        rawBrick o (-h) (h) (-5*h) (-4*h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW],
        rawBrick o (-h) (h) (-2*h) (-h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW],
        rawBrick o (-h) (h) (-5*h) (-4*h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW],
        rawBrick o (-h) (h) (-5*h) (-h) (-1/4+h) (-1/4+2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW],
        rawBrick o (-h) (h) (-5*h) (-h) (-1/4-2*h) (-1/4-h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYX], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

private theorem bridgeXYW_bridgeXYY_weak_posX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_posX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_negX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_negX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_negY_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.negY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_negY_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.negY.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_posZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_posZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_negZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXYW_bridgeXYY_weak_negZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

theorem bridgeXYW_bridgeXYY_weak (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    OneBlockedWindow (bridgeXYW o h hh hs L hL) (bridgeXYY o h hh hs L hL) .posY h := by
  constructor
  · intro d hd t ht hbound
    cases d
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeXYW_bridgeXYY_weak_posX_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXYW_bridgeXYY_weak_posX_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeXYW_bridgeXYY_weak_negX_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXYW_bridgeXYY_weak_negX_sep1 o h hh hs L hL t ht hbound c hc
    · exact False.elim (hd rfl)
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeXYW_bridgeXYY_weak_negY_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXYW_bridgeXYY_weak_negY_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeXYW_bridgeXYY_weak_posZ_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXYW_bridgeXYY_weak_posZ_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeXYW_bridgeXYY_weak_negZ_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXYW_bridgeXYY_weak_negZ_sep1 o h hh hs L hL t ht hbound c hc
  · intro t ht hth
    apply (hits_iff _ _ _).mpr
    refine ⟨rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW],
      rawBrick o (h) (6*h) (-h) (h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYY], ?_⟩
    intro a
    cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
      Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem bridgeXYW_bridgeXYY_weak_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXYW o h hh hs L hL)
    (hq : q.boxes = bridgeXYY o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (6*h) (-h) (h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, bridgeXYW]) (by simp [hq, bridgeXYY]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeXYX_bridgeXYY_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXYX o h hh hs L hL)
    (hq : q.boxes = bridgeXYY o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (2*h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, bridgeXYX]) (by simp [hq, bridgeXYY]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeXYW_bridgeXYX_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXYW o h hh hs L hL)
    (hq : q.boxes = bridgeXYX o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (-2*h) (-h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, bridgeXYW]) (by simp [hq, bridgeXYX]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeXYW_forward (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (bridgeXYW o h hh hs L hL), ∀ t : ℝ, 0 ≤ t →
      x .x + t ≤ o .x + 8*h → x + Dir.posX.displacement t ∈
        Solid (bridgeXYW o h hh hs L hL) := by
  rintro x ⟨b, hb, hx⟩ t ht hcap
  simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    by_cases hn : x .x + t ≤ o .x + h
    · refine ⟨rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
    · refine ⟨rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith), by simp [bridgeXYW], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith

theorem bridgeXYX_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (bridgeXYX o h hh hs L hL), x .x < o .x + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [bridgeXYX, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hxx := hx Axis.x
    norm_num [rawBrick, xyz] at hxx <;> linarith

theorem bridgeXYY_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (bridgeXYY o h hh hs L hL), x .x < o .x + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hxx := hx Axis.x
    norm_num [rawBrick, xyz] at hxx <;> linarith

theorem bridgeXYW_bridgeXYX_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXYW o h hh hs L hL)
    (hq : q.boxes = bridgeXYX o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using
      bridgeXYW_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using
      bridgeXYX_before_front o h hh hs L hL

theorem bridgeXYW_bridgeXYY_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXYW o h hh hs L hL)
    (hq : q.boxes = bridgeXYY o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using
      bridgeXYW_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using
      bridgeXYY_before_front o h hh hs L hL

theorem bridgeXY_short (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*h) :
    ¬ Hits (bridgeXYX o h hh hs L hL) (bridgeXYY o h hh hs L hL) (xyz 0 t 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [bridgeXYX, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

private theorem bridgeXY_exit_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (h) (5*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (1/2) (1) (-1/10) (1/10) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-5*h) (-4*h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-2*h) (-h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep5 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-5*h) (-h) (-1/4-2*h) (-1/4-h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep6 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-5*h) (-h) (-1/4+h) (-1/4+2*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep7 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-2*h) (8*h) (-1/4-2*h) (-1/4-h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep8 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (7*h) (8*h) (-1/4-2*h) (h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep9 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (11/20) (13/20) (0) (3/5) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXY_exit_sep10 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXYY o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (-1) (13/20) (1/2) (3/5) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

theorem bridgeXY_exit (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeXYX o h hh hs L hL) (bridgeXYY o h hh hs L hL) (xyz t (12*h) 0) := by
  apply not_hits_of_boxSeparated
  intro b hb c hc
  simp only [bridgeXYX, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bridgeXY_exit_sep0 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep1 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep2 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep3 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep4 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep5 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep6 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep7 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep8 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep9 o h hh hs L hL t ht c hc
  · exact bridgeXY_exit_sep10 o h hh hs L hL t ht c hc


theorem bridgeXYW_extract_X (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeXYW o h hh hs L hL) (bridgeXYX o h hh hs L hL) (xyz t 0 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [bridgeXYX, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem bridgeXYW_extract_Y (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeXYW o h hh hs L hL) (bridgeXYY o h hh hs L hL) (xyz t 0 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [bridgeXYY, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

end Full

#print axioms Full.bridgeXYW_extract_Y

end Gadgets
end Conj1

