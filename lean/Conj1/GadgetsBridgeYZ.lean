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

private theorem bridgeYZZ_bridgeYZY_window_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-15*s) (L) (-4*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZZ_bridgeYZY_window_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZZ_bridgeYZY_window_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-5*s) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZZ_bridgeYZY_window_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-5*s) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZZ_bridgeYZY_window_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (12*s+6*h) (-4*h) (-3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZZ_bridgeYZY_window_sep5 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (12*s+4*h) (12*s+6*h) (-4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZZ_bridgeYZY_window_sep6 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (h) (12*s+6*h) (4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

theorem bridgeYZZ_bridgeYZY_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    WindowCore (bridgeYZZ o h hh hs L hL s lam hsh hlam) (bridgeYZY o h hh hs L hL s lam hsh hlam) .negX h := by
  constructor
  · intro t ht hbound
    apply not_hits_of_boxSeparated
    intro b hb c hc
    simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bridgeYZZ_bridgeYZY_window_sep0 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    · exact bridgeYZZ_bridgeYZY_window_sep1 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    · exact bridgeYZZ_bridgeYZY_window_sep2 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    · exact bridgeYZZ_bridgeYZY_window_sep3 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    · exact bridgeYZZ_bridgeYZY_window_sep4 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    · exact bridgeYZZ_bridgeYZY_window_sep5 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    · exact bridgeYZZ_bridgeYZY_window_sep6 o h hh hs L hL s lam hsh hlam t ht hbound c hc
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZZ],
        rawBrick o (-15*s) (-5*s) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-16*s) (-5*s) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZZ],
        rawBrick o (-6*s) (-5*s) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-16*s) (-5*s) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZZ],
        rawBrick o (-6*s) (-5*s) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZZ],
        rawBrick o (-16*s) (-5*s) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZZ],
        rawBrick o (-16*s) (-5*s) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem bridgeYZW_bridgeYZY_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    WindowCore (bridgeYZW o h hh hs L hL s lam hsh hlam) (bridgeYZY o h hh hs L hL s lam hsh hlam) .posY h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW],
        rawBrick o (h) (2*h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW],
        rawBrick o (-2*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW],
        rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW],
        rawBrick o (-2*h) (2*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW],
        rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZY], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

private theorem bridgeYZW_bridgeYZZ_weak_negX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_negX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_posY_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_posY_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_negY_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negY.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_negY_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.negY.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_posZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_posZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_negZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZW_bridgeYZZ_weak_negZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeYZZ o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

theorem bridgeYZW_bridgeYZZ_weak (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    OneBlockedWindow (bridgeYZW o h hh hs L hL s lam hsh hlam) (bridgeYZZ o h hh hs L hL s lam hsh hlam) .posX h := by
  constructor
  · intro d hd t ht hbound
    cases d
    · exact False.elim (hd rfl)
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeYZW_bridgeYZZ_weak_negX_sep0 o h hh hs L hL s lam hsh hlam t ht hbound c hc
      · exact bridgeYZW_bridgeYZZ_weak_negX_sep1 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeYZW_bridgeYZZ_weak_posY_sep0 o h hh hs L hL s lam hsh hlam t ht hbound c hc
      · exact bridgeYZW_bridgeYZZ_weak_posY_sep1 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeYZW_bridgeYZZ_weak_negY_sep0 o h hh hs L hL s lam hsh hlam t ht hbound c hc
      · exact bridgeYZW_bridgeYZZ_weak_negY_sep1 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeYZW_bridgeYZZ_weak_posZ_sep0 o h hh hs L hL s lam hsh hlam t ht hbound c hc
      · exact bridgeYZW_bridgeYZZ_weak_posZ_sep1 o h hh hs L hL s lam hsh hlam t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact bridgeYZW_bridgeYZZ_weak_negZ_sep0 o h hh hs L hL s lam hsh hlam t ht hbound c hc
      · exact bridgeYZW_bridgeYZZ_weak_negZ_sep1 o h hh hs L hL s lam hsh hlam t ht hbound c hc
  · intro t ht hth
    apply (hits_iff _ _ _).mpr
    refine ⟨rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW],
      rawBrick o (h) (12*s+6*h) (4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZZ], ?_⟩
    intro a
    cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      (repeat' constructor) <;> linarith

theorem bridgeYZZ_bridgeYZY_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (p q : Plate)
    (hp : p.boxes = bridgeYZZ o h hh hs L hL s lam hsh hlam) (hq : q.boxes = bridgeYZY o h hh hs L hL s lam hsh hlam) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-15*s) (-5*s) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, bridgeYZZ]) (by simp [hq, bridgeYZY]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeYZW_bridgeYZY_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (p q : Plate)
    (hp : p.boxes = bridgeYZW o h hh hs L hL s lam hsh hlam) (hq : q.boxes = bridgeYZY o h hh hs L hL s lam hsh hlam) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (2*h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, bridgeYZW]) (by simp [hq, bridgeYZY]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeYZW_bridgeYZZ_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (p q : Plate)
    (hp : p.boxes = bridgeYZW o h hh hs L hL s lam hsh hlam) (hq : q.boxes = bridgeYZZ o h hh hs L hL s lam hsh hlam) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (12*s+6*h) (4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, bridgeYZW]) (by simp [hq, bridgeYZZ]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeYZW_forward (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    ∀ x ∈ Solid (bridgeYZW o h hh hs L hL s lam hsh hlam), ∀ t : ℝ, 0 ≤ t →
      x .y + t ≤ o .y + 8*h → x + Dir.posY.displacement t ∈
        Solid (bridgeYZW o h hh hs L hL s lam hsh hlam) := by
  rintro x ⟨b, hb, hx⟩ t ht hcap
  simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    by_cases hn : x .y + t ≤ o .y + h
    · refine ⟨rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
    · refine ⟨rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeYZW], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith

theorem bridgeYZY_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    ∀ x ∈ Solid (bridgeYZY o h hh hs L hL s lam hsh hlam), x .y < o .y + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hxy := hx Axis.y
    norm_num [rawBrick, xyz] at hxy <;> linarith

theorem bridgeYZW_bridgeYZY_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (p q : Plate)
    (hp : p.boxes = bridgeYZW o h hh hs L hL s lam hsh hlam) (hq : q.boxes = bridgeYZY o h hh hs L hL s lam hsh hlam) :
    Disjoint (FrontRegion p .posY) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posY (o .y + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using bridgeYZW_forward o h hh hs L hL s lam hsh hlam
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using bridgeYZY_before_front o h hh hs L hL s lam hsh hlam

theorem bridgeYZZ_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    ∀ x ∈ Solid (bridgeYZZ o h hh hs L hL s lam hsh hlam), x .y < o .y + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hxy := hx Axis.y
    norm_num [rawBrick, xyz] at hxy <;> linarith

theorem bridgeYZW_bridgeYZZ_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (p q : Plate)
    (hp : p.boxes = bridgeYZW o h hh hs L hL s lam hsh hlam) (hq : q.boxes = bridgeYZZ o h hh hs L hL s lam hsh hlam) :
    Disjoint (FrontRegion p .posY) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posY (o .y + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using bridgeYZW_forward o h hh hs L hL s lam hsh hlam
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using bridgeYZZ_before_front o h hh hs L hL s lam hsh hlam

private theorem bridgeYZ_short_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ 12*s) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-15*s) (L) (-4*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-t) 0 0) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZ_short_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ 12*s) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-t) 0 0) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZ_short_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ 12*s) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-5*s) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-t) 0 0) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZ_short_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ 12*s) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-5*s) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-t) 0 0) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZ_short_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ 12*s) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (12*s+6*h) (-4*h) (-3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-t) 0 0) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZ_short_sep5 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ 12*s) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (12*s+4*h) (12*s+6*h) (-4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-t) 0 0) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

private theorem bridgeYZ_short_sep6 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ 12*s) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (h) (12*s+6*h) (4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-t) 0 0) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht, hbound]

theorem bridgeYZ_short (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ 12*s) :
    ¬ Hits (bridgeYZZ o h hh hs L hL s lam hsh hlam) (bridgeYZY o h hh hs L hL s lam hsh hlam) (xyz (-t) 0 0) := by
  apply not_hits_of_boxSeparated
  intro b hb c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bridgeYZ_short_sep0 o h hh hs L hL s lam hsh hlam t ht hbound c hc
  · exact bridgeYZ_short_sep1 o h hh hs L hL s lam hsh hlam t ht hbound c hc
  · exact bridgeYZ_short_sep2 o h hh hs L hL s lam hsh hlam t ht hbound c hc
  · exact bridgeYZ_short_sep3 o h hh hs L hL s lam hsh hlam t ht hbound c hc
  · exact bridgeYZ_short_sep4 o h hh hs L hL s lam hsh hlam t ht hbound c hc
  · exact bridgeYZ_short_sep5 o h hh hs L hL s lam hsh hlam t ht hbound c hc
  · exact bridgeYZ_short_sep6 o h hh hs L hL s lam hsh hlam t ht hbound c hc


private theorem bridgeYZ_lift_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-15*s) (L) (-4*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) 0 t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_lift_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) 0 t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_lift_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-5*s) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) 0 t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_lift_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-5*s) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) 0 t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_lift_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (12*s+6*h) (-4*h) (-3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) 0 t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_lift_sep5 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (12*s+4*h) (12*s+6*h) (-4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) 0 t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_lift_sep6 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (h) (12*s+6*h) (4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) 0 t) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

theorem bridgeYZ_lift (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeYZZ o h hh hs L hL s lam hsh hlam) (bridgeYZY o h hh hs L hL s lam hsh hlam) (xyz (-12*s) 0 t) := by
  apply not_hits_of_boxSeparated
  intro b hb c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bridgeYZ_lift_sep0 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_lift_sep1 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_lift_sep2 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_lift_sep3 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_lift_sep4 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_lift_sep5 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_lift_sep6 o h hh hs L hL s lam hsh hlam t ht c hc


private theorem bridgeYZ_minusY_after_lift_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-15*s) (L) (-4*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) (-t) (5*h)) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_minusY_after_lift_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) (-t) (5*h)) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_minusY_after_lift_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-5*s) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) (-t) (5*h)) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_minusY_after_lift_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (-5*s) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) (-t) (5*h)) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_minusY_after_lift_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (-16*s) (12*s+6*h) (-4*h) (-3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) (-t) (5*h)) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_minusY_after_lift_sep5 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (12*s+4*h) (12*s+6*h) (-4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) (-t) (5*h)) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

private theorem bridgeYZ_minusY_after_lift_sep6 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeYZY o h hh hs L hL s lam hsh hlam, BoxSeparated (rawBrick o (h) (12*s+6*h) (4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz (-12*s) (-t) (5*h)) := by
  intro c hc
  simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, hsh, hlam, ht]

theorem bridgeYZ_minusY_after_lift (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeYZZ o h hh hs L hL s lam hsh hlam) (bridgeYZY o h hh hs L hL s lam hsh hlam) (xyz (-12*s) (-t) (5*h)) := by
  apply not_hits_of_boxSeparated
  intro b hb c hc
  simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bridgeYZ_minusY_after_lift_sep0 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_minusY_after_lift_sep1 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_minusY_after_lift_sep2 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_minusY_after_lift_sep3 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_minusY_after_lift_sep4 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_minusY_after_lift_sep5 o h hh hs L hL s lam hsh hlam t ht c hc
  · exact bridgeYZ_minusY_after_lift_sep6 o h hh hs L hL s lam hsh hlam t ht c hc


theorem bridgeYZW_extract_Y (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeYZW o h hh hs L hL s lam hsh hlam) (bridgeYZY o h hh hs L hL s lam hsh hlam) (xyz 0 t 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [bridgeYZY, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem bridgeYZW_extract_Z (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeYZW o h hh hs L hL s lam hsh hlam) (bridgeYZZ o h hh hs L hL s lam hsh hlam) (xyz 0 t 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [bridgeYZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

end Full

#print axioms Full.bridgeYZW_extract_Z

end Gadgets
end Conj1

