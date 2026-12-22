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

private theorem bridgeXZX_bridgeXZZ_window_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZX_bridgeXZZ_window_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (h) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZX_bridgeXZZ_window_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (0) (11*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZX_bridgeXZZ_window_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (0) (11*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZX_bridgeXZZ_window_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (1/2) (1) (-1/10) (-h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZX_bridgeXZZ_window_sep5 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (10*h) (11*h) (-5*h) (-2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZX_bridgeXZZ_window_sep6 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (10*h) (3/5) (-5*h) (-4*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZX_bridgeXZZ_window_sep7 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (10*h) (39*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

theorem bridgeXZX_bridgeXZZ_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (bridgeXZX o h hh hs L hL) (bridgeXZZ o h hh hs L hL) .posY h := by
  constructor
  · intro t ht hbound
    apply not_hits_of_boxSeparated
    intro b hb c hc
    simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact bridgeXZX_bridgeXZZ_window_sep0 o h hh hs L hL t ht hbound c hc
    · exact bridgeXZX_bridgeXZZ_window_sep1 o h hh hs L hL t ht hbound c hc
    · exact bridgeXZX_bridgeXZZ_window_sep2 o h hh hs L hL t ht hbound c hc
    · exact bridgeXZX_bridgeXZZ_window_sep3 o h hh hs L hL t ht hbound c hc
    · exact bridgeXZX_bridgeXZZ_window_sep4 o h hh hs L hL t ht hbound c hc
    · exact bridgeXZX_bridgeXZZ_window_sep5 o h hh hs L hL t ht hbound c hc
    · exact bridgeXZX_bridgeXZZ_window_sep6 o h hh hs L hL t ht hbound c hc
    · exact bridgeXZX_bridgeXZZ_window_sep7 o h hh hs L hL t ht hbound c hc
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZX],
        rawBrick o (h) (2*h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZX],
        rawBrick o (-2*h) (-h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZX],
        rawBrick o (-5*h) (3*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (0) (11*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZX],
        rawBrick o (-5*h) (3*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (0) (11*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZX],
        rawBrick o (-5*h) (3*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem bridgeXZW_bridgeXZZ_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (bridgeXZW o h hh hs L hL) (bridgeXZZ o h hh hs L hL) .posX h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    all_goals
      simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      refine ⟨rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW],
        rawBrick o (-5*h) (-4*h) (0) (43*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW],
        rawBrick o (-5*h) (4*h) (41*h) (42*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW],
        rawBrick o (-5*h) (4*h) (38*h) (39*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-5*h) (6*h) (39*h) (41*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW],
        rawBrick o (-5*h) (-4*h) (0) (43*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW],
        rawBrick o (-5*h) (-4*h) (0) (43*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZZ], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

private theorem bridgeXZW_bridgeXZX_weak_posX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (5*h) (6*h) (39*h) (41*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posX_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posX_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_negX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (5*h) (6*h) (39*h) (41*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_negX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_negX_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_negX_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posY_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (5*h) (6*h) (39*h) (41*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posY_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posY_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posY_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (5*h) (6*h) (39*h) (41*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posZ_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_posZ_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_negZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (5*h) (6*h) (39*h) (41*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_negZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_negZ_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem bridgeXZW_bridgeXZX_weak_negZ_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ bridgeXZX o h hh hs L hL, BoxSeparated (rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

theorem bridgeXZW_bridgeXZX_weak (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    OneBlockedWindow (bridgeXZW o h hh hs L hL) (bridgeXZX o h hh hs L hL) .negY h := by
  constructor
  · intro d hd t ht hbound
    cases d
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact bridgeXZW_bridgeXZX_weak_posX_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posX_sep1 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posX_sep2 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posX_sep3 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact bridgeXZW_bridgeXZX_weak_negX_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_negX_sep1 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_negX_sep2 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_negX_sep3 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact bridgeXZW_bridgeXZX_weak_posY_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posY_sep1 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posY_sep2 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posY_sep3 o h hh hs L hL t ht hbound c hc
    · exact False.elim (hd rfl)
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact bridgeXZW_bridgeXZX_weak_posZ_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posZ_sep1 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posZ_sep2 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_posZ_sep3 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact bridgeXZW_bridgeXZX_weak_negZ_sep0 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_negZ_sep1 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_negZ_sep2 o h hh hs L hL t ht hbound c hc
      · exact bridgeXZW_bridgeXZX_weak_negZ_sep3 o h hh hs L hL t ht hbound c hc
  · intro t ht hth
    apply (hits_iff _ _ _).mpr
    refine ⟨rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW],
      rawBrick o (-h) (h) (10*h) (39*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZX], ?_⟩
    intro a
    cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
      Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem bridgeXZW_bridgeXZX_weak_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXZW o h hh hs L hL)
    (hq : q.boxes = bridgeXZX o h hh hs L hL) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (10*h) (39*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith))
    (by simp [hq, bridgeXZX]) (by simp [hp, bridgeXZW]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeXZX_bridgeXZZ_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXZX o h hh hs L hL)
    (hq : q.boxes = bridgeXZZ o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (2*h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, bridgeXZX]) (by simp [hq, bridgeXZZ]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeXZW_bridgeXZZ_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXZW o h hh hs L hL)
    (hq : q.boxes = bridgeXZZ o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-5*h) (4*h) (41*h) (42*h) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, bridgeXZW]) (by simp [hq, bridgeXZZ]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem bridgeXZW_forward (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (bridgeXZW o h hh hs L hL), ∀ t : ℝ, 0 ≤ t →
      x .x + t ≤ o .x + 6*h → x + Dir.posX.displacement t ∈
        Solid (bridgeXZW o h hh hs L hL) := by
  rintro x ⟨b, hb, hx⟩ t ht hcap
  simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (5*h) (6*h) (39*h) (41*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (-5*h) (6*h) (39*h) (41*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [bridgeXZW], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith

theorem bridgeXZX_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (bridgeXZX o h hh hs L hL), x .x < o .x + 6*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hxx := hx Axis.x
    norm_num [rawBrick, xyz] at hxx <;> linarith

theorem bridgeXZZ_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (bridgeXZZ o h hh hs L hL), x .x < o .x + 6*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hxx := hx Axis.x
    norm_num [rawBrick, xyz] at hxx <;> linarith

theorem bridgeXZW_bridgeXZX_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXZW o h hh hs L hL)
    (hq : q.boxes = bridgeXZX o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 6*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using
      bridgeXZW_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using
      bridgeXZX_before_front o h hh hs L hL

theorem bridgeXZW_bridgeXZZ_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = bridgeXZW o h hh hs L hL)
    (hq : q.boxes = bridgeXZZ o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 6*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using
      bridgeXZW_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using
      bridgeXZZ_before_front o h hh hs L hL

theorem bridgeXZ_short (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*h) :
    ¬ Hits (bridgeXZX o h hh hs L hL) (bridgeXZZ o h hh hs L hL) (xyz 0 t 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

private theorem bridgeXZ_exit_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXZ_exit_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (h) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXZ_exit_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (0) (11*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXZ_exit_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (0) (11*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXZ_exit_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (1/2) (1) (-1/10) (-h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXZ_exit_sep5 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (10*h) (11*h) (-5*h) (-2*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXZ_exit_sep6 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (10*h) (3/5) (-5*h) (-4*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

private theorem bridgeXZ_exit_sep7 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ∀ c ∈ bridgeXZZ o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (10*h) (39*h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (xyz t (12*h) 0) := by
  intro c hc
  simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.x, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht]

theorem bridgeXZ_exit (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeXZX o h hh hs L hL) (bridgeXZZ o h hh hs L hL) (xyz t (12*h) 0) := by
  apply not_hits_of_boxSeparated
  intro b hb c hc
  simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bridgeXZ_exit_sep0 o h hh hs L hL t ht c hc
  · exact bridgeXZ_exit_sep1 o h hh hs L hL t ht c hc
  · exact bridgeXZ_exit_sep2 o h hh hs L hL t ht c hc
  · exact bridgeXZ_exit_sep3 o h hh hs L hL t ht c hc
  · exact bridgeXZ_exit_sep4 o h hh hs L hL t ht c hc
  · exact bridgeXZ_exit_sep5 o h hh hs L hL t ht c hc
  · exact bridgeXZ_exit_sep6 o h hh hs L hL t ht c hc
  · exact bridgeXZ_exit_sep7 o h hh hs L hL t ht c hc


theorem bridgeXZW_extract_X (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeXZW o h hh hs L hL) (bridgeXZX o h hh hs L hL) (xyz t 0 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  all_goals
    simp only [bridgeXZX, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem bridgeXZW_extract_Z (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (bridgeXZW o h hh hs L hL) (bridgeXZZ o h hh hs L hL) (xyz t 0 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  all_goals
    simp only [bridgeXZZ, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

end Full

#print axioms Full.bridgeXZW_extract_Z

end Gadgets
end Conj1

