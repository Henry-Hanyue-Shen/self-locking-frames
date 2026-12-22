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

private theorem rootYZRoot_rootYZHost_window_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZHost o h hh hs L hL, BoxSeparated (rawBrick o (21*h) (22*h) (-h) (h) (-3*h) (6*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [rootYZHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZRoot_rootYZHost_window_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZHost o h hh hs L hL, BoxSeparated (rawBrick o (20*h) (23*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [rootYZHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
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
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZRoot_rootYZHost_window_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZHost o h hh hs L hL, BoxSeparated (rawBrick o (20*h) (23*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [rootYZHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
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
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZRoot_rootYZHost_window_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZHost o h hh hs L hL, BoxSeparated (rawBrick o (21*h) (22*h) (-h) (h) (-19/20) (-2*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [rootYZHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZRoot_rootYZHost_window_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZHost o h hh hs L hL, BoxSeparated (rawBrick o (-1/10) (1/10) (-h) (h) (-1) (-9/10) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [rootYZHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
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
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

theorem rootYZRoot_rootYZHost_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (rootYZRoot o h hh hs L hL) (rootYZHost o h hh hs L hL) .posY h := by
  constructor
  · intro t ht hbound
    apply not_hits_of_boxSeparated
    intro b hb c hc
    simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact rootYZRoot_rootYZHost_window_sep0 o h hh hs L hL t ht hbound c hc
    · exact rootYZRoot_rootYZHost_window_sep1 o h hh hs L hL t ht hbound c hc
    · exact rootYZRoot_rootYZHost_window_sep2 o h hh hs L hL t ht hbound c hc
    · exact rootYZRoot_rootYZHost_window_sep3 o h hh hs L hL t ht hbound c hc
    · exact rootYZRoot_rootYZHost_window_sep4 o h hh hs L hL t ht hbound c hc
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (21*h) (22*h) (-h) (h) (-3*h) (6*h) (by linarith) (by linarith) (by linarith), by simp [rootYZRoot],
        rawBrick o (22*h) (23*h) (-h) (0) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (21*h) (22*h) (-h) (h) (-3*h) (6*h) (by linarith) (by linarith) (by linarith), by simp [rootYZRoot],
        rawBrick o (20*h) (21*h) (-h) (0) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (21*h) (22*h) (-h) (h) (-3*h) (6*h) (by linarith) (by linarith) (by linarith), by simp [rootYZRoot],
        rawBrick o (20*h) (23*h) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (20*h) (23*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [rootYZRoot],
        rawBrick o (20*h) (21*h) (-h) (0) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (20*h) (23*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [rootYZRoot],
        rawBrick o (20*h) (21*h) (-h) (0) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem rootYZWedge_rootYZHost_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (rootYZWedge o h hh hs L hL) (rootYZHost o h hh hs L hL) .posZ h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [rootYZHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge],
        rawBrick o (32*h) (33*h) (0) (4*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge],
        rawBrick o (29*h) (30*h) (-2*h) (4*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge],
        rawBrick o (29*h) (33*h) (3*h) (4*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge],
        rawBrick o (29*h) (33*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge],
        rawBrick o (29*h) (30*h) (-2*h) (4*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

private theorem rootYZWedge_rootYZRoot_weak_posX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_posX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_negX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_negX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_posY_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_posY_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_posZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_posZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_negZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem rootYZWedge_rootYZRoot_weak_negZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ rootYZRoot o h hh hs L hL, BoxSeparated (rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith)) c (Dir.negZ.displacement t) := by
  intro c hc
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

theorem rootYZWedge_rootYZRoot_weak (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    OneBlockedWindow (rootYZWedge o h hh hs L hL) (rootYZRoot o h hh hs L hL) .negY h := by
  constructor
  · intro d hd t ht hbound
    cases d
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact rootYZWedge_rootYZRoot_weak_posX_sep0 o h hh hs L hL t ht hbound c hc
      · exact rootYZWedge_rootYZRoot_weak_posX_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact rootYZWedge_rootYZRoot_weak_negX_sep0 o h hh hs L hL t ht hbound c hc
      · exact rootYZWedge_rootYZRoot_weak_negX_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact rootYZWedge_rootYZRoot_weak_posY_sep0 o h hh hs L hL t ht hbound c hc
      · exact rootYZWedge_rootYZRoot_weak_posY_sep1 o h hh hs L hL t ht hbound c hc
    · exact False.elim (hd rfl)
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact rootYZWedge_rootYZRoot_weak_posZ_sep0 o h hh hs L hL t ht hbound c hc
      · exact rootYZWedge_rootYZRoot_weak_posZ_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact rootYZWedge_rootYZRoot_weak_negZ_sep0 o h hh hs L hL t ht hbound c hc
      · exact rootYZWedge_rootYZRoot_weak_negZ_sep1 o h hh hs L hL t ht hbound c hc
  · intro t ht hth
    apply (hits_iff _ _ _).mpr
    refine ⟨rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge],
      rawBrick o (21*h) (22*h) (-h) (h) (-3*h) (6*h) (by linarith) (by linarith) (by linarith), by simp [rootYZRoot], ?_⟩
    intro a
    cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      (repeat' constructor) <;> linarith

theorem rootYZWedge_extract_rootYZHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Hits (rootYZWedge o h hh hs L hL) (rootYZHost o h hh hs L hL) (Dir.posZ.displacement t) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [rootYZHost, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith

theorem rootYZHost_before_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootYZHost o h hh hs L hL), x .z < o .z + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [rootYZHost, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hh' := hx Axis.z
    norm_num [rawBrick, xyz] at hh' <;> linarith

theorem rootYZWedge_extract_rootYZRoot (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Hits (rootYZWedge o h hh hs L hL) (rootYZRoot o h hh hs L hL) (Dir.posZ.displacement t) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith

theorem rootYZRoot_before_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootYZRoot o h hh hs L hL), x .z < o .z + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [rootYZRoot, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  all_goals
    have hh' := hx Axis.z
    norm_num [rawBrick, xyz] at hh' <;> linarith

theorem rootYZWedge_forward (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootYZWedge o h hh hs L hL), ∀ t : ℝ, 0 ≤ t →
      x .z + t ≤ o .z + 8*h → x + Dir.posZ.displacement t ∈ Solid (rootYZWedge o h hh hs L hL) := by
  rintro x ⟨b, hb, hx⟩ t ht hcap
  simp only [rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    by_cases hn : x .z + t ≤ o .z + h
    · refine ⟨rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
    · refine ⟨rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith), by simp [rootYZWedge], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith

theorem rootYZWedge_rootYZHost_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYZWedge o h hh hs L hL) (hq : q.boxes = rootYZHost o h hh hs L hL) :
    Disjoint (FrontRegion p .posZ) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posZ (o .z + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using rootYZWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using rootYZHost_before_front o h hh hs L hL

theorem rootYZWedge_rootYZRoot_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYZWedge o h hh hs L hL) (hq : q.boxes = rootYZRoot o h hh hs L hL) :
    Disjoint (FrontRegion p .posZ) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posZ (o .z + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using rootYZWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using rootYZRoot_before_front o h hh hs L hL

theorem rootYZRoot_rootYZHost_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYZRoot o h hh hs L hL) (hq : q.boxes = rootYZHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (21*h) (22*h) (-h) (h) (-3*h) (6*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (22*h) (23*h) (-h) (0) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, rootYZRoot]) (by simp [hq, rootYZHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem rootYZWedge_rootYZHost_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYZWedge o h hh hs L hL) (hq : q.boxes = rootYZHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (32*h) (33*h) (0) (4*h) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, rootYZWedge]) (by simp [hq, rootYZHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem rootYZWedge_rootYZRoot_weak_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYZWedge o h hh hs L hL) (hq : q.boxes = rootYZRoot o h hh hs L hL) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply faceContact_of_boxes
    (b := rawBrick o (21*h) (22*h) (-h) (h) (-3*h) (6*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith))
    (by simp [hq, rootYZRoot]) (by simp [hp, rootYZWedge]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

end Full

#print axioms Full.rootYZWedge_rootYZRoot_weak_face

end Gadgets
end Conj1

