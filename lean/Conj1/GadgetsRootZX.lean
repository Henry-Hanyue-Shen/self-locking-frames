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

theorem capSlot_stdHost_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (capSlot o h hh hs L hL) (stdHost o h hh hs L hL) .posZ h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [capSlot, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (h) (2*h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (22*h) (23*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (20*h) (23*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

private theorem finiteSlot_stdHost_window_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ stdHost o h hh hs L hL, BoxSeparated (rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.z, Or.inr ?_⟩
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
  · refine ⟨Axis.y, Or.inl ?_⟩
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
  · refine ⟨Axis.y, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem finiteSlot_stdHost_window_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ stdHost o h hh hs L hL, BoxSeparated (rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem finiteSlot_stdHost_window_sep2 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ stdHost o h hh hs L hL, BoxSeparated (rawBrick o (h) (2*h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem finiteSlot_stdHost_window_sep3 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ stdHost o h hh hs L hL, BoxSeparated (rawBrick o (-19/20) (-2*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem finiteSlot_stdHost_window_sep4 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ stdHost o h hh hs L hL, BoxSeparated (rawBrick o (-1) (-9/10) (-1/10) (1/10) (-h) (h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

theorem finiteSlot_stdHost_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (finiteSlot o h hh hs L hL) (stdHost o h hh hs L hL) .posZ h := by
  constructor
  · intro t ht hbound
    apply not_hits_of_boxSeparated
    intro b hb c hc
    simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact finiteSlot_stdHost_window_sep0 o h hh hs L hL t ht hbound c hc
    · exact finiteSlot_stdHost_window_sep1 o h hh hs L hL t ht hbound c hc
    · exact finiteSlot_stdHost_window_sep2 o h hh hs L hL t ht hbound c hc
    · exact finiteSlot_stdHost_window_sep3 o h hh hs L hL t ht hbound c hc
    · exact finiteSlot_stdHost_window_sep4 o h hh hs L hL t ht hbound c hc
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (h) (2*h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (22*h) (23*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (20*h) (23*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem stdWedge_stdHost_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (stdWedge o h hh hs L hL) (stdHost o h hh hs L hL) .posX h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      refine ⟨rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge],
        rawBrick o (-h) (h) (29*h) (30*h) (-2*h) (4*h) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge],
        rawBrick o (-h) (h) (32*h) (33*h) (0) (4*h) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge],
        rawBrick o (-h) (h) (29*h) (30*h) (-2*h) (4*h) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge],
        rawBrick o (-h) (h) (29*h) (33*h) (3*h) (4*h) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge],
        rawBrick o (-h) (h) (29*h) (33*h) (0) (h) (by linarith) (by linarith) (by linarith), by simp [stdHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem stdWedge_capSlot_weak (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    OneBlockedWindow (stdWedge o h hh hs L hL) (capSlot o h hh hs L hL) .negZ h := by
  constructor
  · intro d hd t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [capSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      cases d <;> try { exact False.elim (hd rfl) }
      all_goals
        simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
          (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith
  · intro t ht hth
    apply (hits_iff _ _ _).mpr
    refine ⟨rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge],
      rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot], ?_⟩
    intro a
    cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
      Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem stdWedge_capSlot_weak_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = stdWedge o h hh hs L hL)
    (hq : q.boxes = capSlot o h hh hs L hL) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply faceContact_of_boxes
    (b := rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith))
    (by simp [hq, capSlot]) (by simp [hp, stdWedge]) .z
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

private theorem stdWedge_finiteSlot_weak_posX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_posX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posX.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_negX_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.y, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inl ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_negX_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.negX.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_posY_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_posY_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posY.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_negY_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.negY.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_negY_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.negY.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_posZ_sep0 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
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
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

private theorem stdWedge_finiteSlot_weak_posZ_sep1 (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (hbound : t ≤ h) :
    ∀ c ∈ finiteSlot o h hh hs L hL, BoxSeparated (rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) c (Dir.posZ.displacement t) := by
  intro c hc
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.z, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]
  · refine ⟨Axis.x, Or.inr ?_⟩
    norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      linarith only [hh, hs, hL, ht, hbound]

theorem stdWedge_finiteSlot_weak (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    OneBlockedWindow (stdWedge o h hh hs L hL) (finiteSlot o h hh hs L hL) .negZ h := by
  constructor
  · intro d hd t ht hbound
    cases d
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact stdWedge_finiteSlot_weak_posX_sep0 o h hh hs L hL t ht hbound c hc
      · exact stdWedge_finiteSlot_weak_posX_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact stdWedge_finiteSlot_weak_negX_sep0 o h hh hs L hL t ht hbound c hc
      · exact stdWedge_finiteSlot_weak_negX_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact stdWedge_finiteSlot_weak_posY_sep0 o h hh hs L hL t ht hbound c hc
      · exact stdWedge_finiteSlot_weak_posY_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact stdWedge_finiteSlot_weak_negY_sep0 o h hh hs L hL t ht hbound c hc
      · exact stdWedge_finiteSlot_weak_negY_sep1 o h hh hs L hL t ht hbound c hc
    ·
      apply not_hits_of_boxSeparated
      intro b hb c hc
      simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact stdWedge_finiteSlot_weak_posZ_sep0 o h hh hs L hL t ht hbound c hc
      · exact stdWedge_finiteSlot_weak_posZ_sep1 o h hh hs L hL t ht hbound c hc
    · exact False.elim (hd rfl)
  · intro t ht hth
    apply (hits_iff _ _ _).mpr
    refine ⟨rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge],
      rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot], ?_⟩
    intro a
    cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
      Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem stdWedge_finiteSlot_weak_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = stdWedge o h hh hs L hL)
    (hq : q.boxes = finiteSlot o h hh hs L hL) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply faceContact_of_boxes
    (b := rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith))
    (by simp [hq, finiteSlot]) (by simp [hp, stdWedge]) .z
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem capSlot_stdHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = capSlot o h hh hs L hL)
    (hq : q.boxes = stdHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith))
    (by simp [hp, capSlot]) (by simp [hq, stdHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem finiteSlot_stdHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = finiteSlot o h hh hs L hL)
    (hq : q.boxes = stdHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith))
    (by simp [hp, finiteSlot]) (by simp [hq, stdHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem stdWedge_stdHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = stdWedge o h hh hs L hL)
    (hq : q.boxes = stdHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (32*h) (33*h) (0) (4*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, stdWedge]) (by simp [hq, stdHost]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem stdWedge_forward (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (stdWedge o h hh hs L hL), ∀ t : ℝ, 0 ≤ t →
      x .x + t ≤ o .x + 8*h → x + Dir.posX.displacement t ∈
        Solid (stdWedge o h hh hs L hL) := by
  rintro x ⟨b, hb, hx⟩ t ht hcap
  simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    by_cases hn : x .x + t ≤ o .x + h
    · refine ⟨rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
    · refine ⟨rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [stdWedge], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith

theorem stdHost_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (stdHost o h hh hs L hL), x .x < o .x + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hxx := hx Axis.x
    norm_num [rawBrick, xyz] at hxx <;> linarith

theorem capSlot_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (capSlot o h hh hs L hL), x .x < o .x + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [capSlot, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  all_goals
    have hxx := hx Axis.x
    norm_num [rawBrick, xyz] at hxx <;> linarith

theorem finiteSlot_before_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (finiteSlot o h hh hs L hL), x .x < o .x + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl
  all_goals
    have hxx := hx Axis.x
    norm_num [rawBrick, xyz] at hxx <;> linarith

theorem stdWedge_stdHost_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = stdWedge o h hh hs L hL)
    (hq : q.boxes = stdHost o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using
      stdWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using
      stdHost_before_front o h hh hs L hL

theorem stdWedge_capSlot_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = stdWedge o h hh hs L hL)
    (hq : q.boxes = capSlot o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using
      stdWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using
      capSlot_before_front o h hh hs L hL

theorem stdWedge_finiteSlot_front (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = stdWedge o h hh hs L hL)
    (hq : q.boxes = finiteSlot o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using
      stdWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using
      finiteSlot_before_front o h hh hs L hL

theorem stdWedge_extract_host (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (stdWedge o h hh hs L hL) (stdHost o h hh hs L hL) (xyz t 0 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [stdHost, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem stdWedge_extract_root (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (stdWedge o h hh hs L hL) (capSlot o h hh hs L hL) (xyz t 0 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [capSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem stdWedge_extract_finite_root (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (stdWedge o h hh hs L hL) (finiteSlot o h hh hs L hL) (xyz t 0 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

end Full

#print axioms Full.stdWedge_extract_finite_root

end Gadgets
end Conj1

