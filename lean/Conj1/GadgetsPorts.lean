import Mathlib
import Conj1.GadgetsBoxes
import Conj1.GadgetsPortPaths

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

namespace Full

theorem positiveT_positiveTHost_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (positiveT o h hh hs L hL) (positiveTHost o h hh hs L hL) .posX h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [positiveT, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [positiveTHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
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
      refine ⟨rawBrick o (h) (5*h) (-2*h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveT],
        rawBrick o (-h) (h) (-2*h) (-h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [positiveTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (3/5) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveT],
        rawBrick o (-h) (h) (h) (2*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [positiveTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (3/5) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveT],
        rawBrick o (-h) (h) (-2*h) (-h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [positiveTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (3/5) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveT],
        rawBrick o (-h) (h) (-2*h) (2*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [positiveTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (3/5) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveT],
        rawBrick o (-h) (h) (-2*h) (2*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [positiveTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem negativeT_negativeTHost_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (negativeT o h hh hs L hL) (negativeTHost o h hh hs L hL) .negX h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [negativeT, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [negativeTHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-5*h) (-h) (-2*h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeT],
        rawBrick o (-h) (h) (-2*h) (-h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeT],
        rawBrick o (-h) (h) (h) (2*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeT],
        rawBrick o (-h) (h) (-2*h) (-h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeT],
        rawBrick o (-h) (h) (-2*h) (2*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeT],
        rawBrick o (-h) (h) (-2*h) (2*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem halfLap_halfLapCap_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (halfLap o h hh hs L hL) (halfLapCap o h hh hs L hL) .posY h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [halfLap, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [halfLapCap, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [halfLap],
        rawBrick o (h) (2*h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [halfLapCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [halfLap],
        rawBrick o (-2*h) (-h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [halfLapCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [halfLap],
        rawBrick o (-5*h) (3*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [halfLapCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (0) (11*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [halfLap],
        rawBrick o (-5*h) (3*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [halfLapCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (0) (11*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [halfLap],
        rawBrick o (-5*h) (3*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [halfLapCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem lowLeftLap_lowLeftCap_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (lowLeftLap o h hh hs L hL) (lowLeftCap o h hh hs L hL) .posX h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [lowLeftLap, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [lowLeftCap, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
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
      refine ⟨rawBrick o (h) (11*h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [lowLeftLap],
        rawBrick o (0) (h) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [lowLeftCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (10*h) (11*h) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [lowLeftLap],
        rawBrick o (0) (11*h) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [lowLeftCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (10*h) (11*h) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [lowLeftLap],
        rawBrick o (0) (11*h) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [lowLeftCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (0) (11*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [lowLeftLap],
        rawBrick o (0) (h) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [lowLeftCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (0) (11*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [lowLeftLap],
        rawBrick o (0) (h) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [lowLeftCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem capSlot_slotHost_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (capSlot o h hh hs L hL) (slotHost o h hh hs L hL) .posZ h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [capSlot, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [slotHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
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
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (h) (2*h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (22*h) (23*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [capSlot],
        rawBrick o (-h) (h) (20*h) (23*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem finiteSlot_slotHost_window (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    WindowCore (finiteSlot o h hh hs L hL) (slotHost o h hh hs L hL) .posZ h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [finiteSlot, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [slotHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign, max_lt_iff, lt_min_iff] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (h) (2*h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (22*h) (23*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [finiteSlot],
        rawBrick o (-h) (h) (20*h) (23*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [slotHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis,
        Dir.sign, max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem positiveT_positiveTHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = positiveT o h hh hs L hL)
    (hq : q.boxes = positiveTHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (3/5) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (h) (2*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, positiveT]) (by simp [hq, positiveTHost]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem negativeT_negativeTHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = negativeT o h hh hs L hL)
    (hq : q.boxes = negativeTHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-5*h) (-h) (-2*h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (-2*h) (-h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, negativeT]) (by simp [hq, negativeTHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem halfLap_halfLapCap_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = halfLap o h hh hs L hL)
    (hq : q.boxes = halfLapCap o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (2*h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, halfLap]) (by simp [hq, halfLapCap]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem lowLeftLap_lowLeftCap_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = lowLeftLap o h hh hs L hL)
    (hq : q.boxes = lowLeftCap o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (10*h) (11*h) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (0) (11*h) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, lowLeftLap]) (by simp [hq, lowLeftCap]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem capSlot_slotHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = capSlot o h hh hs L hL)
    (hq : q.boxes = slotHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith))
    (by simp [hp, capSlot]) (by simp [hq, slotHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem finiteSlot_slotHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = finiteSlot o h hh hs L hL)
    (hq : q.boxes = slotHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith))
    (by simp [hp, finiteSlot]) (by simp [hq, slotHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem reflectedLap_reflectedCap_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (reflectedLap o h hh hs L hL) (reflectedCap o h hh hs L hL) .negX h := by
  constructor
  · intro t ht _
    exact reflectedLap_extract o h hh hs L hL t ht
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-(11*h)) (-(h)) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [reflectedLap],
        rawBrick o (-(h)) (-(0)) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [reflectedCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-(11*h)) (-(10*h)) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [reflectedLap],
        rawBrick o (-(11*h)) (-(0)) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [reflectedCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-(11*h)) (-(10*h)) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith), by simp [reflectedLap],
        rawBrick o (-(11*h)) (-(0)) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [reflectedCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-(11*h)) (-(0)) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [reflectedLap],
        rawBrick o (-(h)) (-(0)) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [reflectedCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-(11*h)) (-(0)) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [reflectedLap],
        rawBrick o (-(h)) (-(0)) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [reflectedCap], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem reflectedLap_reflectedCap_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = reflectedLap o h hh hs L hL) (hq : q.boxes = reflectedCap o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-(11*h)) (-(h)) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-(h)) (-(0)) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, reflectedLap]) (by simp [hq, reflectedCap]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem positiveXYSender_positiveXYHost_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (positiveXYSender o h hh hs L hL) (positiveXYHost o h hh hs L hL) .posY h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [positiveXYSender, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [positiveXYHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveXYSender],
        rawBrick o (h) (2*h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [positiveXYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveXYSender],
        rawBrick o (-2*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [positiveXYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (5*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [positiveXYSender],
        rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [positiveXYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveXYSender],
        rawBrick o (-2*h) (2*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [positiveXYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [positiveXYSender],
        rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [positiveXYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem positiveXYSender_positiveXYHost_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = positiveXYSender o h hh hs L hL) (hq : q.boxes = positiveXYHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-2*h) (2*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, positiveXYSender]) (by simp [hq, positiveXYHost]) .z
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem negativeXYSender_negativeTHost_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (negativeXYSender o h hh hs L hL) (negativeTHost o h hh hs L hL) .negX h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [negativeXYSender, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [negativeTHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-5*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [negativeXYSender],
        rawBrick o (-h) (h) (-2*h) (2*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeXYSender],
        rawBrick o (-h) (h) (h) (2*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeXYSender],
        rawBrick o (-h) (h) (-2*h) (-h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeXYSender],
        rawBrick o (-h) (h) (-2*h) (2*h) (h) (2*h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [negativeXYSender],
        rawBrick o (-h) (h) (-2*h) (2*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [negativeTHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem negativeXYSender_negativeTHost_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = negativeXYSender o h hh hs L hL) (hq : q.boxes = negativeTHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-5*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (-2*h) (2*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, negativeXYSender]) (by simp [hq, negativeTHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

end Full

#print axioms Full.negativeXYSender_negativeTHost_face

end Gadgets
end Conj1

