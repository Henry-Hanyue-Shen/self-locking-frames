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

theorem negativeT_negative_ray (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (negativeT o h hh hs L hL) (negativeTHost o h hh hs L hL) (xyz (-t) 0 0) := by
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
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem halfLap_short (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*h) :
    ¬ Hits (halfLap o h hh hs L hL) (halfLapCap o h hh hs L hL) (xyz 0 t 0) := by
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
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem halfLap_exit (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (halfLap o h hh hs L hL) (halfLapCap o h hh hs L hL) (xyz t (12*h) 0) := by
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
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem lowLeftCap_negative_ray (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (lowLeftCap o h hh hs L hL) (lowLeftLap o h hh hs L hL) (xyz (-t) 0 0) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [lowLeftCap, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  all_goals
    simp only [lowLeftLap, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem lowLeftCap_lift (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (lowLeftCap o h hh hs L hL) (lowLeftLap o h hh hs L hL) (xyz (-12*h) 0 t) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [lowLeftCap, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  all_goals
    simp only [lowLeftLap, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem lowLeftCap_minusY_after_lift (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t)  :
    ¬ Hits (lowLeftCap o h hh hs L hL) (lowLeftLap o h hh hs L hL) (xyz (-12*h) (-t) (5*h)) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [lowLeftCap, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  all_goals
    simp only [lowLeftLap, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
    (norm_num [rawBrick, xyz] at hx <;> norm_num [rawBrick, xyz] at hy <;> norm_num [rawBrick, xyz] at hz) <;> linarith

theorem reflectedLap_extract (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Hits (reflectedLap o h hh hs L hL) (reflectedCap o h hh hs L hL) (Dir.negX.displacement t) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [reflectedLap, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [reflectedCap, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
      norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
      norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;> linarith

end Full

#print axioms Full.reflectedLap_extract

end Gadgets
end Conj1

