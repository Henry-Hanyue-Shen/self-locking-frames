import Mathlib
import Conj1.GadgetsBoxes
import Conj1.GadgetsProfileTools

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

namespace Full

noncomputable def reflectedLapRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .z) (-(11*h)) (-(10*h)) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-(11*h)) (-(h)) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-(11*h)) (-(0)) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-(11*h)) (-(0)) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-(3/5)) (-(10*h)) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-(1)) (-(1/2)) (-1/10) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem reflectedLap_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (reflectedLapRects o h hh hs L hL))) ∧
      closure (interior (profileSet (reflectedLapRects o h hh hs L hL))) = profileSet (reflectedLapRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .z) (-(11*h)) (-(10*h)) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .z) (-(11*h)) (-(h)) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .z) (-(11*h)) (-(0)) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .z) (-(11*h)) (-(0)) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .x) (o .z) (-(3/5)) (-(10*h)) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .x) (o .z) (-(1)) (-(1/2)) (-1/10) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  have ho1 : RectOverlap r0 r1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q1 := appendRect q0 r1 r0 hm1 ho1
  have hq1 : q1.rectangles = [r0, r1] := by
    simpa only [hq0, List.cons_append, List.nil_append] using
      (appendRect_rectangles q0 r1 r0 hm1 ho1)
  have hm2 : r0 ∈ q1.rectangles := by
    rw [hq1]
    simp
  have ho2 : RectOverlap r0 r2 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r2, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q2 := appendRect q1 r2 r0 hm2 ho2
  have hq2 : q2.rectangles = [r0, r1, r2] := by
    simpa only [hq1, List.cons_append, List.nil_append] using
      (appendRect_rectangles q1 r2 r0 hm2 ho2)
  have hm3 : r0 ∈ q2.rectangles := by
    rw [hq2]
    simp
  have ho3 : RectOverlap r0 r3 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r3, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q3 := appendRect q2 r3 r0 hm3 ho3
  have hq3 : q3.rectangles = [r0, r1, r2, r3] := by
    simpa only [hq2, List.cons_append, List.nil_append] using
      (appendRect_rectangles q2 r3 r0 hm3 ho3)
  have hm4 : r0 ∈ q3.rectangles := by
    rw [hq3]
    simp
  have ho4 : RectOverlap r0 r4 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q4 := appendRect q3 r4 r0 hm4 ho4
  have hq4 : q4.rectangles = [r0, r1, r2, r3, r4] := by
    simpa only [hq3, List.cons_append, List.nil_append] using
      (appendRect_rectangles q3 r4 r0 hm4 ho4)
  have hm5 : r4 ∈ q4.rectangles := by
    rw [hq4]
    simp
  have ho5 : RectOverlap r4 r5 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r4, r5, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q5 := appendRect q4 r5 r4 hm5 ho5
  have hq5 : q5.rectangles = [r0, r1, r2, r3, r4, r5] := by
    simpa only [hq4, List.cons_append, List.nil_append] using
      (appendRect_rectangles q4 r5 r4 hm5 ho5)
  have he : profileSet (reflectedLapRects o h hh hs L hL) = q5.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5] = profileSet q5.rectangles
    rw [hq5]
  constructor
  · rw [he]
    exact q5.connected_interior
  · rw [he]
    exact q5.regular

noncomputable def reflectedLapProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := reflectedLapRects o h hh hs L hL
  connected_interior := (reflectedLap_profile_laws o h hh hs L hL).1
  regular := (reflectedLap_profile_laws o h hh hs L hL).2

@[simp] theorem reflectedLapProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (reflectedLapProfile o h hh hs L hL).rectangles = reflectedLapRects o h hh hs L hL := rfl

noncomputable def reflectedLapPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .y
  support := o .y
  halfThickness := h
  thickness_pos := hh
  profile := reflectedLapProfile o h hh hs L hL

@[simp] theorem reflectedLapPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (reflectedLapPlate o h hh hs L hL).boxes = reflectedLap o h hh hs L hL := by
  simp only [Plate.boxes, reflectedLapPlate, reflectedLapProfile_rectangles, reflectedLapRects,
    reflectedLap, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def reflectedCapRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (-(h)) (-(0)) (L) (-4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-(h)) (-(0)) (-5*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-(11*h)) (-(0)) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-(11*h)) (-(0)) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem reflectedCap_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (reflectedCapRects o h hh hs L hL))) ∧
      closure (interior (profileSet (reflectedCapRects o h hh hs L hL))) = profileSet (reflectedCapRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (-(h)) (-(0)) (L) (-4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (-(h)) (-(0)) (-5*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .y) (-(11*h)) (-(0)) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .y) (-(11*h)) (-(0)) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  have ho1 : RectOverlap r0 r1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q1 := appendRect q0 r1 r0 hm1 ho1
  have hq1 : q1.rectangles = [r0, r1] := by
    simpa only [hq0, List.cons_append, List.nil_append] using
      (appendRect_rectangles q0 r1 r0 hm1 ho1)
  have hm2 : r1 ∈ q1.rectangles := by
    rw [hq1]
    simp
  have ho2 : RectOverlap r1 r2 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r1, r2, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q2 := appendRect q1 r2 r1 hm2 ho2
  have hq2 : q2.rectangles = [r0, r1, r2] := by
    simpa only [hq1, List.cons_append, List.nil_append] using
      (appendRect_rectangles q1 r2 r1 hm2 ho2)
  have hm3 : r1 ∈ q2.rectangles := by
    rw [hq2]
    simp
  have ho3 : RectOverlap r1 r3 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r1, r3, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q3 := appendRect q2 r3 r1 hm3 ho3
  have hq3 : q3.rectangles = [r0, r1, r2, r3] := by
    simpa only [hq2, List.cons_append, List.nil_append] using
      (appendRect_rectangles q2 r3 r1 hm3 ho3)
  have he : profileSet (reflectedCapRects o h hh hs L hL) = q3.carrier := by
    change profileSet [r0, r1, r2, r3] = profileSet q3.rectangles
    rw [hq3]
  constructor
  · rw [he]
    exact q3.connected_interior
  · rw [he]
    exact q3.regular

noncomputable def reflectedCapProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := reflectedCapRects o h hh hs L hL
  connected_interior := (reflectedCap_profile_laws o h hh hs L hL).1
  regular := (reflectedCap_profile_laws o h hh hs L hL).2

@[simp] theorem reflectedCapProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (reflectedCapProfile o h hh hs L hL).rectangles = reflectedCapRects o h hh hs L hL := rfl

noncomputable def reflectedCapPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := reflectedCapProfile o h hh hs L hL

@[simp] theorem reflectedCapPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (reflectedCapPlate o h hh hs L hL).boxes = reflectedCap o h hh hs L hL := by
  simp only [Plate.boxes, reflectedCapPlate, reflectedCapProfile_rectangles, reflectedCapRects,
    reflectedCap, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.reflectedLapProfile
#print axioms Full.reflectedCapProfile

end Gadgets
end Conj1

