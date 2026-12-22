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

noncomputable def halfLapRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (10*h) (11*h) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (h) (11*h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (0) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (0) (11*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (10*h) (3/5) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (1/2) (1) (-1/10) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem halfLap_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (halfLapRects o h hh hs L hL))) ∧
      closure (interior (profileSet (halfLapRects o h hh hs L hL))) = profileSet (halfLapRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (10*h) (11*h) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (h) (11*h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (0) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .y) (o .z) (0) (11*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .y) (o .z) (10*h) (3/5) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .y) (o .z) (1/2) (1) (-1/10) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (halfLapRects o h hh hs L hL) = q5.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5] = profileSet q5.rectangles
    rw [hq5]
  constructor
  · rw [he]
    exact q5.connected_interior
  · rw [he]
    exact q5.regular

noncomputable def halfLapProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := halfLapRects o h hh hs L hL
  connected_interior := (halfLap_profile_laws o h hh hs L hL).1
  regular := (halfLap_profile_laws o h hh hs L hL).2

@[simp] theorem halfLapProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (halfLapProfile o h hh hs L hL).rectangles = halfLapRects o h hh hs L hL := rfl

noncomputable def halfLapPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := halfLapProfile o h hh hs L hL

@[simp] theorem halfLapPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (halfLapPlate o h hh hs L hL).boxes = halfLap o h hh hs L hL := by
  simp only [Plate.boxes, halfLapPlate, halfLapProfile_rectangles, halfLapRects,
    halfLap, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def halfLapCapRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (L) (-4*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-5*h) (3*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-2*h) (-h) (0) (11*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (h) (2*h) (0) (11*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem halfLapCap_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (halfLapCapRects o h hh hs L hL))) ∧
      closure (interior (profileSet (halfLapCapRects o h hh hs L hL))) = profileSet (halfLapCapRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (L) (-4*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (-5*h) (3*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .y) (-2*h) (-h) (0) (11*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .y) (h) (2*h) (0) (11*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (halfLapCapRects o h hh hs L hL) = q3.carrier := by
    change profileSet [r0, r1, r2, r3] = profileSet q3.rectangles
    rw [hq3]
  constructor
  · rw [he]
    exact q3.connected_interior
  · rw [he]
    exact q3.regular

noncomputable def halfLapCapProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := halfLapCapRects o h hh hs L hL
  connected_interior := (halfLapCap_profile_laws o h hh hs L hL).1
  regular := (halfLapCap_profile_laws o h hh hs L hL).2

@[simp] theorem halfLapCapProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (halfLapCapProfile o h hh hs L hL).rectangles = halfLapCapRects o h hh hs L hL := rfl

noncomputable def halfLapCapPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := halfLapCapProfile o h hh hs L hL

@[simp] theorem halfLapCapPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (halfLapCapPlate o h hh hs L hL).boxes = halfLapCap o h hh hs L hL := by
  simp only [Plate.boxes, halfLapCapPlate, halfLapCapProfile_rectangles, halfLapCapRects,
    halfLapCap, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def lowLeftLapRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .z) (10*h) (11*h) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (h) (11*h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (0) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (0) (11*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-3/5) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-1) (-1/2) (-1/10) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem lowLeftLap_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (lowLeftLapRects o h hh hs L hL))) ∧
      closure (interior (profileSet (lowLeftLapRects o h hh hs L hL))) = profileSet (lowLeftLapRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .z) (10*h) (11*h) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .z) (h) (11*h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .z) (0) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .z) (0) (11*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .x) (o .z) (-3/5) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .x) (o .z) (-1) (-1/2) (-1/10) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (lowLeftLapRects o h hh hs L hL) = q5.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5] = profileSet q5.rectangles
    rw [hq5]
  constructor
  · rw [he]
    exact q5.connected_interior
  · rw [he]
    exact q5.regular

noncomputable def lowLeftLapProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := lowLeftLapRects o h hh hs L hL
  connected_interior := (lowLeftLap_profile_laws o h hh hs L hL).1
  regular := (lowLeftLap_profile_laws o h hh hs L hL).2

@[simp] theorem lowLeftLapProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (lowLeftLapProfile o h hh hs L hL).rectangles = lowLeftLapRects o h hh hs L hL := rfl

noncomputable def lowLeftLapPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .y
  support := o .y
  halfThickness := h
  thickness_pos := hh
  profile := lowLeftLapProfile o h hh hs L hL

@[simp] theorem lowLeftLapPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (lowLeftLapPlate o h hh hs L hL).boxes = lowLeftLap o h hh hs L hL := by
  simp only [Plate.boxes, lowLeftLapPlate, lowLeftLapProfile_rectangles, lowLeftLapRects,
    lowLeftLap, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def lowLeftCapRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (0) (h) (L) (-4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (0) (h) (-5*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (0) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (0) (11*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem lowLeftCap_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (lowLeftCapRects o h hh hs L hL))) ∧
      closure (interior (profileSet (lowLeftCapRects o h hh hs L hL))) = profileSet (lowLeftCapRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (0) (h) (L) (-4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (0) (h) (-5*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .y) (0) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .y) (0) (11*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (lowLeftCapRects o h hh hs L hL) = q3.carrier := by
    change profileSet [r0, r1, r2, r3] = profileSet q3.rectangles
    rw [hq3]
  constructor
  · rw [he]
    exact q3.connected_interior
  · rw [he]
    exact q3.regular

noncomputable def lowLeftCapProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := lowLeftCapRects o h hh hs L hL
  connected_interior := (lowLeftCap_profile_laws o h hh hs L hL).1
  regular := (lowLeftCap_profile_laws o h hh hs L hL).2

@[simp] theorem lowLeftCapProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (lowLeftCapProfile o h hh hs L hL).rectangles = lowLeftCapRects o h hh hs L hL := rfl

noncomputable def lowLeftCapPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := lowLeftCapProfile o h hh hs L hL

@[simp] theorem lowLeftCapPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (lowLeftCapPlate o h hh hs L hL).boxes = lowLeftCap o h hh hs L hL := by
  simp only [Plate.boxes, lowLeftCapPlate, lowLeftCapProfile_rectangles, lowLeftCapRects,
    lowLeftCap, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.halfLapProfile
#print axioms Full.halfLapCapProfile
#print axioms Full.lowLeftLapProfile
#print axioms Full.lowLeftCapProfile

end Gadgets
end Conj1

