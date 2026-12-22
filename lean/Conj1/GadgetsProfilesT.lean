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

noncomputable def positiveTRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (-h) (3/5) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (h) (5*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (1/2) (1) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem positiveT_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (positiveTRects o h hh hs L hL))) ∧
      closure (interior (profileSet (positiveTRects o h hh hs L hL))) = profileSet (positiveTRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (-h) (3/5) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (h) (5*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .y) (1/2) (1) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (positiveTRects o h hh hs L hL) = q2.carrier := by
    change profileSet [r0, r1, r2] = profileSet q2.rectangles
    rw [hq2]
  constructor
  · rw [he]
    exact q2.connected_interior
  · rw [he]
    exact q2.regular

noncomputable def positiveTProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := positiveTRects o h hh hs L hL
  connected_interior := (positiveT_profile_laws o h hh hs L hL).1
  regular := (positiveT_profile_laws o h hh hs L hL).2

@[simp] theorem positiveTProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (positiveTProfile o h hh hs L hL).rectangles = positiveTRects o h hh hs L hL := rfl

noncomputable def positiveTPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := positiveTProfile o h hh hs L hL

@[simp] theorem positiveTPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (positiveTPlate o h hh hs L hL).boxes = positiveT o h hh hs L hL := by
  simp only [Plate.boxes, positiveTPlate, positiveTProfile_rectangles, positiveTRects,
    positiveT, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def positiveTHostRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-h/2) (h/2) (L) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem positiveTHost_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (positiveTHostRects o h hh hs L hL))) ∧
      closure (interior (profileSet (positiveTHostRects o h hh hs L hL))) = profileSet (positiveTHostRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .y) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .y) (o .z) (-h/2) (h/2) (L) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  have ho1 : RectOverlap r0 r2 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r2, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q1 := appendRect q0 r2 r0 hm1 ho1
  have hq1 : q1.rectangles = [r0, r2] := by
    simpa only [hq0, List.cons_append, List.nil_append] using
      (appendRect_rectangles q0 r2 r0 hm1 ho1)
  have hm2 : r2 ∈ q1.rectangles := by
    rw [hq1]
    simp
  have ho2 : RectOverlap r2 r1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r2, r1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q2 := appendRect q1 r1 r2 hm2 ho2
  have hq2 : q2.rectangles = [r0, r2, r1] := by
    simpa only [hq1, List.cons_append, List.nil_append] using
      (appendRect_rectangles q1 r1 r2 hm2 ho2)
  have hm3 : r0 ∈ q2.rectangles := by
    rw [hq2]
    simp
  have ho3 : RectOverlap r0 r3 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r3, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q3 := appendRect q2 r3 r0 hm3 ho3
  have hq3 : q3.rectangles = [r0, r2, r1, r3] := by
    simpa only [hq2, List.cons_append, List.nil_append] using
      (appendRect_rectangles q2 r3 r0 hm3 ho3)
  have hm4 : r2 ∈ q3.rectangles := by
    rw [hq3]
    simp
  have ho4 : RectOverlap r2 r4 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r2, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q4 := appendRect q3 r4 r2 hm4 ho4
  have hq4 : q4.rectangles = [r0, r2, r1, r3, r4] := by
    simpa only [hq3, List.cons_append, List.nil_append] using
      (appendRect_rectangles q3 r4 r2 hm4 ho4)
  have he : profileSet (positiveTHostRects o h hh hs L hL) = q4.carrier := by
    change profileSet [r0, r1, r2, r3, r4] = profileSet q4.rectangles
    rw [hq4]
    apply profileSet_perm
    have perm0 : List.Perm [r0, r1, r2, r3, r4] [r0, r2, r1, r3, r4] :=
      (List.Perm.cons _ (List.Perm.swap _ _ _))
    exact perm0
  constructor
  · rw [he]
    exact q4.connected_interior
  · rw [he]
    exact q4.regular

noncomputable def positiveTHostProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := positiveTHostRects o h hh hs L hL
  connected_interior := (positiveTHost_profile_laws o h hh hs L hL).1
  regular := (positiveTHost_profile_laws o h hh hs L hL).2

@[simp] theorem positiveTHostProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (positiveTHostProfile o h hh hs L hL).rectangles = positiveTHostRects o h hh hs L hL := rfl

noncomputable def positiveTHostPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := positiveTHostProfile o h hh hs L hL

@[simp] theorem positiveTHostPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (positiveTHostPlate o h hh hs L hL).boxes = positiveTHost o h hh hs L hL := by
  simp only [Plate.boxes, positiveTHostPlate, positiveTHostProfile_rectangles, positiveTHostRects,
    positiveTHost, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def negativeTRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (-3/5) (h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-5*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (L) (-1/2) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem negativeT_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (negativeTRects o h hh hs L hL))) ∧
      closure (interior (profileSet (negativeTRects o h hh hs L hL))) = profileSet (negativeTRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (-3/5) (h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (-5*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .y) (L) (-1/2) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (negativeTRects o h hh hs L hL) = q2.carrier := by
    change profileSet [r0, r1, r2] = profileSet q2.rectangles
    rw [hq2]
  constructor
  · rw [he]
    exact q2.connected_interior
  · rw [he]
    exact q2.regular

noncomputable def negativeTProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := negativeTRects o h hh hs L hL
  connected_interior := (negativeT_profile_laws o h hh hs L hL).1
  regular := (negativeT_profile_laws o h hh hs L hL).2

@[simp] theorem negativeTProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (negativeTProfile o h hh hs L hL).rectangles = negativeTRects o h hh hs L hL := rfl

noncomputable def negativeTPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := negativeTProfile o h hh hs L hL

@[simp] theorem negativeTPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (negativeTPlate o h hh hs L hL).boxes = negativeT o h hh hs L hL := by
  simp only [Plate.boxes, negativeTPlate, negativeTProfile_rectangles, negativeTRects,
    negativeT, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def negativeTHostRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (h) (3/5) (-h/2) (h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (1/2) (1) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem negativeTHost_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (negativeTHostRects o h hh hs L hL))) ∧
      closure (interior (profileSet (negativeTHostRects o h hh hs L hL))) = profileSet (negativeTHostRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .y) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .y) (o .z) (h) (3/5) (-h/2) (h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .y) (o .z) (1/2) (1) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  have ho1 : RectOverlap r0 r2 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r2, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q1 := appendRect q0 r2 r0 hm1 ho1
  have hq1 : q1.rectangles = [r0, r2] := by
    simpa only [hq0, List.cons_append, List.nil_append] using
      (appendRect_rectangles q0 r2 r0 hm1 ho1)
  have hm2 : r2 ∈ q1.rectangles := by
    rw [hq1]
    simp
  have ho2 : RectOverlap r2 r1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r2, r1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q2 := appendRect q1 r1 r2 hm2 ho2
  have hq2 : q2.rectangles = [r0, r2, r1] := by
    simpa only [hq1, List.cons_append, List.nil_append] using
      (appendRect_rectangles q1 r1 r2 hm2 ho2)
  have hm3 : r0 ∈ q2.rectangles := by
    rw [hq2]
    simp
  have ho3 : RectOverlap r0 r3 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r3, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q3 := appendRect q2 r3 r0 hm3 ho3
  have hq3 : q3.rectangles = [r0, r2, r1, r3] := by
    simpa only [hq2, List.cons_append, List.nil_append] using
      (appendRect_rectangles q2 r3 r0 hm3 ho3)
  have hm4 : r1 ∈ q3.rectangles := by
    rw [hq3]
    simp
  have ho4 : RectOverlap r1 r4 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r1, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q4 := appendRect q3 r4 r1 hm4 ho4
  have hq4 : q4.rectangles = [r0, r2, r1, r3, r4] := by
    simpa only [hq3, List.cons_append, List.nil_append] using
      (appendRect_rectangles q3 r4 r1 hm4 ho4)
  have hm5 : r4 ∈ q4.rectangles := by
    rw [hq4]
    simp
  have ho5 : RectOverlap r4 r5 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r4, r5, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q5 := appendRect q4 r5 r4 hm5 ho5
  have hq5 : q5.rectangles = [r0, r2, r1, r3, r4, r5] := by
    simpa only [hq4, List.cons_append, List.nil_append] using
      (appendRect_rectangles q4 r5 r4 hm5 ho5)
  have he : profileSet (negativeTHostRects o h hh hs L hL) = q5.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5] = profileSet q5.rectangles
    rw [hq5]
    apply profileSet_perm
    have perm0 : List.Perm [r0, r1, r2, r3, r4, r5] [r0, r2, r1, r3, r4, r5] :=
      (List.Perm.cons _ (List.Perm.swap _ _ _))
    exact perm0
  constructor
  · rw [he]
    exact q5.connected_interior
  · rw [he]
    exact q5.regular

noncomputable def negativeTHostProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := negativeTHostRects o h hh hs L hL
  connected_interior := (negativeTHost_profile_laws o h hh hs L hL).1
  regular := (negativeTHost_profile_laws o h hh hs L hL).2

@[simp] theorem negativeTHostProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (negativeTHostProfile o h hh hs L hL).rectangles = negativeTHostRects o h hh hs L hL := rfl

noncomputable def negativeTHostPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := negativeTHostProfile o h hh hs L hL

@[simp] theorem negativeTHostPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (negativeTHostPlate o h hh hs L hL).boxes = negativeTHost o h hh hs L hL := by
  simp only [Plate.boxes, negativeTHostPlate, negativeTHostProfile_rectangles, negativeTHostRects,
    negativeTHost, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.positiveTProfile
#print axioms Full.positiveTHostProfile
#print axioms Full.negativeTProfile
#print axioms Full.negativeTHostProfile

end Gadgets
end Conj1

