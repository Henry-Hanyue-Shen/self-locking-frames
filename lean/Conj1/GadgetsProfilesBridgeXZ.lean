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

noncomputable def bridgeXZXRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (10*h) (11*h) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (h) (11*h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (0) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (0) (11*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (1/2) (1) (-1/10) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (10*h) (11*h) (-5*h) (-2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (10*h) (3/5) (-5*h) (-4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (10*h) (39*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem bridgeXZX_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (bridgeXZXRects o h hh hs L hL))) ∧
      closure (interior (profileSet (bridgeXZXRects o h hh hs L hL))) = profileSet (bridgeXZXRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (10*h) (11*h) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (h) (11*h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (0) (11*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .y) (o .z) (0) (11*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .y) (o .z) (1/2) (1) (-1/10) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .y) (o .z) (10*h) (11*h) (-5*h) (-2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r6 : Rect := rawRect (o .y) (o .z) (10*h) (3/5) (-5*h) (-4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r7 : Rect := rawRect (o .y) (o .z) (10*h) (39*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have ho4 : RectOverlap r0 r5 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r5, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q4 := appendRect q3 r5 r0 hm4 ho4
  have hq4 : q4.rectangles = [r0, r1, r2, r3, r5] := by
    simpa only [hq3, List.cons_append, List.nil_append] using
      (appendRect_rectangles q3 r5 r0 hm4 ho4)
  have hm5 : r5 ∈ q4.rectangles := by
    rw [hq4]
    simp
  have ho5 : RectOverlap r5 r6 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r5, r6, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q5 := appendRect q4 r6 r5 hm5 ho5
  have hq5 : q5.rectangles = [r0, r1, r2, r3, r5, r6] := by
    simpa only [hq4, List.cons_append, List.nil_append] using
      (appendRect_rectangles q4 r6 r5 hm5 ho5)
  have hm6 : r6 ∈ q5.rectangles := by
    rw [hq5]
    simp
  have ho6 : RectOverlap r6 r4 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r6, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q6 := appendRect q5 r4 r6 hm6 ho6
  have hq6 : q6.rectangles = [r0, r1, r2, r3, r5, r6, r4] := by
    simpa only [hq5, List.cons_append, List.nil_append] using
      (appendRect_rectangles q5 r4 r6 hm6 ho6)
  have hm7 : r0 ∈ q6.rectangles := by
    rw [hq6]
    simp
  have ho7 : RectOverlap r0 r7 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r7, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q7 := appendRect q6 r7 r0 hm7 ho7
  have hq7 : q7.rectangles = [r0, r1, r2, r3, r5, r6, r4, r7] := by
    simpa only [hq6, List.cons_append, List.nil_append] using
      (appendRect_rectangles q6 r7 r0 hm7 ho7)
  have he : profileSet (bridgeXZXRects o h hh hs L hL) = q7.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5, r6, r7] = profileSet q7.rectangles
    rw [hq7]
    apply profileSet_perm
    have perm0 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r7] [r0, r1, r2, r3, r5, r4, r6, r7] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))
    have perm1 : List.Perm [r0, r1, r2, r3, r5, r4, r6, r7] [r0, r1, r2, r3, r5, r6, r4, r7] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))
    exact perm0.trans (perm1)
  constructor
  · rw [he]
    exact q7.connected_interior
  · rw [he]
    exact q7.regular

noncomputable def bridgeXZXProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := bridgeXZXRects o h hh hs L hL
  connected_interior := (bridgeXZX_profile_laws o h hh hs L hL).1
  regular := (bridgeXZX_profile_laws o h hh hs L hL).2

@[simp] theorem bridgeXZXProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXZXProfile o h hh hs L hL).rectangles = bridgeXZXRects o h hh hs L hL := rfl

noncomputable def bridgeXZXPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := bridgeXZXProfile o h hh hs L hL

@[simp] theorem bridgeXZXPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXZXPlate o h hh hs L hL).boxes = bridgeXZX o h hh hs L hL := by
  simp only [Plate.boxes, bridgeXZXPlate, bridgeXZXProfile_rectangles, bridgeXZXRects,
    bridgeXZX, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def bridgeXZZRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (L) (-4*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-5*h) (3*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-2*h) (-h) (0) (11*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (h) (2*h) (0) (11*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-5*h) (-4*h) (0) (43*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-5*h) (4*h) (38*h) (39*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-5*h) (4*h) (41*h) (42*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem bridgeXZZ_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (bridgeXZZRects o h hh hs L hL))) ∧
      closure (interior (profileSet (bridgeXZZRects o h hh hs L hL))) = profileSet (bridgeXZZRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (L) (-4*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (-5*h) (3*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .y) (-2*h) (-h) (0) (11*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .y) (h) (2*h) (0) (11*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .x) (o .y) (-5*h) (-4*h) (0) (43*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .x) (o .y) (-5*h) (4*h) (38*h) (39*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r6 : Rect := rawRect (o .x) (o .y) (-5*h) (4*h) (41*h) (42*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have hm6 : r4 ∈ q5.rectangles := by
    rw [hq5]
    simp
  have ho6 : RectOverlap r4 r6 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r4, r6, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q6 := appendRect q5 r6 r4 hm6 ho6
  have hq6 : q6.rectangles = [r0, r1, r2, r3, r4, r5, r6] := by
    simpa only [hq5, List.cons_append, List.nil_append] using
      (appendRect_rectangles q5 r6 r4 hm6 ho6)
  have he : profileSet (bridgeXZZRects o h hh hs L hL) = q6.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5, r6] = profileSet q6.rectangles
    rw [hq6]
  constructor
  · rw [he]
    exact q6.connected_interior
  · rw [he]
    exact q6.regular

noncomputable def bridgeXZZProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := bridgeXZZRects o h hh hs L hL
  connected_interior := (bridgeXZZ_profile_laws o h hh hs L hL).1
  regular := (bridgeXZZ_profile_laws o h hh hs L hL).2

@[simp] theorem bridgeXZZProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXZZProfile o h hh hs L hL).rectangles = bridgeXZZRects o h hh hs L hL := rfl

noncomputable def bridgeXZZPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := bridgeXZZProfile o h hh hs L hL

@[simp] theorem bridgeXZZPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXZZPlate o h hh hs L hL).boxes = bridgeXZZ o h hh hs L hL := by
  simp only [Plate.boxes, bridgeXZZPlate, bridgeXZZProfile_rectangles, bridgeXZZRects,
    bridgeXZZ, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def bridgeXZWRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .z) (5*h) (6*h) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-4*h) (6*h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-5*h) (6*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-5*h) (6*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem bridgeXZW_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (bridgeXZWRects o h hh hs L hL))) ∧
      closure (interior (profileSet (bridgeXZWRects o h hh hs L hL))) = profileSet (bridgeXZWRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .z) (5*h) (6*h) (-3*h) (3*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .z) (-4*h) (6*h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .z) (-5*h) (6*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .z) (-5*h) (6*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (bridgeXZWRects o h hh hs L hL) = q3.carrier := by
    change profileSet [r0, r1, r2, r3] = profileSet q3.rectangles
    rw [hq3]
  constructor
  · rw [he]
    exact q3.connected_interior
  · rw [he]
    exact q3.regular

noncomputable def bridgeXZWProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := bridgeXZWRects o h hh hs L hL
  connected_interior := (bridgeXZW_profile_laws o h hh hs L hL).1
  regular := (bridgeXZW_profile_laws o h hh hs L hL).2

@[simp] theorem bridgeXZWProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXZWProfile o h hh hs L hL).rectangles = bridgeXZWRects o h hh hs L hL := rfl

noncomputable def bridgeXZWPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .y
  support := o .y + 40*h
  halfThickness := h
  thickness_pos := hh
  profile := bridgeXZWProfile o h hh hs L hL

@[simp] theorem bridgeXZWPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXZWPlate o h hh hs L hL).boxes = bridgeXZW o h hh hs L hL := by
  simp only [Plate.boxes, bridgeXZWPlate, bridgeXZWProfile_rectangles, bridgeXZWRects,
    bridgeXZW, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.bridgeXZXProfile
#print axioms Full.bridgeXZZProfile
#print axioms Full.bridgeXZWProfile

end Gadgets
end Conj1

