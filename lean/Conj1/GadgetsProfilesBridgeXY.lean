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

noncomputable def bridgeXYXRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (-h) (3/5) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (h) (5*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (1/2) (1) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-5*h) (-4*h) (-1/4-2*h) (-1/4+2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-2*h) (-h) (-1/4-2*h) (-1/4+2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-5*h) (-h) (-1/4-2*h) (-1/4-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-5*h) (-h) (-1/4+h) (-1/4+2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-2*h) (8*h) (-1/4-2*h) (-1/4-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (7*h) (8*h) (-1/4-2*h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (11/20) (13/20) (0) (3/5) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-1) (13/20) (1/2) (3/5) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem bridgeXYX_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (bridgeXYXRects o h hh hs L hL))) ∧
      closure (interior (profileSet (bridgeXYXRects o h hh hs L hL))) = profileSet (bridgeXYXRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (-h) (3/5) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (h) (5*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (1/2) (1) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .y) (o .z) (-5*h) (-4*h) (-1/4-2*h) (-1/4+2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .y) (o .z) (-2*h) (-h) (-1/4-2*h) (-1/4+2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .y) (o .z) (-5*h) (-h) (-1/4-2*h) (-1/4-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r6 : Rect := rawRect (o .y) (o .z) (-5*h) (-h) (-1/4+h) (-1/4+2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r7 : Rect := rawRect (o .y) (o .z) (-2*h) (8*h) (-1/4-2*h) (-1/4-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r8 : Rect := rawRect (o .y) (o .z) (7*h) (8*h) (-1/4-2*h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r9 : Rect := rawRect (o .y) (o .z) (11/20) (13/20) (0) (3/5) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r10 : Rect := rawRect (o .y) (o .z) (-1) (13/20) (1/2) (3/5) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have ho3 : RectOverlap r0 r8 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r8, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q3 := appendRect q2 r8 r0 hm3 ho3
  have hq3 : q3.rectangles = [r0, r1, r2, r8] := by
    simpa only [hq2, List.cons_append, List.nil_append] using
      (appendRect_rectangles q2 r8 r0 hm3 ho3)
  have hm4 : r8 ∈ q3.rectangles := by
    rw [hq3]
    simp
  have ho4 : RectOverlap r8 r7 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r8, r7, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q4 := appendRect q3 r7 r8 hm4 ho4
  have hq4 : q4.rectangles = [r0, r1, r2, r8, r7] := by
    simpa only [hq3, List.cons_append, List.nil_append] using
      (appendRect_rectangles q3 r7 r8 hm4 ho4)
  have hm5 : r7 ∈ q4.rectangles := by
    rw [hq4]
    simp
  have ho5 : RectOverlap r7 r4 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r7, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q5 := appendRect q4 r4 r7 hm5 ho5
  have hq5 : q5.rectangles = [r0, r1, r2, r8, r7, r4] := by
    simpa only [hq4, List.cons_append, List.nil_append] using
      (appendRect_rectangles q4 r4 r7 hm5 ho5)
  have hm6 : r7 ∈ q5.rectangles := by
    rw [hq5]
    simp
  have ho6 : RectOverlap r7 r5 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r7, r5, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q6 := appendRect q5 r5 r7 hm6 ho6
  have hq6 : q6.rectangles = [r0, r1, r2, r8, r7, r4, r5] := by
    simpa only [hq5, List.cons_append, List.nil_append] using
      (appendRect_rectangles q5 r5 r7 hm6 ho6)
  have hm7 : r5 ∈ q6.rectangles := by
    rw [hq6]
    simp
  have ho7 : RectOverlap r5 r3 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r5, r3, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q7 := appendRect q6 r3 r5 hm7 ho7
  have hq7 : q7.rectangles = [r0, r1, r2, r8, r7, r4, r5, r3] := by
    simpa only [hq6, List.cons_append, List.nil_append] using
      (appendRect_rectangles q6 r3 r5 hm7 ho7)
  have hm8 : r4 ∈ q7.rectangles := by
    rw [hq7]
    simp
  have ho8 : RectOverlap r4 r6 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r4, r6, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q8 := appendRect q7 r6 r4 hm8 ho8
  have hq8 : q8.rectangles = [r0, r1, r2, r8, r7, r4, r5, r3, r6] := by
    simpa only [hq7, List.cons_append, List.nil_append] using
      (appendRect_rectangles q7 r6 r4 hm8 ho8)
  have hm9 : r0 ∈ q8.rectangles := by
    rw [hq8]
    simp
  have ho9 : RectOverlap r0 r9 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r9, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q9 := appendRect q8 r9 r0 hm9 ho9
  have hq9 : q9.rectangles = [r0, r1, r2, r8, r7, r4, r5, r3, r6, r9] := by
    simpa only [hq8, List.cons_append, List.nil_append] using
      (appendRect_rectangles q8 r9 r0 hm9 ho9)
  have hm10 : r9 ∈ q9.rectangles := by
    rw [hq9]
    simp
  have ho10 : RectOverlap r9 r10 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r9, r10, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q10 := appendRect q9 r10 r9 hm10 ho10
  have hq10 : q10.rectangles = [r0, r1, r2, r8, r7, r4, r5, r3, r6, r9, r10] := by
    simpa only [hq9, List.cons_append, List.nil_append] using
      (appendRect_rectangles q9 r10 r9 hm10 ho10)
  have he : profileSet (bridgeXYXRects o h hh hs L hL) = q10.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] = profileSet q10.rectangles
    rw [hq10]
    apply profileSet_perm
    have perm0 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10] [r0, r1, r2, r3, r4, r5, r6, r8, r7, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))
    have perm1 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r8, r7, r9, r10] [r0, r1, r2, r3, r4, r5, r8, r6, r7, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))
    have perm2 : List.Perm [r0, r1, r2, r3, r4, r5, r8, r6, r7, r9, r10] [r0, r1, r2, r3, r4, r8, r5, r6, r7, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))
    have perm3 : List.Perm [r0, r1, r2, r3, r4, r8, r5, r6, r7, r9, r10] [r0, r1, r2, r3, r8, r4, r5, r6, r7, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))
    have perm4 : List.Perm [r0, r1, r2, r3, r8, r4, r5, r6, r7, r9, r10] [r0, r1, r2, r8, r3, r4, r5, r6, r7, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))
    have perm5 : List.Perm [r0, r1, r2, r8, r3, r4, r5, r6, r7, r9, r10] [r0, r1, r2, r8, r3, r4, r5, r7, r6, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))
    have perm6 : List.Perm [r0, r1, r2, r8, r3, r4, r5, r7, r6, r9, r10] [r0, r1, r2, r8, r3, r4, r7, r5, r6, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))
    have perm7 : List.Perm [r0, r1, r2, r8, r3, r4, r7, r5, r6, r9, r10] [r0, r1, r2, r8, r3, r7, r4, r5, r6, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))
    have perm8 : List.Perm [r0, r1, r2, r8, r3, r7, r4, r5, r6, r9, r10] [r0, r1, r2, r8, r7, r3, r4, r5, r6, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))
    have perm9 : List.Perm [r0, r1, r2, r8, r7, r3, r4, r5, r6, r9, r10] [r0, r1, r2, r8, r7, r4, r3, r5, r6, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))
    have perm10 : List.Perm [r0, r1, r2, r8, r7, r4, r3, r5, r6, r9, r10] [r0, r1, r2, r8, r7, r4, r5, r3, r6, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))
    exact perm0.trans (perm1.trans (perm2.trans (perm3.trans (perm4.trans (perm5.trans (perm6.trans (perm7.trans (perm8.trans (perm9.trans (perm10))))))))))
  constructor
  · rw [he]
    exact q10.connected_interior
  · rw [he]
    exact q10.regular

noncomputable def bridgeXYXProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := bridgeXYXRects o h hh hs L hL
  connected_interior := (bridgeXYX_profile_laws o h hh hs L hL).1
  regular := (bridgeXYX_profile_laws o h hh hs L hL).2

@[simp] theorem bridgeXYXProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXYXProfile o h hh hs L hL).rectangles = bridgeXYXRects o h hh hs L hL := rfl

noncomputable def bridgeXYXPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := bridgeXYXProfile o h hh hs L hL

@[simp] theorem bridgeXYXPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXYXPlate o h hh hs L hL).boxes = bridgeXYX o h hh hs L hL := by
  simp only [Plate.boxes, bridgeXYXPlate, bridgeXYXProfile_rectangles, bridgeXYXRects,
    bridgeXYX, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def bridgeXYYRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (L) (-h) (-h/2) (h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (h) (6*h) (-1/4-h) (-1/4+h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (h) (2*h) (-1/4-h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem bridgeXYY_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (bridgeXYYRects o h hh hs L hL))) ∧
      closure (interior (profileSet (bridgeXYYRects o h hh hs L hL))) = profileSet (bridgeXYYRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .x) (o .z) (L) (-h) (-h/2) (h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .x) (o .z) (h) (6*h) (-1/4-h) (-1/4+h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r6 : Rect := rawRect (o .x) (o .z) (h) (2*h) (-1/4-h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have hm4 : r0 ∈ q3.rectangles := by
    rw [hq3]
    simp
  have ho4 : RectOverlap r0 r4 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q4 := appendRect q3 r4 r0 hm4 ho4
  have hq4 : q4.rectangles = [r0, r2, r1, r3, r4] := by
    simpa only [hq3, List.cons_append, List.nil_append] using
      (appendRect_rectangles q3 r4 r0 hm4 ho4)
  have hm5 : r2 ∈ q4.rectangles := by
    rw [hq4]
    simp
  have ho5 : RectOverlap r2 r6 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r2, r6, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q5 := appendRect q4 r6 r2 hm5 ho5
  have hq5 : q5.rectangles = [r0, r2, r1, r3, r4, r6] := by
    simpa only [hq4, List.cons_append, List.nil_append] using
      (appendRect_rectangles q4 r6 r2 hm5 ho5)
  have hm6 : r6 ∈ q5.rectangles := by
    rw [hq5]
    simp
  have ho6 : RectOverlap r6 r5 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r6, r5, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q6 := appendRect q5 r5 r6 hm6 ho6
  have hq6 : q6.rectangles = [r0, r2, r1, r3, r4, r6, r5] := by
    simpa only [hq5, List.cons_append, List.nil_append] using
      (appendRect_rectangles q5 r5 r6 hm6 ho6)
  have he : profileSet (bridgeXYYRects o h hh hs L hL) = q6.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5, r6] = profileSet q6.rectangles
    rw [hq6]
    apply profileSet_perm
    have perm0 : List.Perm [r0, r1, r2, r3, r4, r5, r6] [r0, r2, r1, r3, r4, r5, r6] :=
      (List.Perm.cons _ (List.Perm.swap _ _ _))
    have perm1 : List.Perm [r0, r2, r1, r3, r4, r5, r6] [r0, r2, r1, r3, r4, r6, r5] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))
    exact perm0.trans (perm1)
  constructor
  · rw [he]
    exact q6.connected_interior
  · rw [he]
    exact q6.regular

noncomputable def bridgeXYYProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := bridgeXYYRects o h hh hs L hL
  connected_interior := (bridgeXYY_profile_laws o h hh hs L hL).1
  regular := (bridgeXYY_profile_laws o h hh hs L hL).2

@[simp] theorem bridgeXYYProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXYYProfile o h hh hs L hL).rectangles = bridgeXYYRects o h hh hs L hL := rfl

noncomputable def bridgeXYYPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .y
  support := o .y
  halfThickness := h
  thickness_pos := hh
  profile := bridgeXYYProfile o h hh hs L hL

@[simp] theorem bridgeXYYPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXYYPlate o h hh hs L hL).boxes = bridgeXYY o h hh hs L hL := by
  simp only [Plate.boxes, bridgeXYYPlate, bridgeXYYProfile_rectangles, bridgeXYYRects,
    bridgeXYY, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def bridgeXYWRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (-h) (h) (-4*h) (-2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (h) (8*h) (-5*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem bridgeXYW_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (bridgeXYWRects o h hh hs L hL))) ∧
      closure (interior (profileSet (bridgeXYWRects o h hh hs L hL))) = profileSet (bridgeXYWRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (-h) (h) (-4*h) (-2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (h) (8*h) (-5*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  let b1 : Rect := rawRect (o .x) (o .y) (0) (2*h) (-7*h/2) (-5*h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  have hl1 : RectOverlap r0 b1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, b1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  have hr1 : RectOverlap b1 r1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [b1, r1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  have hc1 : b1.closed ⊆ r0.closed ∪ r1.closed := by
    intro x hx
    have hx0 := hx 0
    have hx1 := hx 1
    by_cases hm : x 0 ≤ o .x + (h)
    · left
      intro j
      fin_cases j <;> norm_num [b1, r0, r1, rawRect, uv] at hx0 hx1 ⊢ <;>
        (repeat' constructor) <;> linarith only [hh, hs, hL, hx0, hx1, hm]
    · right
      intro j
      fin_cases j <;> norm_num [b1, r0, r1, rawRect, uv] at hx0 hx1 ⊢ <;>
        (repeat' constructor) <;> linarith only [hh, hs, hL, hx0, hx1, hm]
  let q1 := appendSeamRect q0 r1 r0 b1
    hm1 hl1 hr1 hc1
  have hq1 : q1.rectangles = [r0, r1] := by
    simpa only [hq0, List.cons_append, List.nil_append] using
      (appendSeamRect_rectangles q0 r1 r0 b1 hm1 hl1 hr1 hc1)
  have he : profileSet (bridgeXYWRects o h hh hs L hL) = q1.carrier := by
    change profileSet [r0, r1] = profileSet q1.rectangles
    rw [hq1]
  constructor
  · rw [he]
    exact q1.connected_interior
  · rw [he]
    exact q1.regular

noncomputable def bridgeXYWProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := bridgeXYWRects o h hh hs L hL
  connected_interior := (bridgeXYW_profile_laws o h hh hs L hL).1
  regular := (bridgeXYW_profile_laws o h hh hs L hL).2

@[simp] theorem bridgeXYWProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXYWProfile o h hh hs L hL).rectangles = bridgeXYWRects o h hh hs L hL := rfl

noncomputable def bridgeXYWPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z - 1/4
  halfThickness := h
  thickness_pos := hh
  profile := bridgeXYWProfile o h hh hs L hL

@[simp] theorem bridgeXYWPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (bridgeXYWPlate o h hh hs L hL).boxes = bridgeXYW o h hh hs L hL := by
  simp only [Plate.boxes, bridgeXYWPlate, bridgeXYWProfile_rectangles, bridgeXYWRects,
    bridgeXYW, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.bridgeXYXProfile
#print axioms Full.bridgeXYYProfile
#print axioms Full.bridgeXYWProfile

end Gadgets
end Conj1

