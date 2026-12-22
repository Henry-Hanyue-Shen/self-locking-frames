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

noncomputable def rootYXRootRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .z) (L) (6*h) (21*h) (22*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-2*h) (-h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (h) (2*h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem rootYXRoot_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (rootYXRootRects o h hh hs L hL))) ∧
      closure (interior (profileSet (rootYXRootRects o h hh hs L hL))) = profileSet (rootYXRootRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .z) (L) (6*h) (21*h) (22*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .z) (-2*h) (-h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .z) (h) (2*h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (rootYXRootRects o h hh hs L hL) = q2.carrier := by
    change profileSet [r0, r1, r2] = profileSet q2.rectangles
    rw [hq2]
  constructor
  · rw [he]
    exact q2.connected_interior
  · rw [he]
    exact q2.regular

noncomputable def rootYXRootProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := rootYXRootRects o h hh hs L hL
  connected_interior := (rootYXRoot_profile_laws o h hh hs L hL).1
  regular := (rootYXRoot_profile_laws o h hh hs L hL).2

@[simp] theorem rootYXRootProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (rootYXRootProfile o h hh hs L hL).rectangles = rootYXRootRects o h hh hs L hL := rfl

noncomputable def rootYXRootPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .y
  support := o .y
  halfThickness := h
  thickness_pos := hh
  profile := rootYXRootProfile o h hh hs L hL

@[simp] theorem rootYXRootPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (rootYXRootPlate o h hh hs L hL).boxes = rootYXRoot o h hh hs L hL := by
  simp only [Plate.boxes, rootYXRootPlate, rootYXRootProfile_rectangles, rootYXRootRects,
    rootYXRoot, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def rootYXHostRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (-2*h) (-h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-h) (0) (20*h) (21*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-h) (0) (22*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-1/2) (-h) (20*h) (21*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-1) (-9/20) (-1/10) (1/5) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-2*h) (-h) (22*h) (30*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-2*h) (4*h) (29*h) (30*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (0) (4*h) (32*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (0) (h) (29*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (3*h) (4*h) (29*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem rootYXHost_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (rootYXHostRects o h hh hs L hL))) ∧
      closure (interior (profileSet (rootYXHostRects o h hh hs L hL))) = profileSet (rootYXHostRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (-2*h) (-h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (-h) (0) (20*h) (21*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (-h) (0) (22*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .y) (o .z) (-1/2) (-h) (20*h) (21*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .y) (o .z) (-1) (-9/20) (-1/10) (1/5) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .y) (o .z) (-2*h) (-h) (22*h) (30*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r6 : Rect := rawRect (o .y) (o .z) (-2*h) (4*h) (29*h) (30*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r7 : Rect := rawRect (o .y) (o .z) (0) (4*h) (32*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r8 : Rect := rawRect (o .y) (o .z) (0) (h) (29*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r9 : Rect := rawRect (o .y) (o .z) (3*h) (4*h) (29*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  let b1 : Rect := rawRect (o .y) (o .z) (-3*h/2) (-h/2) (81*h/4) (83*h/4) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
    by_cases hm : x 0 ≤ o .y + (-h)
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
  have hm2 : r0 ∈ q1.rectangles := by
    rw [hq1]
    simp
  let b2 : Rect := rawRect (o .y) (o .z) (-3*h/2) (-h/2) (89*h/4) (91*h/4) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  have hl2 : RectOverlap r0 b2 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, b2, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  have hr2 : RectOverlap b2 r2 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [b2, r2, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  have hc2 : b2.closed ⊆ r0.closed ∪ r2.closed := by
    intro x hx
    have hx0 := hx 0
    have hx1 := hx 1
    by_cases hm : x 0 ≤ o .y + (-h)
    · left
      intro j
      fin_cases j <;> norm_num [b2, r0, r2, rawRect, uv] at hx0 hx1 ⊢ <;>
        (repeat' constructor) <;> linarith only [hh, hs, hL, hx0, hx1, hm]
    · right
      intro j
      fin_cases j <;> norm_num [b2, r0, r2, rawRect, uv] at hx0 hx1 ⊢ <;>
        (repeat' constructor) <;> linarith only [hh, hs, hL, hx0, hx1, hm]
  let q2 := appendSeamRect q1 r2 r0 b2
    hm2 hl2 hr2 hc2
  have hq2 : q2.rectangles = [r0, r1, r2] := by
    simpa only [hq1, List.cons_append, List.nil_append] using
      (appendSeamRect_rectangles q1 r2 r0 b2 hm2 hl2 hr2 hc2)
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
  have hm4 : r3 ∈ q3.rectangles := by
    rw [hq3]
    simp
  have ho4 : RectOverlap r3 r4 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r3, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q4 := appendRect q3 r4 r3 hm4 ho4
  have hq4 : q4.rectangles = [r0, r1, r2, r3, r4] := by
    simpa only [hq3, List.cons_append, List.nil_append] using
      (appendRect_rectangles q3 r4 r3 hm4 ho4)
  have hm5 : r0 ∈ q4.rectangles := by
    rw [hq4]
    simp
  have ho5 : RectOverlap r0 r5 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r5, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q5 := appendRect q4 r5 r0 hm5 ho5
  have hq5 : q5.rectangles = [r0, r1, r2, r3, r4, r5] := by
    simpa only [hq4, List.cons_append, List.nil_append] using
      (appendRect_rectangles q4 r5 r0 hm5 ho5)
  have hm6 : r5 ∈ q5.rectangles := by
    rw [hq5]
    simp
  have ho6 : RectOverlap r5 r6 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r5, r6, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q6 := appendRect q5 r6 r5 hm6 ho6
  have hq6 : q6.rectangles = [r0, r1, r2, r3, r4, r5, r6] := by
    simpa only [hq5, List.cons_append, List.nil_append] using
      (appendRect_rectangles q5 r6 r5 hm6 ho6)
  have hm7 : r6 ∈ q6.rectangles := by
    rw [hq6]
    simp
  have ho7 : RectOverlap r6 r8 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r6, r8, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q7 := appendRect q6 r8 r6 hm7 ho7
  have hq7 : q7.rectangles = [r0, r1, r2, r3, r4, r5, r6, r8] := by
    simpa only [hq6, List.cons_append, List.nil_append] using
      (appendRect_rectangles q6 r8 r6 hm7 ho7)
  have hm8 : r8 ∈ q7.rectangles := by
    rw [hq7]
    simp
  have ho8 : RectOverlap r8 r7 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r8, r7, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q8 := appendRect q7 r7 r8 hm8 ho8
  have hq8 : q8.rectangles = [r0, r1, r2, r3, r4, r5, r6, r8, r7] := by
    simpa only [hq7, List.cons_append, List.nil_append] using
      (appendRect_rectangles q7 r7 r8 hm8 ho8)
  have hm9 : r6 ∈ q8.rectangles := by
    rw [hq8]
    simp
  have ho9 : RectOverlap r6 r9 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r6, r9, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL]
  let q9 := appendRect q8 r9 r6 hm9 ho9
  have hq9 : q9.rectangles = [r0, r1, r2, r3, r4, r5, r6, r8, r7, r9] := by
    simpa only [hq8, List.cons_append, List.nil_append] using
      (appendRect_rectangles q8 r9 r6 hm9 ho9)
  have he : profileSet (rootYXHostRects o h hh hs L hL) = q9.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] = profileSet q9.rectangles
    rw [hq9]
    apply profileSet_perm
    have perm0 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9] [r0, r1, r2, r3, r4, r5, r6, r8, r7, r9] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))
    exact perm0
  constructor
  · rw [he]
    exact q9.connected_interior
  · rw [he]
    exact q9.regular

noncomputable def rootYXHostProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := rootYXHostRects o h hh hs L hL
  connected_interior := (rootYXHost_profile_laws o h hh hs L hL).1
  regular := (rootYXHost_profile_laws o h hh hs L hL).2

@[simp] theorem rootYXHostProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (rootYXHostProfile o h hh hs L hL).rectangles = rootYXHostRects o h hh hs L hL := rfl

noncomputable def rootYXHostPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := rootYXHostProfile o h hh hs L hL

@[simp] theorem rootYXHostPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (rootYXHostPlate o h hh hs L hL).boxes = rootYXHost o h hh hs L hL := by
  simp only [Plate.boxes, rootYXHostPlate, rootYXHostProfile_rectangles, rootYXHostRects,
    rootYXHost, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def rootYXWedgeRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .z) (-h) (h) (30*h) (32*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (h) (8*h) (21*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem rootYXWedge_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (rootYXWedgeRects o h hh hs L hL))) ∧
      closure (interior (profileSet (rootYXWedgeRects o h hh hs L hL))) = profileSet (rootYXWedgeRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .z) (-h) (h) (30*h) (32*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .z) (h) (8*h) (21*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  let b1 : Rect := rawRect (o .x) (o .z) (0) (2*h) (61*h/2) (63*h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (rootYXWedgeRects o h hh hs L hL) = q1.carrier := by
    change profileSet [r0, r1] = profileSet q1.rectangles
    rw [hq1]
  constructor
  · rw [he]
    exact q1.connected_interior
  · rw [he]
    exact q1.regular

noncomputable def rootYXWedgeProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := rootYXWedgeRects o h hh hs L hL
  connected_interior := (rootYXWedge_profile_laws o h hh hs L hL).1
  regular := (rootYXWedge_profile_laws o h hh hs L hL).2

@[simp] theorem rootYXWedgeProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (rootYXWedgeProfile o h hh hs L hL).rectangles = rootYXWedgeRects o h hh hs L hL := rfl

noncomputable def rootYXWedgePlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .y
  support := o .y + (2*h)
  halfThickness := h
  thickness_pos := hh
  profile := rootYXWedgeProfile o h hh hs L hL

@[simp] theorem rootYXWedgePlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (rootYXWedgePlate o h hh hs L hL).boxes = rootYXWedge o h hh hs L hL := by
  simp only [Plate.boxes, rootYXWedgePlate, rootYXWedgeProfile_rectangles, rootYXWedgeRects,
    rootYXWedge, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.rootYXRootProfile
#print axioms Full.rootYXHostProfile
#print axioms Full.rootYXWedgeProfile

end Gadgets
end Conj1

