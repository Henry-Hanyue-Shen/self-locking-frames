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

noncomputable def positiveXYSenderRects (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (-h) (3/5) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (h) (5*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (1/2) (1) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem positiveXYSender_profile_laws (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (positiveXYSenderRects o h hh hs L hL))) ∧
      closure (interior (profileSet (positiveXYSenderRects o h hh hs L hL))) = profileSet (positiveXYSenderRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (-h) (3/5) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (h) (5*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (1/2) (1) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (positiveXYSenderRects o h hh hs L hL) = q2.carrier := by
    change profileSet [r0, r1, r2] = profileSet q2.rectangles
    rw [hq2]
  constructor
  · rw [he]
    exact q2.connected_interior
  · rw [he]
    exact q2.regular

noncomputable def positiveXYSenderProfile (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : Profile where
  rectangles := positiveXYSenderRects o h hh hs L hL
  connected_interior := (positiveXYSender_profile_laws o h hh hs L hL).1
  regular := (positiveXYSender_profile_laws o h hh hs L hL).2

@[simp] theorem positiveXYSenderProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (positiveXYSenderProfile o h hh hs L hL).rectangles = positiveXYSenderRects o h hh hs L hL := rfl

noncomputable def positiveXYSenderPlate (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := positiveXYSenderProfile o h hh hs L hL

@[simp] theorem positiveXYSenderPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (positiveXYSenderPlate o h hh hs L hL).boxes = positiveXYSender o h hh hs L hL := by
  simp only [Plate.boxes, positiveXYSenderPlate, positiveXYSenderProfile_rectangles, positiveXYSenderRects,
    positiveXYSender, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def positiveXYHostRects (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (L) (-h) (-h/2) (h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem positiveXYHost_profile_laws (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (positiveXYHostRects o h hh hs L hL))) ∧
      closure (interior (profileSet (positiveXYHostRects o h hh hs L hL))) = profileSet (positiveXYHostRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .x) (o .z) (L) (-h) (-h/2) (h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (positiveXYHostRects o h hh hs L hL) = q4.carrier := by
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

noncomputable def positiveXYHostProfile (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : Profile where
  rectangles := positiveXYHostRects o h hh hs L hL
  connected_interior := (positiveXYHost_profile_laws o h hh hs L hL).1
  regular := (positiveXYHost_profile_laws o h hh hs L hL).2

@[simp] theorem positiveXYHostProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (positiveXYHostProfile o h hh hs L hL).rectangles = positiveXYHostRects o h hh hs L hL := rfl

noncomputable def positiveXYHostPlate (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : Plate where
  normal := .y
  support := o .y
  halfThickness := h
  thickness_pos := hh
  profile := positiveXYHostProfile o h hh hs L hL

@[simp] theorem positiveXYHostPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (positiveXYHostPlate o h hh hs L hL).boxes = positiveXYHost o h hh hs L hL := by
  simp only [Plate.boxes, positiveXYHostPlate, positiveXYHostProfile_rectangles, positiveXYHostRects,
    positiveXYHost, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def negativeXYSenderRects (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .z) (-3/5) (h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (-5*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .z) (L) (-1/2) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem negativeXYSender_profile_laws (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (negativeXYSenderRects o h hh hs L hL))) ∧
      closure (interior (profileSet (negativeXYSenderRects o h hh hs L hL))) = profileSet (negativeXYSenderRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .z) (-3/5) (h) (-h) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .z) (-5*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .z) (L) (-1/2) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (negativeXYSenderRects o h hh hs L hL) = q2.carrier := by
    change profileSet [r0, r1, r2] = profileSet q2.rectangles
    rw [hq2]
  constructor
  · rw [he]
    exact q2.connected_interior
  · rw [he]
    exact q2.regular

noncomputable def negativeXYSenderProfile (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : Profile where
  rectangles := negativeXYSenderRects o h hh hs L hL
  connected_interior := (negativeXYSender_profile_laws o h hh hs L hL).1
  regular := (negativeXYSender_profile_laws o h hh hs L hL).2

@[simp] theorem negativeXYSenderProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (negativeXYSenderProfile o h hh hs L hL).rectangles = negativeXYSenderRects o h hh hs L hL := rfl

noncomputable def negativeXYSenderPlate (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : Plate where
  normal := .y
  support := o .y
  halfThickness := h
  thickness_pos := hh
  profile := negativeXYSenderProfile o h hh hs L hL

@[simp] theorem negativeXYSenderPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (negativeXYSenderPlate o h hh hs L hL).boxes = negativeXYSender o h hh hs L hL := by
  simp only [Plate.boxes, negativeXYSenderPlate, negativeXYSenderProfile_rectangles, negativeXYSenderRects,
    negativeXYSender, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.positiveXYSenderProfile
#print axioms Full.positiveXYHostProfile
#print axioms Full.negativeXYSenderProfile

end Gadgets
end Conj1

