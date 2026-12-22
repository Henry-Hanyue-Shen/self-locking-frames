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

noncomputable def capSlotRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (L) (6*h) (21*h) (22*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-2*h) (-h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (h) (2*h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem capSlot_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (capSlotRects o h hh hs L hL))) ∧
      closure (interior (profileSet (capSlotRects o h hh hs L hL))) = profileSet (capSlotRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (L) (6*h) (21*h) (22*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (-2*h) (-h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .y) (h) (2*h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (capSlotRects o h hh hs L hL) = q2.carrier := by
    change profileSet [r0, r1, r2] = profileSet q2.rectangles
    rw [hq2]
  constructor
  · rw [he]
    exact q2.connected_interior
  · rw [he]
    exact q2.regular

noncomputable def capSlotProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := capSlotRects o h hh hs L hL
  connected_interior := (capSlot_profile_laws o h hh hs L hL).1
  regular := (capSlot_profile_laws o h hh hs L hL).2

@[simp] theorem capSlotProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (capSlotProfile o h hh hs L hL).rectangles = capSlotRects o h hh hs L hL := rfl

noncomputable def capSlotPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := capSlotProfile o h hh hs L hL

@[simp] theorem capSlotPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (capSlotPlate o h hh hs L hL).boxes = capSlot o h hh hs L hL := by
  simp only [Plate.boxes, capSlotPlate, capSlotProfile_rectangles, capSlotRects,
    capSlot, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def finiteSlotRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (-3*h) (6*h) (21*h) (22*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-2*h) (-h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (h) (2*h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-19/20) (-2*h) (21*h) (22*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (-1) (-9/10) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem finiteSlot_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (finiteSlotRects o h hh hs L hL))) ∧
      closure (interior (profileSet (finiteSlotRects o h hh hs L hL))) = profileSet (finiteSlotRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (-3*h) (6*h) (21*h) (22*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (-2*h) (-h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .x) (o .y) (h) (2*h) (20*h) (23*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .x) (o .y) (-19/20) (-2*h) (21*h) (22*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .x) (o .y) (-1) (-9/10) (-1/10) (1/10) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (finiteSlotRects o h hh hs L hL) = q4.carrier := by
    change profileSet [r0, r1, r2, r3, r4] = profileSet q4.rectangles
    rw [hq4]
  constructor
  · rw [he]
    exact q4.connected_interior
  · rw [he]
    exact q4.regular

noncomputable def finiteSlotProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := finiteSlotRects o h hh hs L hL
  connected_interior := (finiteSlot_profile_laws o h hh hs L hL).1
  regular := (finiteSlot_profile_laws o h hh hs L hL).2

@[simp] theorem finiteSlotProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (finiteSlotProfile o h hh hs L hL).rectangles = finiteSlotRects o h hh hs L hL := rfl

noncomputable def finiteSlotPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := finiteSlotProfile o h hh hs L hL

@[simp] theorem finiteSlotPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (finiteSlotPlate o h hh hs L hL).boxes = finiteSlot o h hh hs L hL := by
  simp only [Plate.boxes, finiteSlotPlate, finiteSlotProfile_rectangles, finiteSlotRects,
    finiteSlot, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def slotHostRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (20*h) (23*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (20*h) (21*h) (-h) (0) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (22*h) (23*h) (-h) (0) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (20*h) (21*h) (-1/2) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-1/10) (1/5) (-1) (-9/20) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem slotHost_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (slotHostRects o h hh hs L hL))) ∧
      closure (interior (profileSet (slotHostRects o h hh hs L hL))) = profileSet (slotHostRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (20*h) (23*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (20*h) (21*h) (-h) (0) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (22*h) (23*h) (-h) (0) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .y) (o .z) (20*h) (21*h) (-1/2) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .y) (o .z) (-1/10) (1/5) (-1) (-9/20) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  let b1 : Rect := rawRect (o .y) (o .z) (81*h/4) (83*h/4) (-3*h/2) (-h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
    by_cases hm : x 1 ≤ o .z + (-h)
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
  let b2 : Rect := rawRect (o .y) (o .z) (89*h/4) (91*h/4) (-3*h/2) (-h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
    by_cases hm : x 1 ≤ o .z + (-h)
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
  have he : profileSet (slotHostRects o h hh hs L hL) = q4.carrier := by
    change profileSet [r0, r1, r2, r3, r4] = profileSet q4.rectangles
    rw [hq4]
  constructor
  · rw [he]
    exact q4.connected_interior
  · rw [he]
    exact q4.regular

noncomputable def slotHostProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := slotHostRects o h hh hs L hL
  connected_interior := (slotHost_profile_laws o h hh hs L hL).1
  regular := (slotHost_profile_laws o h hh hs L hL).2

@[simp] theorem slotHostProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (slotHostProfile o h hh hs L hL).rectangles = slotHostRects o h hh hs L hL := rfl

noncomputable def slotHostPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := slotHostProfile o h hh hs L hL

@[simp] theorem slotHostPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (slotHostPlate o h hh hs L hL).boxes = slotHost o h hh hs L hL := by
  simp only [Plate.boxes, slotHostPlate, slotHostProfile_rectangles, slotHostRects,
    slotHost, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def stdWedgeRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .x) (o .y) (-h) (h) (30*h) (32*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .x) (o .y) (h) (8*h) (21*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem stdWedge_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (stdWedgeRects o h hh hs L hL))) ∧
      closure (interior (profileSet (stdWedgeRects o h hh hs L hL))) = profileSet (stdWedgeRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .x) (o .y) (-h) (h) (30*h) (32*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .x) (o .y) (h) (8*h) (21*h) (33*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  let b1 : Rect := rawRect (o .x) (o .y) (0) (2*h) (61*h/2) (63*h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
  have he : profileSet (stdWedgeRects o h hh hs L hL) = q1.carrier := by
    change profileSet [r0, r1] = profileSet q1.rectangles
    rw [hq1]
  constructor
  · rw [he]
    exact q1.connected_interior
  · rw [he]
    exact q1.regular

noncomputable def stdWedgeProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := stdWedgeRects o h hh hs L hL
  connected_interior := (stdWedge_profile_laws o h hh hs L hL).1
  regular := (stdWedge_profile_laws o h hh hs L hL).2

@[simp] theorem stdWedgeProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (stdWedgeProfile o h hh hs L hL).rectangles = stdWedgeRects o h hh hs L hL := rfl

noncomputable def stdWedgePlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .z
  support := o .z + 2*h
  halfThickness := h
  thickness_pos := hh
  profile := stdWedgeProfile o h hh hs L hL

@[simp] theorem stdWedgePlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (stdWedgePlate o h hh hs L hL).boxes = stdWedge o h hh hs L hL := by
  simp only [Plate.boxes, stdWedgePlate, stdWedgeProfile_rectangles, stdWedgeRects,
    stdWedge, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def stdHostRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : List Rect :=
  [rawRect (o .y) (o .z) (20*h) (23*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (20*h) (21*h) (-h) (0) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (22*h) (23*h) (-h) (0) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (20*h) (21*h) (-1/2) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (-1/10) (1/5) (-1) (-9/20) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (22*h) (30*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (29*h) (30*h) (-2*h) (4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (32*h) (33*h) (0) (4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (29*h) (33*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL]),
   rawRect (o .y) (o .z) (29*h) (33*h) (3*h) (4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])]

theorem stdHost_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    IsConnected (interior (profileSet (stdHostRects o h hh hs L hL))) ∧
      closure (interior (profileSet (stdHostRects o h hh hs L hL))) = profileSet (stdHostRects o h hh hs L hL) := by
  let r0 : Rect := rawRect (o .y) (o .z) (20*h) (23*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r1 : Rect := rawRect (o .y) (o .z) (20*h) (21*h) (-h) (0) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r2 : Rect := rawRect (o .y) (o .z) (22*h) (23*h) (-h) (0) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r3 : Rect := rawRect (o .y) (o .z) (20*h) (21*h) (-1/2) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r4 : Rect := rawRect (o .y) (o .z) (-1/10) (1/5) (-1) (-9/20) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r5 : Rect := rawRect (o .y) (o .z) (22*h) (30*h) (-2*h) (-h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r6 : Rect := rawRect (o .y) (o .z) (29*h) (30*h) (-2*h) (4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r7 : Rect := rawRect (o .y) (o .z) (32*h) (33*h) (0) (4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r8 : Rect := rawRect (o .y) (o .z) (29*h) (33*h) (0) (h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let r9 : Rect := rawRect (o .y) (o .z) (29*h) (33*h) (3*h) (4*h) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  let b1 : Rect := rawRect (o .y) (o .z) (81*h/4) (83*h/4) (-3*h/2) (-h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
    by_cases hm : x 1 ≤ o .z + (-h)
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
  let b2 : Rect := rawRect (o .y) (o .z) (89*h/4) (91*h/4) (-3*h/2) (-h/2) (by linarith only [hh, hs, hL]) (by linarith only [hh, hs, hL])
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
    by_cases hm : x 1 ≤ o .z + (-h)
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
  have he : profileSet (stdHostRects o h hh hs L hL) = q9.carrier := by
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

noncomputable def stdHostProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Profile where
  rectangles := stdHostRects o h hh hs L hL
  connected_interior := (stdHost_profile_laws o h hh hs L hL).1
  regular := (stdHost_profile_laws o h hh hs L hL).2

@[simp] theorem stdHostProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (stdHostProfile o h hh hs L hL).rectangles = stdHostRects o h hh hs L hL := rfl

noncomputable def stdHostPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := stdHostProfile o h hh hs L hL

@[simp] theorem stdHostPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    (stdHostPlate o h hh hs L hL).boxes = stdHost o h hh hs L hL := by
  simp only [Plate.boxes, stdHostPlate, stdHostProfile_rectangles, stdHostRects,
    stdHost, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.capSlotProfile
#print axioms Full.finiteSlotProfile
#print axioms Full.slotHostProfile
#print axioms Full.stdWedgeProfile
#print axioms Full.stdHostProfile

end Gadgets
end Conj1

