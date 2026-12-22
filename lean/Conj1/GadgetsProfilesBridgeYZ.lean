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

noncomputable def bridgeYZYRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Rect :=
  [rawRect (o .x) (o .z) (-6*s) (-5*s) (-3*h) (3*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-15*s) (-5*s) (-h) (h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-16*s) (-5*s) (-2*h) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-16*s) (-5*s) (h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-16*s-3*lam/5) (-5*s) (-2*h) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-16*s-lam) (-16*s-lam/2) (-1/10) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (h) (2*h) (-1/4) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-23*s/4) (-11*s/2) (-1/4) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .z) (-23*s/4) (2*h) (-1/4) (-6/25) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])]

theorem bridgeYZY_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    IsConnected (interior (profileSet (bridgeYZYRects o h hh hs L hL s lam hsh hlam))) ∧
      closure (interior (profileSet (bridgeYZYRects o h hh hs L hL s lam hsh hlam))) = profileSet (bridgeYZYRects o h hh hs L hL s lam hsh hlam) := by
  let r0 : Rect := rawRect (o .x) (o .z) (-6*s) (-5*s) (-3*h) (3*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r1 : Rect := rawRect (o .x) (o .z) (-15*s) (-5*s) (-h) (h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r2 : Rect := rawRect (o .x) (o .z) (-16*s) (-5*s) (-2*h) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r3 : Rect := rawRect (o .x) (o .z) (-16*s) (-5*s) (h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r4 : Rect := rawRect (o .x) (o .z) (-16*s-3*lam/5) (-5*s) (-2*h) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r5 : Rect := rawRect (o .x) (o .z) (-16*s-lam) (-16*s-lam/2) (-1/10) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r6 : Rect := rawRect (o .x) (o .z) (-2*h) (-h) (-2*h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r7 : Rect := rawRect (o .x) (o .z) (h) (2*h) (-2*h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r8 : Rect := rawRect (o .x) (o .z) (-2*h) (2*h) (-2*h) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r9 : Rect := rawRect (o .x) (o .z) (-2*h) (2*h) (h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r10 : Rect := rawRect (o .x) (o .z) (h) (2*h) (-1/4) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r11 : Rect := rawRect (o .x) (o .z) (-23*s/4) (-11*s/2) (-1/4) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r12 : Rect := rawRect (o .x) (o .z) (-23*s/4) (2*h) (-1/4) (-6/25) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  have ho1 : RectOverlap r0 r1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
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
      norm_num [r0, r2, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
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
      norm_num [r0, r3, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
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
      norm_num [r0, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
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
      norm_num [r4, r5, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q5 := appendRect q4 r5 r4 hm5 ho5
  have hq5 : q5.rectangles = [r0, r1, r2, r3, r4, r5] := by
    simpa only [hq4, List.cons_append, List.nil_append] using
      (appendRect_rectangles q4 r5 r4 hm5 ho5)
  have hm6 : r0 ∈ q5.rectangles := by
    rw [hq5]
    simp
  have ho6 : RectOverlap r0 r11 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r11, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q6 := appendRect q5 r11 r0 hm6 ho6
  have hq6 : q6.rectangles = [r0, r1, r2, r3, r4, r5, r11] := by
    simpa only [hq5, List.cons_append, List.nil_append] using
      (appendRect_rectangles q5 r11 r0 hm6 ho6)
  have hm7 : r11 ∈ q6.rectangles := by
    rw [hq6]
    simp
  have ho7 : RectOverlap r11 r12 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r11, r12, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q7 := appendRect q6 r12 r11 hm7 ho7
  have hq7 : q7.rectangles = [r0, r1, r2, r3, r4, r5, r11, r12] := by
    simpa only [hq6, List.cons_append, List.nil_append] using
      (appendRect_rectangles q6 r12 r11 hm7 ho7)
  have hm8 : r12 ∈ q7.rectangles := by
    rw [hq7]
    simp
  have ho8 : RectOverlap r12 r10 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r12, r10, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q8 := appendRect q7 r10 r12 hm8 ho8
  have hq8 : q8.rectangles = [r0, r1, r2, r3, r4, r5, r11, r12, r10] := by
    simpa only [hq7, List.cons_append, List.nil_append] using
      (appendRect_rectangles q7 r10 r12 hm8 ho8)
  have hm9 : r10 ∈ q8.rectangles := by
    rw [hq8]
    simp
  have ho9 : RectOverlap r10 r7 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r10, r7, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q9 := appendRect q8 r7 r10 hm9 ho9
  have hq9 : q9.rectangles = [r0, r1, r2, r3, r4, r5, r11, r12, r10, r7] := by
    simpa only [hq8, List.cons_append, List.nil_append] using
      (appendRect_rectangles q8 r7 r10 hm9 ho9)
  have hm10 : r10 ∈ q9.rectangles := by
    rw [hq9]
    simp
  have ho10 : RectOverlap r10 r8 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r10, r8, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q10 := appendRect q9 r8 r10 hm10 ho10
  have hq10 : q10.rectangles = [r0, r1, r2, r3, r4, r5, r11, r12, r10, r7, r8] := by
    simpa only [hq9, List.cons_append, List.nil_append] using
      (appendRect_rectangles q9 r8 r10 hm10 ho10)
  have hm11 : r8 ∈ q10.rectangles := by
    rw [hq10]
    simp
  have ho11 : RectOverlap r8 r6 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r8, r6, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q11 := appendRect q10 r6 r8 hm11 ho11
  have hq11 : q11.rectangles = [r0, r1, r2, r3, r4, r5, r11, r12, r10, r7, r8, r6] := by
    simpa only [hq10, List.cons_append, List.nil_append] using
      (appendRect_rectangles q10 r6 r8 hm11 ho11)
  have hm12 : r7 ∈ q11.rectangles := by
    rw [hq11]
    simp
  have ho12 : RectOverlap r7 r9 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r7, r9, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q12 := appendRect q11 r9 r7 hm12 ho12
  have hq12 : q12.rectangles = [r0, r1, r2, r3, r4, r5, r11, r12, r10, r7, r8, r6, r9] := by
    simpa only [hq11, List.cons_append, List.nil_append] using
      (appendRect_rectangles q11 r9 r7 hm12 ho12)
  have he : profileSet (bridgeYZYRects o h hh hs L hL s lam hsh hlam) = q12.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] = profileSet q12.rectangles
    rw [hq12]
    apply profileSet_perm
    have perm0 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12] [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r10, r12] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))))
    have perm1 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r10, r12] [r0, r1, r2, r3, r4, r5, r6, r7, r8, r11, r9, r10, r12] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))))
    have perm2 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r7, r8, r11, r9, r10, r12] [r0, r1, r2, r3, r4, r5, r6, r7, r11, r8, r9, r10, r12] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))
    have perm3 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r7, r11, r8, r9, r10, r12] [r0, r1, r2, r3, r4, r5, r6, r11, r7, r8, r9, r10, r12] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))
    have perm4 : List.Perm [r0, r1, r2, r3, r4, r5, r6, r11, r7, r8, r9, r10, r12] [r0, r1, r2, r3, r4, r5, r11, r6, r7, r8, r9, r10, r12] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))
    have perm5 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r6, r7, r8, r9, r10, r12] [r0, r1, r2, r3, r4, r5, r11, r6, r7, r8, r9, r12, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))))))
    have perm6 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r6, r7, r8, r9, r12, r10] [r0, r1, r2, r3, r4, r5, r11, r6, r7, r8, r12, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))))
    have perm7 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r6, r7, r8, r12, r9, r10] [r0, r1, r2, r3, r4, r5, r11, r6, r7, r12, r8, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))))
    have perm8 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r6, r7, r12, r8, r9, r10] [r0, r1, r2, r3, r4, r5, r11, r6, r12, r7, r8, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))
    have perm9 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r6, r12, r7, r8, r9, r10] [r0, r1, r2, r3, r4, r5, r11, r12, r6, r7, r8, r9, r10] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))
    have perm10 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r12, r6, r7, r8, r9, r10] [r0, r1, r2, r3, r4, r5, r11, r12, r6, r7, r8, r10, r9] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))))))
    have perm11 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r12, r6, r7, r8, r10, r9] [r0, r1, r2, r3, r4, r5, r11, r12, r6, r7, r10, r8, r9] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))))
    have perm12 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r12, r6, r7, r10, r8, r9] [r0, r1, r2, r3, r4, r5, r11, r12, r6, r10, r7, r8, r9] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))))
    have perm13 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r12, r6, r10, r7, r8, r9] [r0, r1, r2, r3, r4, r5, r11, r12, r10, r6, r7, r8, r9] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))
    have perm14 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r12, r10, r6, r7, r8, r9] [r0, r1, r2, r3, r4, r5, r11, r12, r10, r7, r6, r8, r9] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _))))))))))
    have perm15 : List.Perm [r0, r1, r2, r3, r4, r5, r11, r12, r10, r7, r6, r8, r9] [r0, r1, r2, r3, r4, r5, r11, r12, r10, r7, r8, r6, r9] :=
      (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ _)))))))))))
    exact perm0.trans (perm1.trans (perm2.trans (perm3.trans (perm4.trans (perm5.trans (perm6.trans (perm7.trans (perm8.trans (perm9.trans (perm10.trans (perm11.trans (perm12.trans (perm13.trans (perm14.trans (perm15)))))))))))))))
  constructor
  · rw [he]
    exact q12.connected_interior
  · rw [he]
    exact q12.regular

noncomputable def bridgeYZYProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : Profile where
  rectangles := bridgeYZYRects o h hh hs L hL s lam hsh hlam
  connected_interior := (bridgeYZY_profile_laws o h hh hs L hL s lam hsh hlam).1
  regular := (bridgeYZY_profile_laws o h hh hs L hL s lam hsh hlam).2

@[simp] theorem bridgeYZYProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    (bridgeYZYProfile o h hh hs L hL s lam hsh hlam).rectangles = bridgeYZYRects o h hh hs L hL s lam hsh hlam := rfl

noncomputable def bridgeYZYPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : Plate where
  normal := .y
  support := o .y
  halfThickness := h
  thickness_pos := hh
  profile := bridgeYZYProfile o h hh hs L hL s lam hsh hlam

@[simp] theorem bridgeYZYPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    (bridgeYZYPlate o h hh hs L hL s lam hsh hlam).boxes = bridgeYZY o h hh hs L hL s lam hsh hlam := by
  simp only [Plate.boxes, bridgeYZYPlate, bridgeYZYProfile_rectangles, bridgeYZYRects,
    bridgeYZY, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def bridgeYZZRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Rect :=
  [rawRect (o .x) (o .y) (-16*s) (-15*s) (L) (-4*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .y) (-16*s) (-15*s) (-5*h) (3*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .y) (-16*s) (-5*s) (-2*h) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .y) (-16*s) (-5*s) (h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .y) (-16*s) (12*s+6*h) (-4*h) (-3*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .y) (12*s+4*h) (12*s+6*h) (-4*h) (6*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .x) (o .y) (h) (12*s+6*h) (4*h) (6*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])]

theorem bridgeYZZ_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    IsConnected (interior (profileSet (bridgeYZZRects o h hh hs L hL s lam hsh hlam))) ∧
      closure (interior (profileSet (bridgeYZZRects o h hh hs L hL s lam hsh hlam))) = profileSet (bridgeYZZRects o h hh hs L hL s lam hsh hlam) := by
  let r0 : Rect := rawRect (o .x) (o .y) (-16*s) (-15*s) (L) (-4*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r1 : Rect := rawRect (o .x) (o .y) (-16*s) (-15*s) (-5*h) (3*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r2 : Rect := rawRect (o .x) (o .y) (-16*s) (-5*s) (-2*h) (-h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r3 : Rect := rawRect (o .x) (o .y) (-16*s) (-5*s) (h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r4 : Rect := rawRect (o .x) (o .y) (-16*s) (12*s+6*h) (-4*h) (-3*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r5 : Rect := rawRect (o .x) (o .y) (12*s+4*h) (12*s+6*h) (-4*h) (6*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r6 : Rect := rawRect (o .x) (o .y) (h) (12*s+6*h) (4*h) (6*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  have ho1 : RectOverlap r0 r1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, r1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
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
      norm_num [r1, r2, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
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
      norm_num [r1, r3, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q3 := appendRect q2 r3 r1 hm3 ho3
  have hq3 : q3.rectangles = [r0, r1, r2, r3] := by
    simpa only [hq2, List.cons_append, List.nil_append] using
      (appendRect_rectangles q2 r3 r1 hm3 ho3)
  have hm4 : r1 ∈ q3.rectangles := by
    rw [hq3]
    simp
  have ho4 : RectOverlap r1 r4 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r1, r4, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q4 := appendRect q3 r4 r1 hm4 ho4
  have hq4 : q4.rectangles = [r0, r1, r2, r3, r4] := by
    simpa only [hq3, List.cons_append, List.nil_append] using
      (appendRect_rectangles q3 r4 r1 hm4 ho4)
  have hm5 : r4 ∈ q4.rectangles := by
    rw [hq4]
    simp
  have ho5 : RectOverlap r4 r5 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r4, r5, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q5 := appendRect q4 r5 r4 hm5 ho5
  have hq5 : q5.rectangles = [r0, r1, r2, r3, r4, r5] := by
    simpa only [hq4, List.cons_append, List.nil_append] using
      (appendRect_rectangles q4 r5 r4 hm5 ho5)
  have hm6 : r5 ∈ q5.rectangles := by
    rw [hq5]
    simp
  have ho6 : RectOverlap r5 r6 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r5, r6, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  let q6 := appendRect q5 r6 r5 hm6 ho6
  have hq6 : q6.rectangles = [r0, r1, r2, r3, r4, r5, r6] := by
    simpa only [hq5, List.cons_append, List.nil_append] using
      (appendRect_rectangles q5 r6 r5 hm6 ho6)
  have he : profileSet (bridgeYZZRects o h hh hs L hL s lam hsh hlam) = q6.carrier := by
    change profileSet [r0, r1, r2, r3, r4, r5, r6] = profileSet q6.rectangles
    rw [hq6]
  constructor
  · rw [he]
    exact q6.connected_interior
  · rw [he]
    exact q6.regular

noncomputable def bridgeYZZProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : Profile where
  rectangles := bridgeYZZRects o h hh hs L hL s lam hsh hlam
  connected_interior := (bridgeYZZ_profile_laws o h hh hs L hL s lam hsh hlam).1
  regular := (bridgeYZZ_profile_laws o h hh hs L hL s lam hsh hlam).2

@[simp] theorem bridgeYZZProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    (bridgeYZZProfile o h hh hs L hL s lam hsh hlam).rectangles = bridgeYZZRects o h hh hs L hL s lam hsh hlam := rfl

noncomputable def bridgeYZZPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := bridgeYZZProfile o h hh hs L hL s lam hsh hlam

@[simp] theorem bridgeYZZPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    (bridgeYZZPlate o h hh hs L hL s lam hsh hlam).boxes = bridgeYZZ o h hh hs L hL s lam hsh hlam := by
  simp only [Plate.boxes, bridgeYZZPlate, bridgeYZZProfile_rectangles, bridgeYZZRects,
    bridgeYZZ, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

noncomputable def bridgeYZWRects (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Rect :=
  [rawRect (o .y) (o .z) (-h) (h) (-h) (h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam]),
   rawRect (o .y) (o .z) (h) (8*h) (-2*h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])]

theorem bridgeYZW_profile_laws (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    IsConnected (interior (profileSet (bridgeYZWRects o h hh hs L hL s lam hsh hlam))) ∧
      closure (interior (profileSet (bridgeYZWRects o h hh hs L hL s lam hsh hlam))) = profileSet (bridgeYZWRects o h hh hs L hL s lam hsh hlam) := by
  let r0 : Rect := rawRect (o .y) (o .z) (-h) (h) (-h) (h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let r1 : Rect := rawRect (o .y) (o .z) (h) (8*h) (-2*h) (2*h) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  let q0 := GlueGeom.rectangleProfile r0
  have hq0 : q0.rectangles = [r0] := rfl
  have hm1 : r0 ∈ q0.rectangles := by
    rw [hq0]
    simp
  let b1 : Rect := rawRect (o .y) (o .z) (0) (2*h) (-h/2) (h/2) (by linarith only [hh, hs, hL, hsh, hlam]) (by linarith only [hh, hs, hL, hsh, hlam])
  have hl1 : RectOverlap r0 b1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [r0, b1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  have hr1 : RectOverlap b1 r1 := by
    intro j
    fin_cases j <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [b1, r1, rawRect, uv] <;> (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam]
  have hc1 : b1.closed ⊆ r0.closed ∪ r1.closed := by
    intro x hx
    have hx0 := hx 0
    have hx1 := hx 1
    by_cases hm : x 0 ≤ o .y + (h)
    · left
      intro j
      fin_cases j <;> norm_num [b1, r0, r1, rawRect, uv] at hx0 hx1 ⊢ <;>
        (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam, hx0, hx1, hm]
    · right
      intro j
      fin_cases j <;> norm_num [b1, r0, r1, rawRect, uv] at hx0 hx1 ⊢ <;>
        (repeat' constructor) <;> linarith only [hh, hs, hL, hsh, hlam, hx0, hx1, hm]
  let q1 := appendSeamRect q0 r1 r0 b1
    hm1 hl1 hr1 hc1
  have hq1 : q1.rectangles = [r0, r1] := by
    simpa only [hq0, List.cons_append, List.nil_append] using
      (appendSeamRect_rectangles q0 r1 r0 b1 hm1 hl1 hr1 hc1)
  have he : profileSet (bridgeYZWRects o h hh hs L hL s lam hsh hlam) = q1.carrier := by
    change profileSet [r0, r1] = profileSet q1.rectangles
    rw [hq1]
  constructor
  · rw [he]
    exact q1.connected_interior
  · rw [he]
    exact q1.regular

noncomputable def bridgeYZWProfile (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : Profile where
  rectangles := bridgeYZWRects o h hh hs L hL s lam hsh hlam
  connected_interior := (bridgeYZW_profile_laws o h hh hs L hL s lam hsh hlam).1
  regular := (bridgeYZW_profile_laws o h hh hs L hL s lam hsh hlam).2

@[simp] theorem bridgeYZWProfile_rectangles (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    (bridgeYZWProfile o h hh hs L hL s lam hsh hlam).rectangles = bridgeYZWRects o h hh hs L hL s lam hsh hlam := rfl

noncomputable def bridgeYZWPlate (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := bridgeYZWProfile o h hh hs L hL s lam hsh hlam

@[simp] theorem bridgeYZWPlate_boxes (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    (bridgeYZWPlate o h hh hs L hL s lam hsh hlam).boxes = bridgeYZW o h hh hs L hL s lam hsh hlam := by
  simp only [Plate.boxes, bridgeYZWPlate, bridgeYZWProfile_rectangles, bridgeYZWRects,
    bridgeYZW, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  repeat' constructor
  all_goals
    apply box_ext <;> funext a <;> cases a <;> norm_num [Rect.extrude, Axis.tangent, rawRect, uv, rawBrick, xyz] <;> ring

end Full

#print axioms Full.bridgeYZYProfile
#print axioms Full.bridgeYZZProfile
#print axioms Full.bridgeYZWProfile

end Gadgets
end Conj1

