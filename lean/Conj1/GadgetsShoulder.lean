import Mathlib
import Conj1.GadgetsIntervals

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

def tSender5 (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 1 5 (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num)]

def negativeTSender5 (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-5) (-1) (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)]

theorem tSender5_tReceiver_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (tSender5 o h hh) (tReceiver o h hh) .posX h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [tSender5, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [tReceiver, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 1 5 (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender5],
        brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender5],
        brick o h hh (-1) 1 1 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender5],
        brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender5],
        brick o h hh (-1) 1 (-2) 2 1 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender5],
        brick o h hh (-1) 1 (-2) 2 (-2) (-1) (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem negativeTSender5_tReceiver_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (negativeTSender5 o h hh) (tReceiver o h hh) .negX h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [negativeTSender5, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [tReceiver, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-5) (-1) (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender5],
        brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender5],
        brick o h hh (-1) 1 1 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender5],
        brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender5],
        brick o h hh (-1) 1 (-2) 2 1 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender5],
        brick o h hh (-1) 1 (-2) 2 (-2) (-1) (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem tSender5_tReceiver_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = tSender5 o h hh)
    (hq : q.boxes = tReceiver o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh (-1) 1 1 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, tSender5]) (by simp [hq, tReceiver]) .y
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem negativeTSender5_tReceiver_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = negativeTSender5 o h hh)
    (hq : q.boxes = tReceiver o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh (-5) (-1) (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, negativeTSender5]) (by simp [hq, tReceiver]) .x
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith

#print axioms tSender5_tReceiver_rays
#print axioms negativeTSender5_tReceiver_rays

end Gadgets
end Conj1

