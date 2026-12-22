import Mathlib
import Conj1.GadgetsBoxes

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

namespace Full

theorem rootYXRoot_rootYXHost_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (rootYXRoot o h hh hs L hL) (rootYXHost o h hh hs L hL) .posY h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [rootYXRoot, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [rootYXHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-2*h) (-h) (-h) (h) (20*h) (23*h) (by linarith) (by linarith) (by linarith), by simp [rootYXRoot],
        rawBrick o (-h) (h) (-h) (0) (20*h) (21*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (h) (2*h) (-h) (h) (20*h) (23*h) (by linarith) (by linarith) (by linarith), by simp [rootYXRoot],
        rawBrick o (-h) (h) (-h) (0) (20*h) (21*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (-h) (h) (21*h) (22*h) (by linarith) (by linarith) (by linarith), by simp [rootYXRoot],
        rawBrick o (-h) (h) (-2*h) (-h) (20*h) (23*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (-h) (h) (21*h) (22*h) (by linarith) (by linarith) (by linarith), by simp [rootYXRoot],
        rawBrick o (-h) (h) (-h) (0) (22*h) (23*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (L) (6*h) (-h) (h) (21*h) (22*h) (by linarith) (by linarith) (by linarith), by simp [rootYXRoot],
        rawBrick o (-h) (h) (-h) (0) (20*h) (21*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem rootYXWedge_rootYXHost_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (rootYXWedge o h hh hs L hL) (rootYXHost o h hh hs L hL) .posX h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [rootYXWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [rootYXHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith
  · intro d hd t ht hth
    cases d
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (h) (8*h) (h) (3*h) (21*h) (33*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge],
        rawBrick o (-h) (h) (-2*h) (4*h) (29*h) (30*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (3*h) (30*h) (32*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge],
        rawBrick o (-h) (h) (3*h) (4*h) (29*h) (33*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (3*h) (30*h) (32*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge],
        rawBrick o (-h) (h) (0) (h) (29*h) (33*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (3*h) (30*h) (32*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge],
        rawBrick o (-h) (h) (0) (4*h) (32*h) (33*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (-h) (h) (h) (3*h) (30*h) (32*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge],
        rawBrick o (-h) (h) (-2*h) (4*h) (29*h) (30*h) (by linarith) (by linarith) (by linarith), by simp [rootYXHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem rootYXWedge_rootYXRoot_weak (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    OneBlockedWindow (rootYXWedge o h hh hs L hL) (rootYXRoot o h hh hs L hL) .negY h := by
  constructor
  · intro d hd t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [rootYXWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [rootYXRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      cases d <;> try { exact False.elim (hd rfl) }
      all_goals
        simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
          (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith
  · intro t ht hth
    apply (hits_iff _ _ _).mpr
    refine ⟨rawBrick o (h) (8*h) (h) (3*h) (21*h) (33*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge],
      rawBrick o (L) (6*h) (-h) (h) (21*h) (22*h) (by linarith) (by linarith) (by linarith), by simp [rootYXRoot], ?_⟩
    intro a
    cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      (repeat' constructor) <;> linarith

theorem rootYXWedge_extract_rootYXHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Hits (rootYXWedge o h hh hs L hL) (rootYXHost o h hh hs L hL) (Dir.posX.displacement t) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [rootYXWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [rootYXHost, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith

theorem rootYXHost_before_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootYXHost o h hh hs L hL), x .x < o .x + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [rootYXHost, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hh' := hx Axis.x
    norm_num [rawBrick, xyz] at hh' <;> linarith

theorem rootYXWedge_extract_rootYXRoot (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Hits (rootYXWedge o h hh hs L hL) (rootYXRoot o h hh hs L hL) (Dir.posX.displacement t) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [rootYXWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [rootYXRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith

theorem rootYXRoot_before_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootYXRoot o h hh hs L hL), x .x < o .x + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [rootYXRoot, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  all_goals
    have hh' := hx Axis.x
    norm_num [rawBrick, xyz] at hh' <;> linarith

theorem rootYXWedge_forward (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootYXWedge o h hh hs L hL), ∀ t : ℝ, 0 ≤ t →
      x .x + t ≤ o .x + 8*h → x + Dir.posX.displacement t ∈ Solid (rootYXWedge o h hh hs L hL) := by
  rintro x ⟨b, hb, hx⟩ t ht hcap
  simp only [rootYXWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    by_cases hn : x .x + t ≤ o .x + h
    · refine ⟨rawBrick o (-h) (h) (h) (3*h) (30*h) (32*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
    · refine ⟨rawBrick o (h) (8*h) (h) (3*h) (21*h) (33*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (h) (8*h) (h) (3*h) (21*h) (33*h) (by linarith) (by linarith) (by linarith), by simp [rootYXWedge], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith

theorem rootYXWedge_rootYXHost_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYXWedge o h hh hs L hL) (hq : q.boxes = rootYXHost o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using rootYXWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using rootYXHost_before_front o h hh hs L hL

theorem rootYXWedge_rootYXRoot_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYXWedge o h hh hs L hL) (hq : q.boxes = rootYXRoot o h hh hs L hL) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posX (o .x + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using rootYXWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using rootYXRoot_before_front o h hh hs L hL

theorem rootYXRoot_rootYXHost_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYXRoot o h hh hs L hL) (hq : q.boxes = rootYXHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-2*h) (-h) (-h) (h) (20*h) (23*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (-h) (0) (20*h) (21*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, rootYXRoot]) (by simp [hq, rootYXHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem rootYXWedge_rootYXHost_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYXWedge o h hh hs L hL) (hq : q.boxes = rootYXHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (-h) (h) (h) (3*h) (30*h) (32*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (-h) (h) (3*h) (4*h) (29*h) (33*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, rootYXWedge]) (by simp [hq, rootYXHost]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem rootYXWedge_rootYXRoot_weak_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootYXWedge o h hh hs L hL) (hq : q.boxes = rootYXRoot o h hh hs L hL) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply faceContact_of_boxes
    (b := rawBrick o (L) (6*h) (-h) (h) (21*h) (22*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (h) (8*h) (h) (3*h) (21*h) (33*h) (by linarith) (by linarith) (by linarith))
    (by simp [hq, rootYXRoot]) (by simp [hp, rootYXWedge]) .y
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

end Full

#print axioms Full.rootYXWedge_rootYXRoot_weak_face

end Gadgets
end Conj1

