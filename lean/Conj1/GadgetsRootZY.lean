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

theorem rootZYRoot_rootZYHost_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (rootZYRoot o h hh hs L hL) (rootZYHost o h hh hs L hL) .posZ h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [rootZYRoot, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [rootZYHost, List.mem_cons, List.not_mem_nil, or_false] at hc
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
      refine ⟨rawBrick o (21*h) (22*h) (L) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootZYRoot],
        rawBrick o (22*h) (23*h) (-h) (h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (21*h) (22*h) (L) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootZYRoot],
        rawBrick o (20*h) (21*h) (-h) (h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (20*h) (23*h) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootZYRoot],
        rawBrick o (20*h) (21*h) (-h) (h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (20*h) (23*h) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootZYRoot],
        rawBrick o (20*h) (21*h) (-h) (h) (-h) (0) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (21*h) (22*h) (L) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootZYRoot],
        rawBrick o (20*h) (23*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem rootZYWedge_rootZYHost_window (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    WindowCore (rootZYWedge o h hh hs L hL) (rootZYHost o h hh hs L hL) .posY h := by
  constructor
  · intro t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [rootZYWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [rootZYHost, List.mem_cons, List.not_mem_nil, or_false] at hc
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
      refine ⟨rawBrick o (30*h) (32*h) (-h) (h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge],
        rawBrick o (32*h) (33*h) (-h) (h) (0) (4*h) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (30*h) (32*h) (-h) (h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge],
        rawBrick o (29*h) (30*h) (-h) (h) (-2*h) (4*h) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (21*h) (33*h) (h) (8*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge],
        rawBrick o (29*h) (30*h) (-h) (h) (-2*h) (4*h) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (30*h) (32*h) (-h) (h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge],
        rawBrick o (29*h) (33*h) (-h) (h) (3*h) (4*h) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨rawBrick o (30*h) (32*h) (-h) (h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge],
        rawBrick o (29*h) (33*h) (-h) (h) (0) (h) (by linarith) (by linarith) (by linarith), by simp [rootZYHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
        (repeat' constructor) <;> linarith

theorem rootZYWedge_rootZYRoot_weak (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    OneBlockedWindow (rootZYWedge o h hh hs L hL) (rootZYRoot o h hh hs L hL) .negZ h := by
  constructor
  · intro d hd t ht hth
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [rootZYWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [rootZYRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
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
    refine ⟨rawBrick o (21*h) (33*h) (h) (8*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge],
      rawBrick o (21*h) (22*h) (L) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith), by simp [rootZYRoot], ?_⟩
    intro a
    cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
      norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      (repeat' constructor) <;> linarith

theorem rootZYWedge_extract_rootZYHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Hits (rootZYWedge o h hh hs L hL) (rootZYHost o h hh hs L hL) (Dir.posY.displacement t) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [rootZYWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [rootZYHost, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith

theorem rootZYHost_before_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootZYHost o h hh hs L hL), x .y < o .y + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [rootZYHost, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have hh' := hx Axis.y
    norm_num [rawBrick, xyz] at hh' <;> linarith

theorem rootZYWedge_extract_rootZYRoot (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Hits (rootZYWedge o h hh hs L hL) (rootZYRoot o h hh hs L hL) (Dir.posY.displacement t) := by
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  simp only [rootZYWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  all_goals
    simp only [rootZYRoot, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
  all_goals
    have hx := hv Axis.x
    have hy := hv Axis.y
    have hz := hv Axis.z
    simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
      (norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;> norm_num [rawBrick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz) <;> linarith

theorem rootZYRoot_before_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootZYRoot o h hh hs L hL), x .y < o .y + 8*h := by
  rintro x ⟨b, hb, hx⟩
  simp only [rootZYRoot, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  all_goals
    have hh' := hx Axis.y
    norm_num [rawBrick, xyz] at hh' <;> linarith

theorem rootZYWedge_forward (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    ∀ x ∈ Solid (rootZYWedge o h hh hs L hL), ∀ t : ℝ, 0 ≤ t →
      x .y + t ≤ o .y + 8*h → x + Dir.posY.displacement t ∈ Solid (rootZYWedge o h hh hs L hL) := by
  rintro x ⟨b, hb, hx⟩ t ht hcap
  simp only [rootZYWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    by_cases hn : x .y + t ≤ o .y + h
    · refine ⟨rawBrick o (30*h) (32*h) (-h) (h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
    · refine ⟨rawBrick o (21*h) (33*h) (h) (8*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge], ?_⟩
      intro a
      cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith
  · have hxX := hx Axis.x
    have hxY := hx Axis.y
    have hxZ := hx Axis.z
    refine ⟨rawBrick o (21*h) (33*h) (h) (8*h) (h) (3*h) (by linarith) (by linarith) (by linarith), by simp [rootZYWedge], ?_⟩
    intro a
    cases a <;> norm_num [Box.closed, rawBrick, xyz, Dir.displacement,
      Dir.vec, Dir.axis, Dir.sign] at * <;> (repeat' constructor) <;> linarith

theorem rootZYWedge_rootZYHost_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootZYWedge o h hh hs L hL) (hq : q.boxes = rootZYHost o h hh hs L hL) :
    Disjoint (FrontRegion p .posY) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posY (o .y + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using rootZYWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using rootZYHost_before_front o h hh hs L hL

theorem rootZYWedge_rootZYRoot_front (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootZYWedge o h hh hs L hL) (hq : q.boxes = rootZYRoot o h hh hs L hL) :
    Disjoint (FrontRegion p .posY) q.solid := by
  apply frontRegion_disjoint_of_upper p q .posY (o .y + 8*h) rfl
  · simpa only [Plate.solid, Solid, hp, Dir.axis] using rootZYWedge_forward o h hh hs L hL
  · simpa only [Plate.solid, Solid, hq, Dir.axis] using rootZYRoot_before_front o h hh hs L hL

theorem rootZYRoot_rootZYHost_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootZYRoot o h hh hs L hL) (hq : q.boxes = rootZYHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (21*h) (22*h) (L) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (22*h) (23*h) (-h) (h) (-h) (0) (by linarith) (by linarith) (by linarith))
    (by simp [hp, rootZYRoot]) (by simp [hq, rootZYHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem rootZYWedge_rootZYHost_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootZYWedge o h hh hs L hL) (hq : q.boxes = rootZYHost o h hh hs L hL) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := rawBrick o (30*h) (32*h) (-h) (h) (h) (3*h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (32*h) (33*h) (-h) (h) (0) (4*h) (by linarith) (by linarith) (by linarith))
    (by simp [hp, rootZYWedge]) (by simp [hq, rootZYHost]) .x
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem rootZYWedge_rootZYRoot_weak_face (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (p q : Plate)
    (hp : p.boxes = rootZYWedge o h hh hs L hL) (hq : q.boxes = rootZYRoot o h hh hs L hL) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply faceContact_of_boxes
    (b := rawBrick o (21*h) (22*h) (L) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)) (c := rawBrick o (21*h) (33*h) (h) (8*h) (h) (3*h) (by linarith) (by linarith) (by linarith))
    (by simp [hq, rootZYRoot]) (by simp [hp, rootZYWedge]) .z
  · dsimp [rawBrick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [rawBrick, xyz] <;>
        (repeat' constructor) <;> linarith

end Full

#print axioms Full.rootZYWedge_rootZYRoot_weak_face

end Gadgets
end Conj1

