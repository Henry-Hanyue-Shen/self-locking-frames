import Mathlib
import Conj1.BlockAxisPerm
import Conj1.GadgetsIntervals

/-!
# Transport of local ray cores by already-proved signed axis symmetries

This only lifts BlockAxisPerm's point/box/translation equivalences to finite
gadget lists. No coordinate permutation property or direction blocker is
assumed or reproved.
-/

namespace Conj1
namespace BlockGeom
namespace MaskSymmetry

open Gadgets BlockAxisPerm

theorem hits_map (s : Symmetry) (bs cs : List Box) (u : Point) :
    Hits (bs.map (mapBox s)) (cs.map (mapBox s)) (s.point u) ↔ Hits bs cs u := by
  constructor
  · rintro ⟨a, ha, b, hb, y, hy, hz⟩
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    obtain ⟨x, rfl⟩ := s.point_surjective y
    rw [← mapBox_translate, mem_mapBox_open] at hy
    exact ⟨a0, ha0, b0, hb0, x, hy, (mem_mapBox_open s b0 x).mp hz⟩
  · rintro ⟨a, ha, b, hb, x, hx, hy⟩
    refine ⟨mapBox s a, List.mem_map.mpr ⟨a, ha, rfl⟩,
      mapBox s b, List.mem_map.mpr ⟨b, hb, rfl⟩, s.point x, ?_, ?_⟩
    · rw [← mapBox_translate, mem_mapBox_open]
      exact hx
    · exact (mem_mapBox_open s b x).mpr hy

theorem rayCore_map (s : Symmetry) {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : RayCore bs cs e h) :
    RayCore (bs.map (mapBox s)) (cs.map (mapBox s)) (mapDir s e) h := by
  constructor
  · intro t ht
    rw [← map_displacement, hits_map]
    exact H.escape t ht
  · intro d hd t ht hth
    obtain ⟨d0, rfl⟩ := mapDir_surjective s d
    rw [← map_displacement, hits_map]
    exact H.blocked d0 (fun hde => hd (congrArg (mapDir s) hde)) t ht hth

/-- A cap-first form when a known core presents the host as its sender. -/
theorem full_mask_covered_reverse {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : RayCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : BoxesCovered cs p.boxes) (hq : BoxesCovered bs q.boxes)
    (hsafe : ∀ t, 0 < t → t < h → ¬ Collision p q ((-e).displacement t)) :
    F p q = {-e} := by
  have hs : ∀ t, 0 < t → t < h → ¬ Collision q p (e.displacement t) := by
    intro t ht hth hc
    apply hsafe t ht hth
    simpa only [Dir.displacement_neg] using (collision_reverse q p (e.displacement t)).mp hc
  have Hmask := H.full_mask_covered hh q p hq hp hs
  rw [F_reverse q p, Hmask]
  simp

def xyPerm : Equiv.Perm Axis where
  toFun
    | .x => .y
    | .y => .x
    | .z => .z
  invFun
    | .x => .y
    | .y => .x
    | .z => .z
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

def swapXY : Symmetry where
  perm := xyPerm
  flip _ := false

/-- Source y is reflected, so the target point is (-y,x,z). -/
def reflectedSwapXY : Symmetry where
  perm := xyPerm
  flip
    | .y => true
    | _ => false

@[simp] theorem swapXY_posY : mapDir swapXY .posY = .posX := rfl
@[simp] theorem swapXY_posZ : mapDir swapXY .posZ = .posZ := rfl
@[simp] theorem reflectedSwapXY_posY : mapDir reflectedSwapXY .posY = .negX := rfl

#print axioms hits_map
#print axioms rayCore_map
#print axioms full_mask_covered_reverse

end MaskSymmetry
end BlockGeom
end Conj1

