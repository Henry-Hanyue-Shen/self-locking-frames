import Mathlib
import Conj1.GlueStaticJointsCapMasksLocal
import Conj1.BlockGeomMaskSymmetry

/-! The root-Y/Z blocker core, transported by an actual cyclic axis
permutation. The cap may omit the auxiliary frame; its three receiving
rectangles are always retained. No frame is invented in the plain branch. -/

namespace Conj1
namespace GlueStaticJoints
namespace CapMasks

open BlockGeom BlockGeom.Caps GlueGeom Gadgets BlockAxisPerm

noncomputable section

def rootYCycle : Equiv.Perm Axis where
  toFun | .x => .z | .y => .x | .z => .y
  invFun | .x => .y | .y => .z | .z => .x
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

def rootYRotation : Symmetry where
  perm := rootYCycle
  flip _ := false

@[simp] theorem rootYRotation_posZ : mapDir rootYRotation .posZ = .posY := rfl

def rootYCap (d : Data) (c : ℝ) (p : YPort d) (framed : Bool) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := GlobalCaps.rootYProfile d p framed

theorem rootYCap_host_mem (d : Data) (c : ℝ) (p : YPort d) (framed : Bool)
    {r : Rect} (hr : r ∈ GlobalCaps.hostRects d p framed) :
    r.extrude .z c d.h d.hpos.le ∈ (rootYCap d c p framed).boxes := by
  apply List.mem_map.mpr
  refine ⟨r, ?_, rfl⟩
  change r ∈ (GlobalCaps.rootYProfile d p framed).rectangles
  rw [GlobalCaps.rootYProfile_rectangles]
  exact List.mem_cons_of_mem _ hr

theorem rootY_base_mem (d : Data) (p : YPort d) (framed : Bool) :
    GlobalCaps.rootYBase d p ∈ GlobalCaps.hostRects d p framed := by
  cases framed <;> simp [GlobalCaps.hostRects, GlobalCaps.plainHostRects,
    GlobalCaps.framedHostRects, Full.rootYZHostRects, GlobalCaps.rootYBase, xyz]

theorem rootY_left_mem (d : Data) (p : YPort d) (framed : Bool) :
    GlobalCaps.rootYLeft d p ∈ GlobalCaps.hostRects d p framed := by
  cases framed <;> simp [GlobalCaps.hostRects, GlobalCaps.plainHostRects,
    GlobalCaps.framedHostRects, Full.rootYZHostRects, GlobalCaps.rootYLeft, xyz]

theorem rootY_right_mem (d : Data) (p : YPort d) (framed : Bool) :
    GlobalCaps.rootYRight d p ∈ GlobalCaps.hostRects d p framed := by
  cases framed <;> simp [GlobalCaps.hostRects, GlobalCaps.plainHostRects,
    GlobalCaps.framedHostRects, Full.rootYZHostRects, GlobalCaps.rootYRight, xyz]

theorem rootY_receiver_covered (d : Data) (c : ℝ) (p : YPort d) (framed : Bool) :
    BoxesCovered ((slotReceiver (xyz c p.xi p.b) d.h d.hpos).map
      (BlockAxisPerm.mapBox rootYRotation)) (rootYCap d c p framed).boxes := by
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  simp only [slotReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb0
  rcases hb0 with rfl | rfl | rfl
  · refine ⟨(GlobalCaps.rootYBase d p).extrude .z c d.h d.hpos.le,
      rootYCap_host_mem d c p framed (rootY_base_mem d p framed), ?_⟩
    intro a
    cases a <;>
      norm_num [GlobalCaps.rootYBase, rawRect, uv, Rect.extrude, Axis.tangent,
        brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, rootYRotation, rootYCycle] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(GlobalCaps.rootYLeft d p).extrude .z c d.h d.hpos.le,
      rootYCap_host_mem d c p framed (rootY_left_mem d p framed), ?_⟩
    intro a
    cases a <;>
      norm_num [GlobalCaps.rootYLeft, rawRect, uv, Rect.extrude, Axis.tangent,
        brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, rootYRotation, rootYCycle] <;>
      (repeat' constructor) <;> linarith
  · refine ⟨(GlobalCaps.rootYRight d p).extrude .z c d.h d.hpos.le,
      rootYCap_host_mem d c p framed (rootY_right_mem d p framed), ?_⟩
    intro a
    cases a <;>
      norm_num [GlobalCaps.rootYRight, rawRect, uv, Rect.extrude, Axis.tangent,
        brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, rootYRotation, rootYCycle] <;>
      (repeat' constructor) <;> linarith

theorem rootY_sender_covered (d : Data) (c : ℝ) (p : YPort d) :
    BoxesCovered ((slotSender (xyz c p.xi p.b) d.h d.hpos).map
      (BlockAxisPerm.mapBox rootYRotation)) ((CapHosts.rootY d c p).plate d.hpos).boxes := by
  intro b hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  simp only [slotSender, List.mem_cons, List.not_mem_nil, or_false] at hb0
  rcases hb0 with rfl | rfl | rfl
  · let r := rawRect p.xi c (21*d.h) (22*d.h) (-3*d.h) (6*d.h)
      (by linarith [d.hpos]) (by linarith [d.hpos])
    refine ⟨r.extrude .y p.b d.h d.hpos.le, ?_, ?_⟩
    · apply patch_rect_mem
      simp [CapHosts.rootY, Full.rootYZRootRects, r, xyz]
    · intro a
      cases a <;>
        norm_num [r, rawRect, uv, Rect.extrude, Axis.tangent,
          brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, rootYRotation, rootYCycle] <;>
        (repeat' constructor) <;> linarith
  · let r := rawRect p.xi c (20*d.h) (23*d.h) (-2*d.h) (-d.h)
      (by linarith [d.hpos]) (by linarith [d.hpos])
    refine ⟨r.extrude .y p.b d.h d.hpos.le, ?_, ?_⟩
    · apply patch_rect_mem
      simp [CapHosts.rootY, Full.rootYZRootRects, r, xyz]
    · intro a
      cases a <;>
        norm_num [r, rawRect, uv, Rect.extrude, Axis.tangent,
          brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, rootYRotation, rootYCycle] <;>
        (repeat' constructor) <;> linarith
  · let r := rawRect p.xi c (20*d.h) (23*d.h) (d.h) (2*d.h)
      (by linarith [d.hpos]) (by linarith [d.hpos])
    refine ⟨r.extrude .y p.b d.h d.hpos.le, ?_, ?_⟩
    · apply patch_rect_mem
      simp [CapHosts.rootY, Full.rootYZRootRects, r, xyz]
    · intro a
      cases a <;>
        norm_num [r, rawRect, uv, Rect.extrude, Axis.tangent,
          brick, xyz, BlockAxisPerm.mapBox, SignedPerm.lower, SignedPerm.upper, rootYRotation, rootYCycle] <;>
        (repeat' constructor) <;> linarith

theorem rootY_mask_subset (d : Data) (c : ℝ) (p : YPort d) (framed : Bool) :
    F (rootYCap d c p framed) ((CapHosts.rootY d c p).plate d.hpos) ⊆ {.negY} := by
  exact BlockGeom.MaskSubset.mask_subset_covered_reverse
    (MaskSymmetry.rayCore_map rootYRotation
      (slotSender_slotReceiver_rays (xyz c p.xi p.b) d.h d.hpos))
    d.hpos _ _ (rootY_receiver_covered d c p framed) (rootY_sender_covered d c p)

#print axioms rootY_receiver_covered
#print axioms rootY_sender_covered
#print axioms rootY_mask_subset

end
end CapMasks
end GlueStaticJoints
end Conj1
