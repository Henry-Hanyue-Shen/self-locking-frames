import Mathlib
import Conj1.BlockGeomMaskSubset
import Conj1.GlueGeomCapHosts
import Conj1.GlueGeomCapsBridges
import Conj1.Gadgets

/- -/

namespace Conj1
namespace GlueStaticJoints
namespace CapMasks

open BlockGeom BlockGeom.Caps GlueGeom Gadgets

noncomputable section

def ordinaryDirection {d : Data} : OrdinaryPort d → Dir
  | .xEarlier _ => .negY
  | .zEarlierX _ => .negX
  | .yEarlier _ => .posX
  | .zEarlierY _ => .negX

theorem ordinary_source_rect_mem (d : Data) (c : ℝ) (p : OrdinaryPort d)
    {r : Rect} (hr : r ∈ p.rectangles) :
    r.extrude .z c d.h d.hpos.le ∈ (ordinaryPlate d [p] c).boxes := by
  apply List.mem_map.mpr
  refine ⟨r, ?_, rfl⟩
  simpa [ordinaryPlate, ordinaryRectangles] using List.mem_cons_of_mem (core d) hr

theorem key_source_rect_mem (d : Data) (c : ℝ) (p : KeyPort d)
    {r : Rect} (hr : r ∈ p.rectangles) :
    r.extrude .z c d.h d.hpos.le ∈ (keyPlate d [p] c).boxes := by
  apply List.mem_map.mpr
  refine ⟨r, ?_, rfl⟩
  simpa [keyPlate, keyRectangles] using List.mem_cons_of_mem (core d) hr

theorem patch_rect_mem {h : ℝ} (p : CapHosts.Patch h) (hh : 0 < h)
    {r : Rect} (hr : r ∈ p.profile.rectangles) :
    r.extrude p.normal p.support h hh.le ∈ (p.plate hh).boxes :=
  List.mem_map.mpr ⟨r, hr, rfl⟩

theorem ordinary_mask_subset (d : Data) (c : ℝ) (p : OrdinaryPort d) :
    F (ordinaryPlate d [p] c) ((CapHosts.ordinary d c p).plate d.hpos) ⊆
      {ordinaryDirection p} := by
  cases p with
  | xEarlier p =>
    apply CapAssembly.MaskCore.xEarly_mask_subset d p c
    · intro r hr
      exact ordinary_source_rect_mem d c (.xEarlier p) hr
    · intro i hi
      apply patch_rect_mem
      change ordinaryHostRect .xBeforeZ p.eta c d.h d.hpos d.hsmall i ∈
        (ordinaryHostProfile .xBeforeZ p.eta c d.h d.hpos d.hsmall).rectangles
      rw [ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
  | zEarlierX p =>
    apply CapAssembly.MaskCore.zEarlyX_mask_subset d p c
    · intro r hr
      exact ordinary_source_rect_mem d c (.zEarlierX p) hr
    · intro i hi
      apply patch_rect_mem
      change ordinaryHostRect .zBeforeX p.eta c d.h d.hpos d.hsmall i ∈
        (ordinaryHostProfile .zBeforeX p.eta c d.h d.hpos d.hsmall).rectangles
      rw [ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
  | yEarlier p =>
    apply CapAssembly.MaskY.yEarly_mask_subset d p c
    · intro r hr
      exact ordinary_source_rect_mem d c (.yEarlier p) hr
    · intro i hi
      apply patch_rect_mem
      change ordinaryHostRect .yBeforeZ p.xi c d.h d.hpos d.hsmall i ∈
        (ordinaryHostProfile .yBeforeZ p.xi c d.h d.hpos d.hsmall).rectangles
      rw [ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
  | zEarlierY p =>
    apply CapAssembly.MaskY.zEarlyY_mask_subset d p c
    · intro r hr
      exact ordinary_source_rect_mem d c (.zEarlierY p) hr
    · intro i hi
      apply patch_rect_mem
      change ordinaryHostRect .zBeforeY p.xi c d.h d.hpos d.hsmall i ∈
        (ordinaryHostProfile .zBeforeY p.xi c d.h d.hpos d.hsmall).rectangles
      rw [ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩

theorem rootZ_x_host_core_mem (d : Data) (c : ℝ) (framed : Bool) (p : XPort d)
    (i : Fin 5) (hi : i.val < 3) :
    keyHostRect p.eta c d.h d.hpos d.hsmall i ∈
      (CapHosts.rootZ d c framed (.xHost p)).profile.rectangles := by
  cases framed
  · change _ ∈ (keyHostProfile p.eta c d.h d.hpos d.hsmall).rectangles
    rw [keyHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · fin_cases i <;> norm_num at hi
    all_goals
      simp [CapHosts.rootZ, Full.stdHostRects, keyHostRect,
        keyHostCoordinates, rectangle, rawRect, uv, xyz]

theorem rootZ_y_host_core_mem (d : Data) (c : ℝ) (framed : Bool) (p : YPort d)
    (i : Fin 5) (hi : i.val < 3) :
    keyHostRect p.xi c d.h d.hpos d.hsmall i ∈
      (CapHosts.rootZ d c framed (.yHost p)).profile.rectangles := by
  cases framed
  · change _ ∈ (keyHostProfile p.xi c d.h d.hpos d.hsmall).rectangles
    rw [keyHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · fin_cases i <;> norm_num at hi
    all_goals
      simp [CapHosts.rootZ, Full.rootZYHostRects, keyHostRect,
        keyHostCoordinates, rectangle, rawRect, uv, xyz]

theorem rootZ_mask_subset (d : Data) (c : ℝ) (framed : Bool) (p : KeyPort d) :
    F (keyPlate d [p] c) ((CapHosts.rootZ d c framed p).plate d.hpos) ⊆ {.posZ} := by
  cases p with
  | xHost p =>
    apply CapAssembly.MaskCore.keyX_mask_subset d p c
    · intro r hr
      exact key_source_rect_mem d c (.xHost p) hr
    · intro i hi
      exact patch_rect_mem _ _ (rootZ_x_host_core_mem d c framed p i hi)
  | yHost p =>
    apply CapAssembly.MaskY.keyY_mask_subset d p c
    · intro r hr
      exact key_source_rect_mem d c (.yHost p) hr
    · intro i hi
      exact patch_rect_mem _ _ (rootZ_y_host_core_mem d c framed p i hi)

#print axioms ordinary_mask_subset
#print axioms rootZ_mask_subset

end
end CapMasks
end GlueStaticJoints
end Conj1
