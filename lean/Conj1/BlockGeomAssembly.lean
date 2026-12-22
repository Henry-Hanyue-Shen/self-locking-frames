import Mathlib
import Conj1.BlockGeomHosts
import Conj1.BlockGeomStretch

/- -/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

structure HostRoutes (s : Setup frame) where
  xRoute : ∀ x, (frame.rectangle x).normal = .x → Profile
  yRoute : ∀ y, (frame.rectangle y).normal = .y → Profile
  xGates : ∀ x hx p, p ∈ s.xPatches x hx → p.gate.closed ⊆ (xRoute x hx).carrier
  yGates : ∀ y hy p, p ∈ s.yPatches y hy → p.gate.closed ⊆ (yRoute y hy).carrier

def Setup.referencePlate (s : Setup frame) (routes : HostRoutes s) (v : V) : Plate :=
  if hx : (frame.rectangle v).normal = .x then
    s.xPlate v hx (routes.xRoute v hx) (routes.xGates v hx)
  else if hy : (frame.rectangle v).normal = .y then
    s.yPlate v hy (routes.yRoute v hy) (routes.yGates v hy)
  else s.plate v

@[simp] theorem Setup.referencePlate_x (s : Setup frame) (routes : HostRoutes s)
    (v : V) (hv : (frame.rectangle v).normal = .x) :
    s.referencePlate routes v = s.xPlate v hv (routes.xRoute v hv) (routes.xGates v hv) := by
  simp [Setup.referencePlate, hv]

@[simp] theorem Setup.referencePlate_y (s : Setup frame) (routes : HostRoutes s)
    (v : V) (hv : (frame.rectangle v).normal = .y) :
    s.referencePlate routes v = s.yPlate v hv (routes.yRoute v hv) (routes.yGates v hv) := by
  simp [Setup.referencePlate, hv]

@[simp] theorem Setup.referencePlate_z (s : Setup frame) (routes : HostRoutes s)
    (v : V) (hv : (frame.rectangle v).normal = .z) :
    s.referencePlate routes v = s.plate v := by
  simp [Setup.referencePlate, hv]

@[simp] theorem Setup.referencePlate_normal (s : Setup frame) (routes : HostRoutes s)
    (v : V) : (s.referencePlate routes v).normal = (frame.rectangle v).normal := by
  cases hn : (frame.rectangle v).normal with
  | x => rw [s.referencePlate_x routes v hn]; rfl
  | y => rw [s.referencePlate_y routes v hn]; rfl
  | z => rw [s.referencePlate_z routes v hn]; rfl

@[simp] theorem Setup.referencePlate_support (s : Setup frame) (routes : HostRoutes s)
    (v : V) : (s.referencePlate routes v).support = (frame.rectangle v).support := by
  unfold Setup.referencePlate
  split
  · rfl
  · split <;> rfl

@[simp] theorem Setup.referencePlate_thickness (s : Setup frame) (routes : HostRoutes s)
    (v : V) : (s.referencePlate routes v).halfThickness = s.h := by
  unfold Setup.referencePlate
  split
  · rfl
  · split <;> rfl

theorem Setup.referencePlate_inStretchRegion (s : Setup frame) (routes : HostRoutes s)
    (v : V) : InStretchRegion (s.axisMin .x-2) (s.referencePlate routes v) := by
  intro hn
  rw [s.referencePlate_normal routes v] at hn
  rw [s.referencePlate_support routes v, s.referencePlate_thickness routes v]
  have hmin := s.min_le_support .x v hn
  linarith [s.hsmall]

def Setup.Delta (s : Setup frame) : ℝ := s.axisMax .x - s.axisMin .x + 1

theorem Setup.Delta_pos (s : Setup frame) : 0 < s.Delta := by
  unfold Setup.Delta
  linarith [s.min_le_max .x]

def Setup.stretchFactor (s : Setup frame) : ℝ := s.Delta/(12*s.h)

theorem Setup.stretchFactor_pos (s : Setup frame) : 0 < s.stretchFactor :=
  div_pos s.Delta_pos (mul_pos (by norm_num) s.hpos)

theorem Setup.stretchFactor_ge_one (s : Setup frame) : 1 ≤ s.stretchFactor := by
  unfold Setup.stretchFactor
  apply (le_div_iff₀ (mul_pos (by norm_num) s.hpos)).mpr
  unfold Setup.Delta
  linarith [s.min_le_max .x, s.hsmall]

theorem Setup.stretchFactor_mul_delta (s : Setup frame) :
    s.stretchFactor*(12*s.h) = s.Delta := by
  unfold Setup.stretchFactor
  exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) s.hpos))

def Setup.finalPlate (s : Setup frame) (routes : HostRoutes s) (v : V) : Plate :=
  stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos (s.referencePlate routes v)

@[simp] theorem Setup.finalPlate_normal (s : Setup frame) (routes : HostRoutes s)
    (v : V) : (s.finalPlate routes v).normal = (frame.rectangle v).normal :=
  s.referencePlate_normal routes v

@[simp] theorem Setup.finalPlate_support (s : Setup frame) (routes : HostRoutes s)
    (v : V) : (s.finalPlate routes v).support = (frame.rectangle v).support :=
  s.referencePlate_support routes v

@[simp] theorem Setup.finalPlate_thickness (s : Setup frame) (routes : HostRoutes s)
    (v : V) : (s.finalPlate routes v).halfThickness = s.h :=
  s.referencePlate_thickness routes v

theorem Setup.finalPlate_solid (s : Setup frame) (routes : HostRoutes s) (v : V) :
    (s.finalPlate routes v).solid =
      xStretch (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos ''
        (s.referencePlate routes v).solid :=
  stretchPlate_solid _ _ _ _ (s.referencePlate_inStretchRegion routes v)

theorem Setup.finalPlate_touching_iff (s : Setup frame) (routes : HostRoutes s) (v w : V) :
    Touching (s.finalPlate routes v) (s.finalPlate routes w) ↔
      Touching (s.referencePlate routes v) (s.referencePlate routes w) :=
  stretchPlate_touching_iff _ _ _ _ _
    (s.referencePlate_inStretchRegion routes v) (s.referencePlate_inStretchRegion routes w)

theorem Setup.finalPlate_faceContact_iff (s : Setup frame) (routes : HostRoutes s) (v w : V) :
    FaceContact (s.finalPlate routes v) (s.finalPlate routes w) ↔
      FaceContact (s.referencePlate routes v) (s.referencePlate routes w) :=
  stretchPlate_faceContact_iff _ _ _ _ _
    (s.referencePlate_inStretchRegion routes v) (s.referencePlate_inStretchRegion routes w)

theorem Setup.finalPlate_F (s : Setup frame) (routes : HostRoutes s) (v w : V) :
    F (s.finalPlate routes v) (s.finalPlate routes w) =
      F (s.referencePlate routes v) (s.referencePlate routes w) :=
  stretchPlate_F _ _ _ _ _
    (s.referencePlate_inStretchRegion routes v) (s.referencePlate_inStretchRegion routes w)

#print axioms Setup.referencePlate
#print axioms Setup.finalPlate
#print axioms Setup.finalPlate_F

end

end CapAssembly
end BlockGeom
end Conj1
