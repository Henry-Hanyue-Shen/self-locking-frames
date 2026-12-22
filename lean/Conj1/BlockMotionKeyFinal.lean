import Mathlib
import Conj1.BlockGeomKeyFront
import Conj1.BlockGeomAssembly
import Conj1.BlockMotionKey

/-!
# The actual final key's complete positive-z removal

Every remaining original plate is classified by its real normal. The route
inputs exclude only the upper key strips at actual key-edge rows/columns;
the fixed root gates and all other stored patches are checked by KeyFront.
The complete binding-model front is then transported through the common
x stretch. Initial noncollision remains an explicit static obligation:
front emptiness alone does not assert that the initial interiors are disjoint.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Route-only exclusion of the upper strips of actual X key neighbours. -/
def KeyXRouteClear (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s) : Prop :=
  ∀ x (hx : (frame.rectangle x).normal = .x),
    ∀ v (hv : (frame.rectangle v).normal = .x), frame.graph.Adj s.key v →
      Disjoint (routes.xRoute x hx).carrier
        (keyFrontStrip (s.xPort s.key v hv).eta (frame.rectangle s.key).support s.h)

/-- Route-only exclusion of the upper strips of actual Y key neighbours. -/
def KeyYRouteClear (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s) : Prop :=
  ∀ y (hy : (frame.rectangle y).normal = .y),
    ∀ v (hv : (frame.rectangle v).normal = .y), frame.graph.Adj s.key v →
      Disjoint (routes.yRoute y hy).carrier
        (keyFrontStrip (s.yPort s.key v hv).xi (frame.rectangle s.key).support s.h)

/-- The real reference family, including all route rectangles and retained
port patches, misses the complete upper front of the original key. -/
theorem actual_reference_key_front (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (q : V) (hqk : q ≠ s.key) :
    Disjoint (FrontRegion (s.referencePlate routes s.key) .posZ)
      (s.referencePlate routes q).solid := by
  rw [s.referencePlate_z routes s.key s.key_normal]
  cases hq : (frame.rectangle q).normal with
  | x =>
    rw [s.referencePlate_x routes q hq]
    exact s.key_front_xPlate q hq (routes.xRoute q hq) (routes.xGates q hq) (hX q hq)
  | y =>
    rw [s.referencePlate_y routes q hq]
    exact s.key_front_yPlate q hq (routes.yRoute q hq) (routes.yGates q hq) (hY q hq)
  | z =>
    rw [s.referencePlate_z routes q hq]
    exact s.key_front_other_cap q hqk

/-- The actual final key's closed front, transported by the same coordinate
homeomorphism as every remaining plate. No rigid x-translation is used. -/
theorem actual_final_key_front (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (q : V) (hqk : q ≠ s.key) :
    Disjoint (FrontRegion (s.finalPlate routes s.key) .posZ)
      (s.finalPlate routes q).solid := by
  change Disjoint
    (FrontRegion (stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
      (s.referencePlate routes s.key)) .posZ)
    (stretchPlate (s.axisMin .x-2) s.stretchFactor s.stretchFactor_pos
      (s.referencePlate routes q)).solid
  apply (stretchPlate_front_disjoint_iff (s.axisMin .x-2) s.stretchFactor
    s.stretchFactor_pos (s.referencePlate routes s.key) (s.referencePlate routes q)
    (s.referencePlate_inStretchRegion routes s.key)
    (s.referencePlate_inStretchRegion routes q) .posZ (by decide)).mpr
  exact actual_reference_key_front s routes hX hY q hqk

/-- All nonnegative times of the final key's positive-z ray. The separate
static premise includes time zero and is not replaced by front emptiness. -/
theorem actual_final_key_ray (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (hzero : ∀ q, q ≠ s.key →
      ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q) 0) :
    ∀ q, q ≠ s.key → ∀ t : ℝ, 0 ≤ t →
      ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q)
        (Dir.posZ.displacement t) := by
  intro q hqk t ht
  exact frontRegion_disjoint_straight_free (hzero q hqk)
    (actual_final_key_front s routes hX hY q hqk) t ht

/-- B's exact keyPath trace against every remaining actual final plate. -/
theorem actual_final_key_path (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (hzero : ∀ q, q ≠ s.key →
      ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q) 0) :
    ∀ q, q ≠ s.key → ∀ u ∈ keyPath.trace,
      ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q) u := by
  intro q hqk
  exact key_path_free (hzero q hqk) (actual_final_key_front s routes hX hY q hqk)

#print axioms actual_reference_key_front
#print axioms actual_final_key_front
#print axioms actual_final_key_ray
#print axioms actual_final_key_path

end BlockMotion
end Conj1
