import Mathlib
import Conj1.BlockGeomKeySafety
import Conj1.BlockGeomAssembly

/-!
# Uniform initial-key safety for the actual reference and stretched families

These interfaces discharge the static hzero input of BlockMotionKeyFinal.
They do not import the motion/key-final modules, assume masks, or construct a
second front theorem. Every additional input is an explicit route height bound.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Every X route is low inside every real key-X neighbor window. -/
def KeyXRouteLow (s : Setup frame) (routes : HostRoutes s) : Prop :=
  ∀ x (hx : (frame.rectangle x).normal = .x),
    ∀ v (hv : (frame.rectangle v).normal = .x), frame.graph.Adj s.key v →
      ∀ u ∈ (routes.xRoute x hx).carrier, (s.xPort s.key v hv).eta-1 ≤ u 0 →
        u 0 ≤ (s.xPort s.key v hv).eta+1 →
        u 1 ≤ (frame.rectangle s.key).support-1/2

/-- Every Y route is low inside every real key-Y neighbor window. -/
def KeyYRouteLow (s : Setup frame) (routes : HostRoutes s) : Prop :=
  ∀ y (hy : (frame.rectangle y).normal = .y),
    ∀ v (hv : (frame.rectangle v).normal = .y), frame.graph.Adj s.key v →
      ∀ u ∈ (routes.yRoute y hy).carrier, (s.yPort s.key v hv).xi-1 ≤ u 0 →
        u 0 ≤ (s.yPort s.key v hv).xi+1 →
        u 1 ≤ (frame.rectangle s.key).support-1/2

/-- Uniform reference-family initial safety. The z-normal case uses the
strictly disjoint actual cap profiles, independent of their support order. -/
theorem Setup.reference_key_initial_noCollision (s : Setup frame)
    (routes : HostRoutes s) (hX : KeyXRouteLow s routes) (hY : KeyYRouteLow s routes)
    (q : V) (hqk : q ≠ s.key) :
    ¬ Collision (s.referencePlate routes s.key) (s.referencePlate routes q) 0 := by
  rw [s.referencePlate_z routes s.key s.key_normal]
  cases hq : (frame.rectangle q).normal with
  | x =>
    rw [s.referencePlate_x routes q hq]
    exact s.key_x_initial_noCollision q hq (routes.xRoute q hq)
      (routes.xGates q hq) (hX q hq)
  | y =>
    rw [s.referencePlate_y routes q hq]
    exact s.key_y_initial_noCollision q hq (routes.yRoute q hq)
      (routes.yGates q hq) (hY q hq)
  | z =>
    rw [s.referencePlate_z routes q hq]
    intro hc
    obtain ⟨u, hk, hother⟩ := GlueGeom.collision_gives_solid_intersection hc
    simp only [sub_zero] at hk
    have hkp := ((GlueGeom.mem_solid_iff (s.plate s.key) u).mp hk).2.2
    have hqp := ((GlueGeom.mem_solid_iff (s.plate q) u).mp hother).2.2
    exact Set.disjoint_left.mp (s.profile_disjoint hqk.symm) hkp hqp

/- -/
theorem Setup.final_key_initial_noCollision (s : Setup frame)
    (routes : HostRoutes s) (hX : KeyXRouteLow s routes) (hY : KeyYRouteLow s routes)
    (q : V) (hqk : q ≠ s.key) :
    ¬ Collision (s.finalPlate routes s.key) (s.finalPlate routes q) 0 := by
  intro hc
  apply s.reference_key_initial_noCollision routes hX hY q hqk
  exact (stretchPlate_collision_zero_iff (s.axisMin .x-2) s.stretchFactor
    s.stretchFactor_pos (s.referencePlate routes s.key) (s.referencePlate routes q)
    (s.referencePlate_inStretchRegion routes s.key)
    (s.referencePlate_inStretchRegion routes q)).mp hc

#print axioms Setup.reference_key_initial_noCollision
#print axioms Setup.final_key_initial_noCollision

end CapAssembly
end BlockGeom
end Conj1
