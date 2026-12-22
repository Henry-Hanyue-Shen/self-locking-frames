import Mathlib
import Conj1.GlueKeyFront
import Conj1.BlockGeomPaths

/-!
# Initial key clearance from actual whole-host slabs

These five menu sides require no route hypothesis: the complete host is
confined to its normal slab, whereas the complete placed key is on or beyond
one boundary of that slab. Boundary contact is retained. No key freedom,
StaticRealized, or local-to-global material inclusion is assumed.
-/

namespace Conj1
namespace GlueInitial

open GlueGeom GlueKeyFront BlockGeom

theorem not_collision_of_solid_above_slab {p q : Plate}
    (h : ∀ x ∈ p.solid, q.support + q.halfThickness ≤ x q.normal) :
    ¬ Collision p q 0 := by
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  have hx' : x ∈ a.openSet := by simpa using hx
  have hs : x ∈ p.solid := ⟨a, ha, fun i => ⟨(hx' i).1.le, (hx' i).2.le⟩⟩
  have hu := (hy q.normal).2
  rw [box_normal_hi q b hb] at hu
  exact (not_lt_of_ge (h x hs)) hu

theorem not_collision_of_solid_below_slab {p q : Plate}
    (h : ∀ x ∈ p.solid, x q.normal ≤ q.support - q.halfThickness) :
    ¬ Collision p q 0 := by
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  have hx' : x ∈ a.openSet := by simpa using hx
  have hs : x ∈ p.solid := ⟨a, ha, fun i => ⟨(hx' i).1.le, (hx' i).2.le⟩⟩
  have hl := (hy q.normal).1
  rw [box_normal_lo q b hb] at hl
  exact (not_lt_of_ge (h x hs)) hl

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

/-- All four cyclic-root keys lie above the entire first host's normal slab. -/
theorem root_first_initial (t : XYLayout s) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootZY ∨
      (t.keyHosts i).kind = .rootYX ∨ (t.keyHosts i).kind = .rootYZ) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) 0 := by
  apply not_collision_of_solid_above_slab
  intro x hx
  rw [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness,
    (t.keyHosts i).normal_first]
  have hb := ((key_frontShape t i).bounds hx (t.keyHosts i).kind.firstAxis).1
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo _ ≤ _ at hb
  rw [placedPluginWedge_shape_envelope] at hb
  rcases hk with hk | hk | hk | hk
  all_goals
    simpa only [hk, PluginKind.firstAxis, reduceCtorEq, if_false,
      mapBox, xStretchAxes, OrderIso.refl_apply, wedgeEnvelope, envelopeLo,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] using hb

/-- The ordinary XY bridge key lies below the entire second (Y) host slab. -/
theorem bridgeXY_second_initial (t : XYLayout s) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .bridgeXY) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0 := by
  apply not_collision_of_solid_below_slab
  intro x hx
  rw [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness,
    (t.keyHosts i).normal_second]
  have hb := ((key_frontShape t i).bounds hx .y).2
  change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y at hb
  rw [placedPluginWedge_shape_envelope] at hb
  simpa only [hk, PluginKind.secondAxis, reduceCtorEq, if_false,
    mapBox, xStretchAxes, OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
    XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
    Pi.add_apply, Gadgets.xyz, sub_eq_add_neg] using hb

#print axioms root_first_initial
#print axioms bridgeXY_second_initial

end
end GlueInitial
end Conj1
