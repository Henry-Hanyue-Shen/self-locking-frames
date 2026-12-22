import Mathlib
import Conj1.BlockGeomAssembly
import Conj1.BlockGeomContacts
import Conj1.BlockGeomNonedges

/-!
# Graph edges in the complete reference and final families

The positive direction uses actual face witnesses and exact stored material
membership. Strict nonedges and no interior collisions are separate claims.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Explicit planar route conditions used for static contact correctness.
They concern route carriers and the previously defined fixed windows only.
No contact, collision, mask, or Design conclusion is a field. -/
structure RouteSeparation (s : Setup frame) (routes : HostRoutes s) : Prop where
  x_disjoint : ∀ x w (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x), x ≠ w →
      Disjoint (routes.xRoute x hx).carrier (routes.xRoute w hw).carrier
  y_disjoint : ∀ y w (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y), y ≠ w →
      Disjoint (routes.yRoute y hy).carrier (routes.yRoute w hw).carrier
  x_foreign : ∀ x w (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x), x ≠ w →
      Disjoint (routes.xRoute x hx).carrier (s.xFixedRegion w hw)
  y_foreign : ∀ y w (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y), y ≠ w →
      Disjoint (routes.yRoute y hy).carrier (s.yFixedRegion w hw)
  y_left : ∀ y (hy : (frame.rectangle y).normal = .y),
    ∀ u ∈ (routes.yRoute y hy).carrier, u 0 ≤ s.axisMin .x-1

theorem Setup.referencePlate_face_of_adj (s : Setup frame) (routes : HostRoutes s)
    (u v : V) (ha : frame.graph.Adj u v) :
    FaceContact (s.referencePlate routes u) (s.referencePlate routes v) := by
  have hn := ((frame.adjacency u v).mp ha).1
  cases hu : (frame.rectangle u).normal <;> cases hv : (frame.rectangle v).normal
  · exact (hn (hu.trans hv.symm)).elim
  · rw [s.referencePlate_x routes u hu, s.referencePlate_y routes v hv]
    exact s.xy_face u v hu hv ha _ _ (routes.xGates u hu) (routes.yGates v hv)
  · rw [s.referencePlate_x routes u hu, s.referencePlate_z routes v hv]
    exact faceContact_symm.mpr (s.xz_face v u hu hv ha.symm _ (routes.xGates u hu))
  · rw [s.referencePlate_y routes u hu, s.referencePlate_x routes v hv]
    exact faceContact_symm.mpr
      (s.xy_face v u hv hu ha.symm _ _ (routes.xGates v hv) (routes.yGates u hu))
  · exact (hn (hu.trans hv.symm)).elim
  · rw [s.referencePlate_y routes u hu, s.referencePlate_z routes v hv]
    exact faceContact_symm.mpr (s.yz_face v u hu hv ha.symm _ (routes.yGates u hu))
  · rw [s.referencePlate_z routes u hu, s.referencePlate_x routes v hv]
    exact s.xz_face u v hv hu ha _ (routes.xGates v hv)
  · rw [s.referencePlate_z routes u hu, s.referencePlate_y routes v hv]
    exact s.yz_face u v hv hu ha _ (routes.yGates v hv)
  · exact (hn (hu.trans hv.symm)).elim

theorem Setup.finalPlate_face_of_adj (s : Setup frame) (routes : HostRoutes s)
    (u v : V) (ha : frame.graph.Adj u v) :
    FaceContact (s.finalPlate routes u) (s.finalPlate routes v) :=
  (s.finalPlate_faceContact_iff routes u v).mpr (s.referencePlate_face_of_adj routes u v ha)

theorem Setup.referencePlate_nonedge (s : Setup frame) (routes : HostRoutes s)
    (hr : RouteSeparation s routes) (u v : V) (hne : u ≠ v)
    (ha : ¬ frame.graph.Adj u v) :
    ¬ Touching (s.referencePlate routes u) (s.referencePlate routes v) := by
  have har : ¬ frame.graph.Adj v u := fun h => ha h.symm
  cases hu : (frame.rectangle u).normal <;> cases hv : (frame.rectangle v).normal
  · rw [s.referencePlate_x routes u hu, s.referencePlate_x routes v hv]
    exact s.xPlate_not_touching u v hu hv hne _ _ _ _
      (hr.x_disjoint u v hu hv hne) (hr.x_foreign u v hu hv hne)
      (hr.x_foreign v u hv hu hne.symm)
  · rw [s.referencePlate_x routes u hu, s.referencePlate_y routes v hv]
    exact s.xy_not_touching u v hu hv ha _ _ _ _
      (fun w hw hne => hr.x_foreign u w hu hw hne) (hr.y_left v hv)
  · rw [s.referencePlate_x routes u hu, s.referencePlate_z routes v hv]
    intro ht
    exact s.xz_not_touching v u hv hu har _ _
      (fun w hw hne => hr.x_foreign u w hu hw hne) (touching_symm.mp ht)
  · rw [s.referencePlate_y routes u hu, s.referencePlate_x routes v hv]
    intro ht
    exact s.xy_not_touching v u hv hu har _ _ _ _
      (fun w hw hne => hr.x_foreign v w hv hw hne) (hr.y_left u hu) (touching_symm.mp ht)
  · rw [s.referencePlate_y routes u hu, s.referencePlate_y routes v hv]
    exact s.yPlate_not_touching u v hu hv hne _ _ _ _
      (hr.y_disjoint u v hu hv hne) (hr.y_foreign u v hu hv hne)
      (hr.y_foreign v u hv hu hne.symm)
  · rw [s.referencePlate_y routes u hu, s.referencePlate_z routes v hv]
    intro ht
    exact s.yz_not_touching v u hv hu har _ _
      (fun w hw hne => hr.y_foreign u w hu hw hne) (touching_symm.mp ht)
  · rw [s.referencePlate_z routes u hu, s.referencePlate_x routes v hv]
    exact s.xz_not_touching u v hu hv ha _ _
      (fun w hw hne => hr.x_foreign v w hv hw hne)
  · rw [s.referencePlate_z routes u hu, s.referencePlate_y routes v hv]
    exact s.yz_not_touching u v hu hv ha _ _
      (fun w hw hne => hr.y_foreign v w hv hw hne)
  · rw [s.referencePlate_z routes u hu, s.referencePlate_z routes v hv]
    exact s.caps_not_touching hne

private theorem touching_of_face {p q : Plate} (h : FaceContact p q) : Touching p q := by
  obtain ⟨a, f, hf⟩ := h
  have hlo : f.box.lo ∈ f.box.closed := fun i => ⟨le_rfl, f.box.ordered i⟩
  exact ⟨f.box.lo, (hf hlo).1, (hf hlo).2⟩

theorem Setup.referencePlate_contact_iff (s : Setup frame) (routes : HostRoutes s)
    (hr : RouteSeparation s routes) (u v : V) (hne : u ≠ v) :
    frame.graph.Adj u v ↔ FaceContact (s.referencePlate routes u) (s.referencePlate routes v) := by
  constructor
  · exact s.referencePlate_face_of_adj routes u v
  · intro hf
    by_contra ha
    exact s.referencePlate_nonedge routes hr u v hne ha (touching_of_face hf)

theorem Setup.finalPlate_nonedge (s : Setup frame) (routes : HostRoutes s)
    (hr : RouteSeparation s routes) (u v : V) (hne : u ≠ v)
    (ha : ¬ frame.graph.Adj u v) :
    ¬ Touching (s.finalPlate routes u) (s.finalPlate routes v) := by
  intro ht
  exact s.referencePlate_nonedge routes hr u v hne ha
    ((s.finalPlate_touching_iff routes u v).mp ht)

theorem Setup.finalPlate_contact_iff (s : Setup frame) (routes : HostRoutes s)
    (hr : RouteSeparation s routes) (u v : V) (hne : u ≠ v) :
    frame.graph.Adj u v ↔ FaceContact (s.finalPlate routes u) (s.finalPlate routes v) :=
  (s.referencePlate_contact_iff routes hr u v hne).trans
    (s.finalPlate_faceContact_iff routes u v).symm

#print axioms Setup.referencePlate_face_of_adj
#print axioms Setup.finalPlate_face_of_adj
#print axioms Setup.finalPlate_nonedge
#print axioms Setup.finalPlate_contact_iff

end CapAssembly
end BlockGeom
end Conj1
