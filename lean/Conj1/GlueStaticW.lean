import Mathlib
import Conj1.GlueStaticWXMove
import Conj1.GlueStaticWYMove
import Conj1.GlueStaticWRootY
import Conj1.GlueStaticJoints
import Conj1.GlueGeomInitial
import Conj1.UpperBoundFamily

/-!
# Actual global XY paths, initial safety and exact singleton masks

All conclusions concern U's SAME complete final originalPlate family.
Raw RouteWindows and the actual global order suffice; there is no assumed
PanelsMove, local freedom, geometry realization, or scalar clearance input.
The exact masks combine these actual paths with J's proved full blockers.
-/

namespace Conj1.GlueStaticW

open GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/-- Both orientations of the complete actual XY path comparison. The fixed
Y may be a pending selected root, and all old host/bridge material remains. -/
theorem xy_ordered_path (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {p q : V}
    (hxy : ((frame.rectangle p).normal = .x ∧ (frame.rectangle q).normal = .y) ∨
      ((frame.rectangle p).normal = .y ∧ (frame.rectangle q).normal = .x))
    (hr : s.orderData.order.idxOf p < s.orderData.order.idxOf q) :
    ∀ u ∈ (r.assemblyData.panelPath p).trace,
      ¬ Collision (r.originalPlate p) (r.originalPlate q) u := by
  rcases hxy with ⟨hp,hq⟩ | ⟨hp,hq⟩
  · exact X_Y_path r hR hp hq hr
  · by_cases hroot : p ∈ s.orderData.roots.selected
    · exact rootY_X_path r hR hp hq hroot hr
    · exact ordinary_Y_X_path r hR hp hq hroot hr

private theorem orderRank_injective (s : GlobalLayout frame) :
    Function.Injective s.orderData.order.idxOf := by
  intro a b hab
  change List.idxOf a s.orderData.order = List.idxOf b s.orderData.order at hab
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (s.orderData.complete a)
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (s.orderData.complete b)
  rw [← hi, ← hj, List.get_idxOf s.orderData.nodup i,
    List.get_idxOf s.orderData.nodup j] at hab
  have hij : i = j := Fin.ext hab
  subst j
  exact hi.symm.trans hj

/-- Every actual cross-normal XY pair has a real locally free direction,
whether or not it is an edge. Derived from full paths, not assumed. -/
theorem xy_mask_nonempty (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {p q : V}
    (hxy : ((frame.rectangle p).normal = .x ∧ (frame.rectangle q).normal = .y) ∨
      ((frame.rectangle p).normal = .y ∧ (frame.rectangle q).normal = .x)) :
    (F (r.originalPlate p) (r.originalPlate q)).Nonempty := by
  have hpq : p ≠ q := by
    intro he
    subst q
    rcases hxy with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;> simp_all
  have hne : s.orderData.order.idxOf p ≠ s.orderData.order.idxOf q :=
    fun he => hpq (orderRank_injective s he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact GlueStaticJoints.mask_nonempty_of_path (r.assemblyData.panelPath p)
      (xy_ordered_path r hR hxy hlt)
  · have hyx :
        ((frame.rectangle q).normal = .x ∧ (frame.rectangle p).normal = .y) ∨
        ((frame.rectangle q).normal = .y ∧ (frame.rectangle p).normal = .x) := by
      rcases hxy with ⟨hp,hq⟩ | ⟨hp,hq⟩
      · exact Or.inr ⟨hq,hp⟩
      · exact Or.inl ⟨hq,hp⟩
    exact GlueStaticJoints.mask_nonempty_reverse
      (GlueStaticJoints.mask_nonempty_of_path (r.assemblyData.panelPath q)
        (xy_ordered_path r hR hyx hgt))

/-- StaticRealized's initial box-separation field for all XY original pairs. -/
theorem xy_initial_clear (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {p q : V}
    (hxy : ((frame.rectangle p).normal = .x ∧ (frame.rectangle q).normal = .y) ∨
      ((frame.rectangle p).normal = .y ∧ (frame.rectangle q).normal = .x)) :
    PlateClear (r.assemblyData.plate (.inl p)) (r.assemblyData.plate (.inl q)) 0 :=
  plateClear_zero_of_F_nonempty (xy_mask_nonempty r hR hxy)

/-- The exact menu direction on actual whole originals, with no PanelsMove
premise. J's local blockers and W's full actual paths are both discharged. -/
theorem xy_edge_mask (r : t.RoutedCores) (hR : t.RouteWindows r.reference)
    {p q : V}
    (hxy : ((frame.rectangle p).normal = .x ∧ (frame.rectangle q).normal = .y) ∨
      ((frame.rectangle p).normal = .y ∧ (frame.rectangle q).normal = .x))
    (he : frame.graph.Adj p q) :
    F (r.assemblyData.plate (.inl p)) (r.assemblyData.plate (.inl q)) =
      {GlueStaticJoints.edgeDirection t p q} :=
  GlueStaticJoints.eq_singleton_of_nonempty_subset
    (xy_mask_nonempty r hR hxy) (GlueStaticJoints.edge_mask_subset r p q he)

/-- Direct compatibility with M's route-preserving thickness choice. No
extra geometric or quantitative input is needed after retuning. -/
theorem retuned_xy_ordered_path {r : t.RoutedCores} (Q : UpperBoundFamily.Retuned r)
    {p q : V}
    (hxy : ((frame.rectangle p).normal = .x ∧ (frame.rectangle q).normal = .y) ∨
      ((frame.rectangle p).normal = .y ∧ (frame.rectangle q).normal = .x))
    (hr : Q.assemblyData.orders.order.idxOf p < Q.assemblyData.orders.order.idxOf q) :
    ∀ u ∈ (Q.assemblyData.panelPath p).trace,
      ¬ Collision (Q.assemblyData.plate (.inl p)) (Q.assemblyData.plate (.inl q)) u :=
  xy_ordered_path Q.routes Q.windows hxy hr

#print axioms xy_ordered_path
#print axioms xy_mask_nonempty
#print axioms xy_initial_clear
#print axioms xy_edge_mask
#print axioms retuned_xy_ordered_path

end
end Conj1.GlueStaticW
