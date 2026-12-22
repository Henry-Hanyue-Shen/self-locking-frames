import Mathlib
import Conj1.BlockGeomRouteYProfiles

/-! Whole actual Y profile classification in every fixed and motion window. -/

namespace Conj1
namespace BlockGeom
namespace RouteY

open BlockMotion

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem macro_region_subset_obstacle (s : CapAssembly.Setup frame) (y : YLabel frame) :
    s.yMacroRegion y.val ⊆ GlueGeom.routingPlane ⁻¹'
      (terminal s (.inr y)).obstacle (width (V := V)) := by
  rw [terminal_macro_obstacle]
  intro u hu
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  change (s.yBandData y.val).L-1/10 ≤ u 0 ∧
    u 0 ≤ (s.yBandData y.val).A+2*s.h ∧
    (s.yBandData y.val).B+7 ≤ u 1 ∧
    u 1 ≤ (s.yBandData y.val).B+10*(Fintype.card V : ℝ)+2 at hu
  change GlueGeom.routingPlane u ∈ (macroTerminal s y).obstacle (width (V := V))
  unfold RouteLow.Terminal.obstacle Routing.tOb
  right
  refine ⟨not_false, ?_, fun hf => hf.elim, ?_, ?_⟩
  · change (s.yBandData y.val).L-1/5 ≤ u 0
    linarith [hu.1]
  · change (s.yBandData y.val).B+8-(10*(Fintype.card V : ℝ)+2) ≤ u 1
    linarith [hu.2.2.1]
  · change u 1 ≤ (s.yBandData y.val).B+8+(10*(Fintype.card V : ℝ)+2)
    linarith [hu.2.2.2]

theorem foreign_fixed (s : CapAssembly.Setup frame) (y v : YLabel frame) (hne : y ≠ v) :
    Disjoint (profile s y).carrier (s.yFixedRegion v.val v.property) := by
  apply Set.disjoint_left.mpr
  rintro u hu (⟨z, hz, hw⟩ | hw)
  · have hsep := (hooks s).attach_foreign_obstacle y (.inl (⟨z, hz⟩, v)) hne
    apply Set.disjoint_left.mp hsep hu
    change u ∈ GlueGeom.routingPlane ⁻¹'
      (terminal s (.inl (⟨z, hz⟩, v))).obstacle (width (V := V))
    rw [terminal_cap_obstacle]
    exact (capTerminal s (⟨z, hz⟩, v)).privateBuffer_subset_obstacle (width (V := V)) hw
  · have hsep := (hooks s).attach_foreign_obstacle y (.inr v) hne
    exact Set.disjoint_left.mp hsep hu (macro_region_subset_obstacle s v hw)

/-- Every point in a cap motion window belongs to the owning label and
lies in its literal physical adapter gate. No adjacency premise is needed. -/
theorem motion_window (s : CapAssembly.Setup frame)
    (y v : YLabel frame) (z : ZLabel frame) {u : PlanePoint}
    (hu : u ∈ (profile s y).carrier)
    (hw : u ∈ (motionWindow (s.yPort z.val v.val v.property).xi
      (frame.rectangle z.val).support).closed) :
    y = v ∧ u ∈ (capTerminal s (z, v)).actualGate.closed := by
  have hwin : (motionWindow (s.yPort z.val v.val v.property).xi
      (frame.rectangle z.val).support).closed ⊆ GlueGeom.routingPlane ⁻¹'
        (terminal s (.inl (z, v))).obstacle (width (V := V)) := by
    rw [terminal_cap_obstacle]
    exact (capTerminal s (z, v)).motionWindow_subset_obstacle (width (V := V))
  have hvirtual : Disjoint (GlueGeom.routingPlane ⁻¹'
      (terminal s (.inl (z, v))).gate (width (V := V)))
      (motionWindow (s.yPort z.val v.val v.property).xi
        (frame.rectangle z.val).support).closed := by
    rw [terminal_cap_gate]
    exact (capTerminal s (z, v)).virtualGate_disjoint_motionWindow (width (V := V))
  exact (hooks s).attach_window (.inl (z, v)) _ _ hwin hvirtual
    (fun a ha hb => (capTerminal s (z, v)).adapter_motionWindow
      (width_bounds (V := V)).1 (width_bounds (V := V)).2 ha hb) y hu hw

theorem yz_foreign (s : CapAssembly.Setup frame)
    (y v : YLabel frame) (z : ZLabel frame) (hne : y ≠ v) :
    Disjoint (profile s y).carrier
      (motionWindow (s.yPort z.val v.val v.property).xi
        (frame.rectangle z.val).support).closed := by
  apply Set.disjoint_left.mpr
  intro u hu hw
  exact hne (motion_window s y v z hu hw).1

theorem yz_own (s : CapAssembly.Setup frame) (y : YLabel frame) (z : ZLabel frame)
    (hzk : z.val ≠ s.key) {u : PlanePoint}
    (hu : u ∈ (profile s y).carrier)
    (hw : u ∈ (motionWindow (s.yPort z.val y.val y.property).xi
      (frame.rectangle z.val).support).closed) :
    u 1 ≤ (frame.rectangle z.val).support-s.h := by
  have hgate := (motion_window s y y z hu hw).2
  have hkind : (capTerminal s (z, y)).kind = .capLeft := by
    simp [capTerminal, CapAssembly.Setup.yCapTerminal, hzk]
  have hg := (capTerminal s (z, y)).capLeft_gate_low hkind hgate
  change u 1 ≤ (frame.rectangle z.val).support-1/25 at hg
  linarith [s.hsmall]

theorem root_window (s : CapAssembly.Setup frame) (y v : YLabel frame)
    {u : PlanePoint} (hu : u ∈ (profile s y).carrier)
    (hw : u ∈ upwardRootStrip (s.yPort s.key v.val v.property).xi
      (frame.rectangle s.key).support) :
    y = v ∧ u ∈ (capTerminal s (⟨s.key, s.key_normal⟩, v)).actualGate.closed := by
  let z : ZLabel frame := ⟨s.key, s.key_normal⟩
  have hkind : (capTerminal s (z, v)).kind = .root := by
    simp [capTerminal, CapAssembly.Setup.yCapTerminal, z]
  have hwin : upwardRootStrip (s.yPort s.key v.val v.property).xi
      (frame.rectangle s.key).support ⊆ GlueGeom.routingPlane ⁻¹'
        (terminal s (.inl (z, v))).obstacle (width (V := V)) := by
    rw [terminal_cap_obstacle]
    exact (capTerminal s (z, v)).rootStrip_subset_obstacle hkind (width (V := V))
  have hvirtual : Disjoint (GlueGeom.routingPlane ⁻¹'
      (terminal s (.inl (z, v))).gate (width (V := V)))
      (upwardRootStrip (s.yPort s.key v.val v.property).xi
        (frame.rectangle s.key).support) := by
    rw [terminal_cap_gate]
    exact (capTerminal s (z, v)).virtualGate_disjoint_rootStrip hkind (width (V := V))
  exact (hooks s).attach_window (.inl (z, v)) _ _ hwin hvirtual
    (fun a ha hb => (capTerminal s (z, v)).adapter_rootStrip
      (width_bounds (V := V)).1 (width_bounds (V := V)).2 ha hb) y hu hw

/-- Uniform key route bound, including rows of non-neighbours. -/
theorem key_low (s : CapAssembly.Setup frame) (y v : YLabel frame)
    {u : PlanePoint} (hu : u ∈ (profile s y).carrier)
    (hlo : (s.yPort s.key v.val v.property).xi-1 ≤ u 0)
    (hhi : u 0 ≤ (s.yPort s.key v.val v.property).xi+1) :
    u 1 ≤ (frame.rectangle s.key).support-1/2 := by
  by_cases hlow : u 1 < (frame.rectangle s.key).support-1
  · linarith
  · have hgate := (root_window s y v hu ⟨hlo, hhi, le_of_not_gt hlow⟩).2
    have hkind : (capTerminal s (⟨s.key, s.key_normal⟩, v)).kind = .root := by
      simp [capTerminal, CapAssembly.Setup.yCapTerminal]
    have hg := (capTerminal s (⟨s.key, s.key_normal⟩, v)).root_gate_low hkind hgate
    change u 1 ≤ (frame.rectangle s.key).support-99/100 at hg
    linarith

#print axioms foreign_fixed
#print axioms motion_window
#print axioms yz_own
#print axioms key_low

end
end RouteY
end BlockGeom
end Conj1
