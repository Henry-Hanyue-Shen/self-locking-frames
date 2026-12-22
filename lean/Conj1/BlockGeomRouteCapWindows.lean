import Mathlib
import Conj1.BlockGeomRouteCaps
import Conj1.BlockMotionWindows

/-!
# Actual cap and root windows inside the virtual routing obstacles

The motion window is strictly separated from the virtual entry gate.
Consequently only the literal physical adapter can reach that window.
The root statement uses the entire unbounded upward strip.
-/

namespace Conj1
namespace BlockGeom
namespace RouteCaps

noncomputable section

theorem Terminal.privateBuffer_subset_obstacle (d : Terminal) (w : ℝ) :
    (privateBuffer d.row d.support).closed ⊆
      GlueGeom.routingPlane ⁻¹' d.obstacle w := by
  intro p hp
  have hx := hp 0
  have hy := hp 1
  change d.row-2 ≤ p 0 ∧ p 0 ≤ d.row+2 at hx
  change d.support-2 ≤ p 1 ∧ p 1 ≤ d.support+2 at hy
  by_cases hk : d.kind = .root
  · exact d.root_obstacle_mem hk w hx hy.1
  · exact d.cap_obstacle_mem hk w hx ⟨by linarith [hy.1], hy.2⟩

theorem motionWindow_subset_privateBuffer (row support : ℝ) :
    (BlockMotion.motionWindow row support).closed ⊆ (privateBuffer row support).closed := by
  intro p hp j
  have h := hp j
  fin_cases j <;>
    norm_num [BlockMotion.motionWindow, privateBuffer, rectangle] at h ⊢ <;>
    constructor <;> linarith

theorem Terminal.motionWindow_subset_obstacle (d : Terminal) (w : ℝ) :
    (BlockMotion.motionWindow d.row d.support).closed ⊆
      GlueGeom.routingPlane ⁻¹' d.obstacle w :=
  (motionWindow_subset_privateBuffer d.row d.support).trans (d.privateBuffer_subset_obstacle w)

theorem Terminal.virtualGate_disjoint_motionWindow (d : Terminal) (w : ℝ) :
    Disjoint (GlueGeom.routingPlane ⁻¹' d.gate w)
      (BlockMotion.motionWindow d.row d.support).closed := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hqx := hq 0
  have hqy := hq 1
  change d.row-1 ≤ p 0 ∧ p 0 ≤ d.row+1 at hqx
  change d.support-1 ≤ p 1 ∧ p 1 ≤ d.support+1 at hqy
  change GlueGeom.routingPlane p ∈ d.gate w at hp
  unfold Terminal.gate Routing.tGate at hp
  cases hk : d.kind <;>
    simp [Terminal.isBottom, Terminal.pole, Terminal.gateX, Terminal.level, hk,
      GlueGeom.routingPlane_apply] at hp
  · linarith [hp.1, hqx.1]
  · linarith [hp.1, hqx.1]
  · linarith [hp.2.2, hqy.1]

theorem Terminal.rootStrip_subset_obstacle (d : Terminal) (hk : d.kind = .root) (w : ℝ) :
    upwardRootStrip d.row d.support ⊆ GlueGeom.routingPlane ⁻¹' d.obstacle w := by
  intro p hp
  exact d.root_obstacle_mem hk w ⟨by linarith [hp.1], by linarith [hp.2.1]⟩
    (by linarith [hp.2.2])

theorem Terminal.virtualGate_disjoint_rootStrip (d : Terminal) (hk : d.kind = .root)
    (w : ℝ) : Disjoint (GlueGeom.routingPlane ⁻¹' d.gate w)
      (upwardRootStrip d.row d.support) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  change GlueGeom.routingPlane p ∈ d.gate w at hp
  unfold Terminal.gate Routing.tGate at hp
  simp [Terminal.isBottom, Terminal.pole, Terminal.gateX, Terminal.level, hk,
    GlueGeom.routingPlane_apply] at hp
  linarith [hp.2.2, hq.2.2]

theorem Terminal.adapter_motionWindow (d : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000) {p : PlanePoint}
    (hp : p ∈ (d.adapter w hw).carrier)
    (hq : p ∈ (BlockMotion.motionWindow d.row d.support).closed) :
    p ∈ d.actualGate.closed := by
  exact d.adapter_window hw hs hp (hq 0) (hq 1).1

theorem Terminal.adapter_rootStrip (d : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000) {p : PlanePoint}
    (hp : p ∈ (d.adapter w hw).carrier)
    (hq : p ∈ upwardRootStrip d.row d.support) : p ∈ d.actualGate.closed :=
  d.adapter_window hw hs hp ⟨hq.1,hq.2.1⟩ hq.2.2

theorem Terminal.capRight_gate_right (d : Terminal) (hk : d.kind = .capRight)
    {p : PlanePoint} (hp : p ∈ d.actualGate.closed) : d.row+1/2 ≤ p 0 := by
  have hx := hp 0
  norm_num [Terminal.actualGate, hk, ordinaryHostGate, rectangle] at hx
  linarith [hx.1]

theorem Terminal.capLeft_gate_low (d : Terminal) (hk : d.kind = .capLeft)
    {p : PlanePoint} (hp : p ∈ d.actualGate.closed) : p 1 ≤ d.support-1/25 := by
  have hy := hp 1
  norm_num [Terminal.actualGate, hk, ordinaryHostGate, rectangle] at hy
  exact hy.2

theorem Terminal.root_gate_low (d : Terminal) (hk : d.kind = .root)
    {p : PlanePoint} (hp : p ∈ d.actualGate.closed) : p 1 ≤ d.support-99/100 := by
  have hy := hp 1
  norm_num [Terminal.actualGate, hk, rootHostGate, rectangle] at hy
  exact hy.2

#print axioms Terminal.privateBuffer_subset_obstacle
#print axioms Terminal.virtualGate_disjoint_motionWindow
#print axioms Terminal.rootStrip_subset_obstacle
#print axioms Terminal.virtualGate_disjoint_rootStrip
#print axioms Terminal.adapter_motionWindow

end
end RouteCaps
end BlockGeom
end Conj1
