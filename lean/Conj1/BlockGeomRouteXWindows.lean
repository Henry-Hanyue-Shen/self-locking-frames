import Mathlib
import Conj1.BlockGeomRouteXProfiles
import Conj1.BlockGeomRouteCapWindows
import Conj1.BlockMotionXYPaths
import Conj1.BlockMotionXCapPath

/-! Actual static, motion and key windows of the constructed X profiles. -/

namespace Conj1
namespace BlockGeom
namespace RouteX

noncomputable section

open BlockMotion

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem xy_buffer_subset_obstacle (s : CapAssembly.Setup frame)
    (y : YLabel frame) (v : XLabel frame) :
    (privateBuffer (frame.rectangle y.val).support (s.xyHeight v.val y.val)).closed ⊆
      GlueGeom.routingPlane ⁻¹' (terminal s (.inr (y,v))).obstacle (width (V := V)) := by
  intro p hp
  have hx := hp 0
  have hz := hp 1
  change (frame.rectangle y.val).support-2 ≤ p 0 ∧
    p 0 ≤ (frame.rectangle y.val).support+2 at hx
  change s.xyHeight v.val y.val-2 ≤ p 1 ∧ p 1 ≤ s.xyHeight v.val y.val+2 at hz
  change False ∧ _ ∨ ¬ False ∧ _
  right
  refine ⟨not_false, ?_⟩
  change (frame.rectangle y.val).support-2 ≤ p 0 ∧
    (True → p 0 ≤ (frame.rectangle y.val).support-2+4) ∧
    xyPairHeight (s.axisMin .z) (s.index v.val) (s.index y.val)-2 ≤ p 1 ∧
    p 1 ≤ xyPairHeight (s.axisMin .z) (s.index v.val) (s.index y.val)+2
  rw [xy_height s v y]
  exact ⟨hx.1, fun _ => by linarith [hx.2], hz.1, hz.2⟩

theorem xy_virtualGate_disjoint_window (s : CapAssembly.Setup frame)
    (y : YLabel frame) (v : XLabel frame) :
    Disjoint (GlueGeom.routingPlane ⁻¹' (terminal s (.inr (y,v))).gate (width (V := V)))
      (motionWindow (frame.rectangle y.val).support (s.xyHeight v.val y.val)).closed := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hx := (hq 0).1
  change (frame.rectangle y.val).support-1 ≤ p 0 at hx
  change False ∧ _ ∨ ¬ False ∧ _ at hp
  rcases hp with hp | hp
  · exact hp.1
  · have he := hp.2.1
    change p 0 = (frame.rectangle y.val).support-2 at he
    linarith

/-- Every foreign fixed buffer, including all normal-filtered virtual pairs,
is disjoint from the entire attached route. -/
theorem foreign_fixed (s : CapAssembly.Setup frame) (x v : XLabel frame) (hne : x ≠ v) :
    Disjoint (profile s x).carrier (s.xActualFixedRegion v.val v.property) := by
  apply Set.disjoint_left.mpr
  intro p hp hv
  rcases hv with ⟨z, hz, hbuf⟩ | ⟨y, hy, hbuf⟩
  · exact Set.disjoint_left.mp (foreign_obstacle s x (.inl (⟨z,hz⟩,v)) hne) hp
      ((capTerminal s (⟨z,hz⟩,v)).privateBuffer_subset_obstacle (width (V := V)) hbuf)
  · exact Set.disjoint_left.mp (foreign_obstacle s x (.inr (⟨y,hy⟩,v)) hne) hp
      (xy_buffer_subset_obstacle s ⟨y,hy⟩ v hbuf)

theorem cap_window (s : CapAssembly.Setup frame) (z : ZLabel frame)
    (v x : XLabel frame) {p : PlanePoint} (hp : p ∈ (profile s x).carrier)
    (hw : p ∈ (motionWindow (s.xPort z.val v.val v.property).eta
      (frame.rectangle z.val).support).closed) :
    x = v ∧ p ∈ (capTerminal s (z,v)).actualGate.closed := by
  exact (hooks s (routed s)).attach_window (.inl (z,v))
    (motionWindow (s.xPort z.val v.val v.property).eta (frame.rectangle z.val).support).closed
    (capTerminal s (z,v)).actualGate.closed
    ((capTerminal s (z,v)).motionWindow_subset_obstacle (width (V := V)))
    ((capTerminal s (z,v)).virtualGate_disjoint_motionWindow (width (V := V)))
    (fun _ hhook hwin => (capTerminal s (z,v)).adapter_motionWindow
      (width_bounds (V := V)).1 (width_bounds (V := V)).2 hhook hwin) x hp hw

theorem xy_window_gate (s : CapAssembly.Setup frame) (y : YLabel frame)
    (v x : XLabel frame) {p : PlanePoint} (hp : p ∈ (profile s x).carrier)
    (hw : p ∈ (motionWindow (frame.rectangle y.val).support (s.xyHeight v.val y.val)).closed) :
    x = v ∧ p ∈ (xyXGate (frame.rectangle y.val).support (s.xyHeight v.val y.val)).closed := by
  apply (hooks s (routed s)).attach_window (.inr (y,v))
    (motionWindow (frame.rectangle y.val).support (s.xyHeight v.val y.val)).closed
    (xyXGate (frame.rectangle y.val).support (s.xyHeight v.val y.val)).closed
    ((RouteCaps.motionWindow_subset_privateBuffer _ _).trans (xy_buffer_subset_obstacle s y v))
    (xy_virtualGate_disjoint_window s y v) _ x hp hw
  intro q hq hwin
  have hwin' : q ∈ (motionWindow (frame.rectangle y.val).support
      (xyPairHeight (s.axisMin .z) (s.index v.val) (s.index y.val))).closed := by
    simpa only [xy_height s v y] using hwin
  simpa only [xy_height s v y] using
    RouteAdapters.xyAdapter_window (frame.rectangle y.val).support
      (xyPairHeight (s.axisMin .z) (s.index v.val) (s.index y.val))
      (width (V := V)) (width_bounds (V := V)).1 hq (hwin' 0) (hwin' 1)

theorem xy_window (s : CapAssembly.Setup frame) (y : YLabel frame)
    (v x : XLabel frame) {p : PlanePoint} (hp : p ∈ (profile s x).carrier)
    (hw : p ∈ (motionWindow (frame.rectangle y.val).support (s.xyHeight v.val y.val)).closed) :
    (frame.rectangle y.val).support+s.h ≤ p 0 := by
  have hg := ((xy_window_gate s y v x hp hw).2 0).1
  change (frame.rectangle y.val).support+99/100 ≤ p 0 at hg
  linarith [s.hsmall]

theorem xy_outside_ports (s : CapAssembly.Setup frame) (x : XLabel frame) (y : YLabel frame) :
    XRouteOutsideYPorts s (profile s x) y.val := by
  apply xRouteOutsideYPorts_of_carrier_windows
  intro v hv _ p hp hw
  apply xy_window s y ⟨v,hv⟩ x hp
  intro j
  fin_cases j
  · exact ⟨hw.1, hw.2.1⟩
  · exact ⟨hw.2.2.1, hw.2.2.2⟩

theorem cap_foreign_window (s : CapAssembly.Setup frame) (z : ZLabel frame)
    (x v : XLabel frame) (hne : x ≠ v) :
    Disjoint (profile s x).carrier
      (motionWindow (s.xPort z.val v.val v.property).eta (frame.rectangle z.val).support).closed :=
  (foreign_obstacle s x (.inl (z,v)) hne).mono Set.Subset.rfl
    ((capTerminal s (z,v)).motionWindow_subset_obstacle (width (V := V)))

theorem cap_own_right (s : CapAssembly.Setup frame) (z : ZLabel frame)
    (hzk : z.val ≠ s.key) (x : XLabel frame) {p : PlanePoint}
    (hp : p ∈ (profile s x).carrier)
    (hw : p ∈ (motionWindow (s.xPort z.val x.val x.property).eta
      (frame.rectangle z.val).support).closed) :
    (s.xPort z.val x.val x.property).eta+1/2 ≤ p 0 := by
  exact (capTerminal s (z,x)).capRight_gate_right
    (by simp [capTerminal, CapAssembly.Setup.xCapTerminal, hzk])
    (cap_window s z x x hp hw).2

theorem xz_windows (s : CapAssembly.Setup frame) (z : ZLabel frame)
    (hzk : z.val ≠ s.key) (x : XLabel frame) :
    XCapRouteWindows s z.val x.val x.property (profile s x) where
  foreign v hv hne := cap_foreign_window s z x ⟨v,hv⟩
    (fun he => hne (congrArg Subtype.val he).symm)
  own p hp hw := cap_own_right s z hzk x hp hw

theorem key_window (s : CapAssembly.Setup frame) (v x : XLabel frame)
    {p : PlanePoint} (hp : p ∈ (profile s x).carrier)
    (hw : p ∈ upwardRootStrip (s.xPort s.key v.val v.property).eta
      (frame.rectangle s.key).support) :
    x = v ∧ p ∈ (rootHostGate (s.xPort s.key v.val v.property).eta
      (frame.rectangle s.key).support).closed := by
  let z : ZLabel frame := ⟨s.key, s.key_normal⟩
  have hk : (capTerminal s (z,v)).kind = .root := by
    simp [capTerminal, CapAssembly.Setup.xCapTerminal, z]
  have h := (hooks s (routed s)).attach_window (.inl (z,v))
    (upwardRootStrip (s.xPort s.key v.val v.property).eta (frame.rectangle s.key).support)
    (capTerminal s (z,v)).actualGate.closed
    ((capTerminal s (z,v)).rootStrip_subset_obstacle hk (width (V := V)))
    ((capTerminal s (z,v)).virtualGate_disjoint_rootStrip hk (width (V := V)))
    (fun _ hhook hwin => (capTerminal s (z,v)).adapter_rootStrip
      (width_bounds (V := V)).1 (width_bounds (V := V)).2 hhook hwin) x hp hw
  simpa only [RouteCaps.Terminal.actualGate, hk] using h

/-- All constructed routes stay low in every root row, even for nonedges. -/
theorem key_low (s : CapAssembly.Setup frame) (v x : XLabel frame)
    {p : PlanePoint} (hp : p ∈ (profile s x).carrier)
    (hlo : (s.xPort s.key v.val v.property).eta-1 ≤ p 0)
    (hhi : p 0 ≤ (s.xPort s.key v.val v.property).eta+1) :
    p 1 ≤ (frame.rectangle s.key).support-1/2 := by
  by_contra hn
  have hwin : p ∈ upwardRootStrip (s.xPort s.key v.val v.property).eta
      (frame.rectangle s.key).support := ⟨hlo,hhi,by linarith⟩
  have hg := ((key_window s v x hp hwin).2 1).2
  change p 1 ≤ (frame.rectangle s.key).support-99/100 at hg
  linarith

#print axioms foreign_fixed
#print axioms xy_window
#print axioms xy_outside_ports
#print axioms xz_windows
#print axioms key_low

end
end RouteX
end BlockGeom
end Conj1
