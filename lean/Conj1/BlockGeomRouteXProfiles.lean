import Mathlib
import Conj1.BlockGeomRouteXFamily
import Conj1.BlockGeomRoutingAttached
import Conj1.BlockGeomRouteAdapters
import Conj1.BlockGeomActualWindows

/-!
# Actual X routing profiles with every finite gate adapter attached

Routes are chosen from the proved finite routing construction. Only the
literal cap/root/XY adapters are attached. All actual xPatches gates are
then covered, including the missing-key pad; no gate premise is supplied.
-/

namespace Conj1
namespace BlockGeom
namespace RouteX

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem xy_height (s : CapAssembly.Setup frame) (x : XLabel frame) (y : YLabel frame) :
    xyPairHeight (s.axisMin .z) (s.index x.val) (s.index y.val) = s.xyHeight x.val y.val := by
  simp [xyPairHeight, CapAssembly.Setup.xyHeight]

def hook (s : CapAssembly.Setup frame) : TerminalIndex frame → Profile
  | .inl p => (capTerminal s p).adapter (width (V := V)) (width_bounds (V := V)).1
  | .inr p => RouteAdapters.xyAdapter (frame.rectangle p.1.val).support
      (xyPairHeight (s.axisMin .z) (s.index p.2.val) (s.index p.1.val))
      (width (V := V)) (width_bounds (V := V)).1

def hooks (s : CapAssembly.Setup frame) (r : RoutingInput.Routed (family s)) :
    RoutingInput.HookFamily r where
  profile := hook s
  overlaps := by
    intro i
    cases i with
    | inl p =>
      apply (capTerminal s p).adapter_overlaps_route (width_bounds (V := V)).1
      exact ((capTerminal s p).entry_subset_lead (width_bounds (V := V)).1
        (family s).floor).trans (r.lead_subset (.inl p))
    | inr p =>
      apply RouteAdapters.xyAdapter_overlaps_route
      exact (RouteAdapters.xyEntry_subset_lead (s.axisMin .y) (s.axisMin .z)
        (frame.rectangle p.1.val).support (s.index p.2.val) (s.index p.1.val)
        (s.min_le_support .y p.1.val p.1.property) (family s).floor).trans
          (r.lead_subset (.inr p))
  contained := by
    intro i
    cases i with
    | inl p =>
      exact (capTerminal s p).adapter_subset_package (width_bounds (V := V)).1
        (width_bounds (V := V)).2 (family s).floor
    | inr p =>
      exact RouteAdapters.xyAdapter_subset_package (s.axisMin .y) (s.axisMin .z)
        (frame.rectangle p.1.val).support (s.index p.2.val) (s.index p.1.val)
        (s.min_le_support .y p.1.val p.1.property) (family s).floor
  packages_disjoint i j hij := by
    simpa only [family, RoutingInput.NumericFamily.toFamily, numericFamily, terminal_package] using
      packages_disjoint s i j hij (family s).floor

def routed (s : CapAssembly.Setup frame) : RoutingInput.Routed (family s) :=
  Classical.choice (routed_nonempty s)

def profile (s : CapAssembly.Setup frame) (x : XLabel frame) : Profile :=
  (hooks s (routed s)).attach x

theorem profile_carrier (s : CapAssembly.Setup frame) (x : XLabel frame) :
    (profile s x).carrier = ((routed s).profile x).carrier ∪
      {p | ∃ i, label i = x ∧ p ∈ (hook s i).carrier} :=
  (hooks s (routed s)).attach_carrier x

theorem disjoint (s : CapAssembly.Setup frame) (x v : XLabel frame) (hne : x ≠ v) :
    Disjoint (profile s x).carrier (profile s v).carrier :=
  (hooks s (routed s)).attach_disjoint x v hne

theorem cap_gate (s : CapAssembly.Setup frame) (z : ZLabel frame) (x : XLabel frame) :
    (capTerminal s (z,x)).actualGate.closed ⊆ (profile s x).carrier :=
  (hooks s (routed s)).attach_contains (.inl (z,x))
    ((capTerminal s (z,x)).actualGate_subset_adapter _ (width_bounds (V := V)).1)

theorem xy_gate (s : CapAssembly.Setup frame) (y : YLabel frame) (x : XLabel frame) :
    (xyXGate (frame.rectangle y.val).support (s.xyHeight x.val y.val)).closed ⊆
      (profile s x).carrier := by
  have h := (hooks s (routed s)).attach_contains (.inr (y,x))
    (RouteAdapters.xyAdapter_contains_gate (frame.rectangle y.val).support
      (xyPairHeight (s.axisMin .z) (s.index x.val) (s.index y.val))
      (width (V := V)) (width_bounds (V := V)).1)
  simpa only [xy_height s x y] using h

/-- Complete actual graph-selected gates, without any route/gate assumption. -/
theorem patch_gates (s : CapAssembly.Setup frame) (x : XLabel frame)
    (p : HostPatch s.h) (hp : p ∈ s.xPatches x.val x.property) :
    p.gate.closed ⊆ (profile s x).carrier := by
  classical
  simp only [CapAssembly.Setup.xPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · simpa only [CapAssembly.Setup.xRootPatch, HostPatch.gate,
      capTerminal, CapAssembly.Setup.xCapTerminal, if_pos rfl, RouteCaps.Terminal.actualGate] using
      cap_gate s ⟨s.key, s.key_normal⟩ x
  · obtain ⟨z, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xCapChoice at hchoice
    split at hchoice
    · rename_i hz
      have heq := Option.some.inj hchoice
      subst p
      by_cases hr : s.rank x.val < s.rank z
      · simpa [HostPatch.gate, hr, capTerminal, CapAssembly.Setup.xCapTerminal,
          hz.2.2, RouteCaps.Terminal.actualGate, ordinaryHostGate] using
          cap_gate s ⟨z, hz.2.1⟩ x
      · simpa [HostPatch.gate, hr, capTerminal, CapAssembly.Setup.xCapTerminal,
          hz.2.2, RouteCaps.Terminal.actualGate, ordinaryHostGate] using
          cap_gate s ⟨z, hz.2.1⟩ x
    · simp at hchoice
  · obtain ⟨y, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xXYChoice at hchoice
    split at hchoice
    · rename_i hy
      have heq := Option.some.inj hchoice
      subst p
      exact xy_gate s ⟨y, hy.2⟩ x
    · simp at hchoice

/-- The complete closed obstacle of every foreign terminal remains empty. -/
theorem foreign_obstacle (s : CapAssembly.Setup frame) (x : XLabel frame)
    (i : TerminalIndex frame) (hne : x ≠ label i) :
    Disjoint (profile s x).carrier
      (GlueGeom.routingPlane ⁻¹' (terminal s i).obstacle (width (V := V))) :=
  (hooks s (routed s)).attach_foreign_obstacle x i hne

#print axioms hooks
#print axioms profile
#print axioms disjoint
#print axioms patch_gates
#print axioms foreign_obstacle

end
end RouteX
end BlockGeom
end Conj1
