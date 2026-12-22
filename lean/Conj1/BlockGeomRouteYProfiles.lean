import Mathlib
import Conj1.BlockGeomRouteYFamily
import Conj1.BlockGeomRouteAdapters
import Conj1.BlockGeomRoutingAttached
import Conj1.BlockGeomRouteCapWindows
import Conj1.BlockGeomHostDisjoint

/-! Actual connected Y profiles with every physical adapter retained. -/

namespace Conj1
namespace BlockGeom
namespace RouteY

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def hook (s : CapAssembly.Setup frame) : TerminalIndex frame → Profile
  | .inl p => (capTerminal s p).adapter (width (V := V)) (width_bounds (V := V)).1
  | .inr y => RouteAdapters.macroAdapter (s.yBandData y.val).L (s.yBandData y.val).B
      (width (V := V)) (width_bounds (V := V)).1

def hooks (s : CapAssembly.Setup frame) : RoutingInput.HookFamily (routed s) where
  profile := hook s
  overlaps i := by
    cases i with
    | inl p =>
      apply (capTerminal s p).adapter_overlaps_route (width_bounds (V := V)).1
      exact ((capTerminal s p).entry_subset_lead (width_bounds (V := V)).1
        (family s).floor).trans ((routed s).lead_subset (.inl p))
    | inr y =>
      apply RouteAdapters.macroAdapter_overlaps_route
      exact (RouteAdapters.macroEntry_subset_lead (s.axisMin .x) (s.axisMin .z)
        (s.index y.val) (family s).floor).trans ((routed s).lead_subset (.inr y))
  contained i := by
    change (hook s i).carrier ⊆ GlueGeom.routingPlane ⁻¹'
      (terminal s i).package (width (V := V)) (family s).floor
    rw [terminal_package]
    cases i with
    | inl p =>
      exact (capTerminal s p).adapter_subset_package
        (width_bounds (V := V)).1 (width_bounds (V := V)).2 (family s).floor
    | inr y =>
      exact RouteAdapters.macroAdapter_subset_package
        (s.axisMin .x) (s.axisMin .z) (s.index y.val) (family s).floor
  packages_disjoint i j hij := by
    change Disjoint ((terminal s i).package (width (V := V)) (family s).floor)
      ((terminal s j).package (width (V := V)) (family s).floor)
    rw [terminal_package, terminal_package]
    exact packages_disjoint s i j hij (family s).floor

def profile (s : CapAssembly.Setup frame) (y : YLabel frame) : Profile :=
  (hooks s).attach y

theorem profile_carrier (s : CapAssembly.Setup frame) (y : YLabel frame) :
    (profile s y).carrier = ((routed s).profile y).carrier ∪
      {p | ∃ i, label i = y ∧ p ∈ (hook s i).carrier} :=
  (hooks s).attach_carrier y

theorem disjoint (s : CapAssembly.Setup frame) (y v : YLabel frame) (hne : y ≠ v) :
    Disjoint (profile s y).carrier (profile s v).carrier :=
  (hooks s).attach_disjoint y v hne

theorem cap_gate_subset_profile (s : CapAssembly.Setup frame)
    (p : ZLabel frame × YLabel frame) :
    (capTerminal s p).actualGate.closed ⊆ (profile s p.2).carrier :=
  (hooks s).attach_contains (.inl p)
    ((capTerminal s p).actualGate_subset_adapter (width (V := V)) (width_bounds (V := V)).1)

theorem macro_gate_subset_profile (s : CapAssembly.Setup frame) (y : YLabel frame) :
    (s.yBandData y.val).gate.closed ⊆ (profile s y).carrier :=
  (hooks s).attach_contains (.inr y)
    (RouteAdapters.macroAdapter_contains_gate (s.yBandData y.val)
      (width (V := V)) (width_bounds (V := V)).1)

theorem patch_gates (s : CapAssembly.Setup frame) (y : YLabel frame)
    (p : HostPatch s.h) (hp : p ∈ s.yPatches y.val y.property) :
    p.gate.closed ⊆ (profile s y).carrier := by
  classical
  simp only [CapAssembly.Setup.yPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · simpa [capTerminal, CapAssembly.Setup.yCapTerminal, RouteCaps.Terminal.actualGate,
      CapAssembly.Setup.yRootPatch, HostPatch.gate] using
      cap_gate_subset_profile s (⟨s.key, s.key_normal⟩, y)
  · obtain ⟨z, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.yCapChoice at hchoice
    split at hchoice
    · rename_i hz
      have heq := Option.some.inj hchoice
      subst p
      have hg := cap_gate_subset_profile s (⟨z, hz.2.1⟩, y)
      by_cases hr : s.rank y.val < s.rank z <;>
        simpa [capTerminal, CapAssembly.Setup.yCapTerminal, hz.2.2,
          RouteCaps.Terminal.actualGate, HostPatch.gate, hr, ordinaryHostGate] using hg
    · simp at hchoice
  · unfold CapAssembly.Setup.yMacroPatches at hp
    split at hp
    · simp at hp
    · have heq := List.mem_singleton.mp hp
      subst p
      exact macro_gate_subset_profile s y

theorem hook_left (s : CapAssembly.Setup frame) (i : TerminalIndex frame)
    {p : PlanePoint} (hp : p ∈ (hook s i).carrier) : p 0 ≤ s.axisMin .x-2 := by
  cases i with
  | inl q =>
    have hw := width_bounds (V := V)
    have hpack := (capTerminal s q).adapter_subset_package hw.1 hw.2 (family s).floor hp
    have hc := (capTerminal s q).package_horizontal hw.1 hw.2 hpack
    have hr := s.yColumn_far_left q.1.val q.2.val q.2.property
    change (capTerminal s q).row+2 < s.axisMin .x-80 at hr
    change (capTerminal s q).row-4 ≤ p 0 ∧ p 0 ≤ (capTerminal s q).row+3 at hc
    linarith [hc.2]
  | inr y =>
    have hg := RouteAdapters.macroAdapter_left (s.yBandData y.val).L
      (s.yBandData y.val).B (width (V := V)) (width_bounds (V := V)).1 hp
    change p 0 ≤ s.axisMin .x-2-9/100 at hg
    linarith

theorem whole_left (s : CapAssembly.Setup frame) (y : YLabel frame)
    {p : PlanePoint} (hp : p ∈ (profile s y).carrier) : p 0 ≤ s.axisMin .x-2 := by
  rw [profile_carrier] at hp
  rcases hp with hp | ⟨i, _, hp⟩
  · have hr := routed_left s (routed s) y hp
    linarith
  · exact hook_left s i hp

theorem terminal_cap_obstacle (s : CapAssembly.Setup frame)
    (p : ZLabel frame × YLabel frame) :
    (terminal s (.inl p)).obstacle (width (V := V)) =
      (capTerminal s p).obstacle (width (V := V)) := by
  classical
  by_cases hp : p.1.val = s.key <;>
    simp [RoutingInput.Terminal.obstacle, terminal, pole, gateX, level, radius, length,
      fin, core, isB, capTerminal, CapAssembly.Setup.yCapTerminal,
      RouteCaps.Terminal.obstacle, RouteCaps.Terminal.isBottom, RouteCaps.Terminal.finite, hp]

theorem terminal_cap_gate (s : CapAssembly.Setup frame)
    (p : ZLabel frame × YLabel frame) :
    (terminal s (.inl p)).gate (width (V := V)) =
      (capTerminal s p).gate (width (V := V)) := by
  classical
  by_cases hp : p.1.val = s.key <;>
    simp [RoutingInput.Terminal.gate, terminal, pole, gateX, level, isB,
      capTerminal, CapAssembly.Setup.yCapTerminal, RouteCaps.Terminal.gate,
      RouteCaps.Terminal.isBottom, hp]

theorem terminal_macro_obstacle (s : CapAssembly.Setup frame) (y : YLabel frame) :
    (terminal s (.inr y)).obstacle (width (V := V)) =
      (macroTerminal s y).obstacle (width (V := V)) := by
  simp [RoutingInput.Terminal.obstacle, terminal, pole, gateX, level, radius, length,
    fin, core, isB, RouteLow.Terminal.obstacle, macroTerminal, RouteLow.macroTerminal]

#print axioms hooks
#print axioms patch_gates
#print axioms disjoint
#print axioms whole_left

end
end RouteY
end BlockGeom
end Conj1
