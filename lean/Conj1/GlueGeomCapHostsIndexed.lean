import Mathlib
import Conj1.GlueGeomCapHostsGates
import Conj1.GlueGeomCapIndexed

/-! Graph-selected cap-side host material, using the SAME global order/root
selection as the actual cap constructor. All original neighbours remain. -/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

namespace GlobalLayout

def CapPort.hostNormal {d : Data} : CapPort d → Axis
  | .ordinary (.xEarlier _) | .ordinary (.zEarlierX _) | .rootZ (.xHost _) | .bridgeX _ => .x
  | .ordinary (.yEarlier _) | .ordinary (.zEarlierY _) | .rootZ (.yHost _) |
      .rootY _ | .bridgeY _ => .y

def CapPort.hostSupport {d : Data} : CapPort d → ℝ
  | .ordinary (.xEarlier p) | .ordinary (.zEarlierX p) | .rootZ (.xHost p) | .bridgeX p => p.a
  | .ordinary (.yEarlier p) | .ordinary (.zEarlierY p) | .rootZ (.yHost p) | .bridgeY p => p.b
  | .rootY p => p.port.b

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

def rootZHostFramed (z v : V) : Bool := by
  classical
  exact decide (frame.graph.IsBridge s(z,v) ∨ s.distinguishedRootHost z v)

/-- The fixed gate BEFORE the h-dependent expansion. Its coordinates depend
only on the private slot and the original cap support, never on thickness. -/
def capHostReferenceGate (z : V) : CapPort (s.capData z) → Rect
  | .ordinary (.xEarlier p) => ordinaryHostGate .xBeforeZ p.eta (frame.rectangle z).support
  | .ordinary (.zEarlierX p) => ordinaryHostGate .zBeforeX p.eta (frame.rectangle z).support
  | .ordinary (.yEarlier p) => ordinaryHostGate .yBeforeZ p.xi (frame.rectangle z).support
  | .ordinary (.zEarlierY p) => ordinaryHostGate .zBeforeY p.xi (frame.rectangle z).support
  | .rootZ (.xHost p) => rootHostGate p.eta (frame.rectangle z).support
  | .rootZ (.yHost p) => rootHostGate p.xi (frame.rectangle z).support
  | .rootY p => rootHostGate p.port.xi (frame.rectangle z).support
  | .bridgeX p => ordinaryHostGate .xBeforeZ p.eta (frame.rectangle z).support
  | .bridgeY p => ordinaryHostGate .zBeforeY p.xi (frame.rectangle z).support

def capHostPatch (z v : V) : CapPort (s.capData z) → CapHosts.Patch s.h
  | .ordinary p => (CapHosts.ordinary (s.capData z) (frame.rectangle z).support p).stretchY
      (globalCut frame) (globalScale frame s.h) (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
  | .rootZ p => (CapHosts.rootZ (s.capData z) (frame.rectangle z).support
      (s.rootZHostFramed z v) p).stretchY
      (globalCut frame) (globalScale frame s.h) (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
  | .rootY p => (CapHosts.rootY (s.capData z) (frame.rectangle z).support p.port).stretchY
      (globalCut frame) (globalScale frame s.h) (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
  | .bridgeX p => CapHosts.bridgeX (s.capData z) (frame.rectangle z).support p
  | .bridgeY p => CapHosts.bridgeY (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) (frame.rectangle z).support p

@[simp] theorem capHostPatch_normal (z v : V) (p : CapPort (s.capData z)) :
    (s.capHostPatch z v p).normal = p.hostNormal := by
  cases p with
  | ordinary p => cases p <;> rfl
  | rootZ p => cases p <;> rfl
  | rootY p => rfl
  | bridgeX p => rfl
  | bridgeY p => rfl

@[simp] theorem capHostPatch_support (z v : V) (p : CapPort (s.capData z)) :
    (s.capHostPatch z v p).support = p.hostSupport := by
  cases p with
  | ordinary p => cases p <;> rfl
  | rootZ p => cases p <;> rfl
  | rootY p => rfl
  | bridgeX p => rfl
  | bridgeY p => rfl

theorem capHostPatch_gate (z v : V) (p : CapPort (s.capData z)) :
    (s.capHostPatch z v p).gate =
      if p.hostNormal = .x then s.capHostReferenceGate z p
      else mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (by linarith [globalScale_gt_one frame s.hpos s.hsmall])) (s.capHostReferenceGate z p) := by
  cases p with
  | ordinary p => cases p <;> rfl
  | rootZ p => cases p <;> rfl
  | rootY p => rfl
  | bridgeX p => rfl
  | bridgeY p => rfl

theorem capChoice_host_data (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) :
    p.hostNormal = (frame.rectangle v).normal ∧ p.hostSupport = (frame.rectangle v).support := by
  classical
  unfold capChoice at hp
  split_ifs at hp <;>
    simp_all [CapPort.hostNormal, CapPort.hostSupport, xPort, yPort, globalXPort, globalYPort]
  all_goals subst p <;>
    simp_all [CapPort.hostNormal, CapPort.hostSupport, xPort, yPort, globalXPort, globalYPort]

theorem capHostPatch_attached (z v : V) (p : CapPort (s.capData z)) :
    (s.capHostPatch z v p).Attached := by
  cases p with
  | ordinary p => exact CapHosts.Patch.attached_stretchY _ _ _ _ (CapHosts.ordinary_attached _ _ p)
  | rootZ p => exact CapHosts.Patch.attached_stretchY _ _ _ _ (CapHosts.rootZ_attached _ _ _ p)
  | rootY p => exact CapHosts.Patch.attached_stretchY _ _ _ _ (CapHosts.rootY_attached _ _ p.port)
  | bridgeX p => exact CapHosts.bridgeX_attached _ _ p
  | bridgeY p =>
    exact CapHosts.bridgeY_attached (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) (frame.rectangle z).support p
      (by have hp := s.every_yPort_left_of_cut z p; linarith)

/- -/
def capHostPatches (v : V) : List (CapHosts.Patch s.h) := by
  classical
  exact s.labels.filterMap (fun z =>
    if (frame.rectangle z).normal = .z then (s.capChoice z v).map (s.capHostPatch z v) else none)

theorem mem_capHostPatches (v : V) (q : CapHosts.Patch s.h) :
    q ∈ s.capHostPatches v ↔ ∃ z, (frame.rectangle z).normal = .z ∧
      ∃ p : CapPort (s.capData z), s.capChoice z v = some p ∧ s.capHostPatch z v p = q := by
  classical
  constructor
  · intro hq
    obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hq
    by_cases hn : (frame.rectangle z).normal = .z
    · cases hc : s.capChoice z v with
      | none => simp [hn, hc] at hz
      | some p =>
        have he : s.capHostPatch z v p = q := by simpa [hn, hc] using hz
        exact ⟨z, hn, p, hc, he⟩
    · simp [hn] at hz
  · rintro ⟨z, hn, p, hp, rfl⟩
    exact List.mem_filterMap.mpr ⟨z, s.mem_labels z, by simp [hn, hp]⟩

theorem capHostPatches_attached (v : V) (q : CapHosts.Patch s.h) (hq : q ∈ s.capHostPatches v) :
    q.Attached := by
  obtain ⟨z, _, p, _, rfl⟩ := (s.mem_capHostPatches v q).mp hq
  exact s.capHostPatch_attached z v p

theorem capHostPatches_original_data (v : V) (q : CapHosts.Patch s.h) (hq : q ∈ s.capHostPatches v) :
    q.normal = (frame.rectangle v).normal ∧ q.support = (frame.rectangle v).support := by
  obtain ⟨z, _, p, hp, rfl⟩ := (s.mem_capHostPatches v q).mp hq
  simpa using s.capChoice_host_data z v hp

def capHostProfile (v : V) (route : Profile)
    (hgates : ∀ p ∈ s.capHostPatches v, p.gate.closed ⊆ route.carrier) : Profile :=
  mergeStarProfiles route ((s.capHostPatches v).map CapHosts.Patch.profile) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact p.overlaps_route (s.capHostPatches_attached v p hp) route (hgates p hp))

theorem capHostProfile_rectangles (v : V) (route : Profile)
    (hgates : ∀ p ∈ s.capHostPatches v, p.gate.closed ⊆ route.carrier) :
    (s.capHostProfile v route hgates).rectangles = route.rectangles ++
      (s.capHostPatches v).flatMap (fun p => p.profile.rectangles) := by
  simp only [capHostProfile, mergeStarProfiles_rectangles, List.flatMap_map, Function.comp_def]

/-- Membership for full-material collision analysis: every rectangle is either
from the routed core or from an actual graph-selected cap port. -/
theorem mem_capHostProfile_rectangles (v : V) (route : Profile)
    (hgates : ∀ p ∈ s.capHostPatches v, p.gate.closed ⊆ route.carrier) (r : Rect) :
    r ∈ (s.capHostProfile v route hgates).rectangles ↔ r ∈ route.rectangles ∨
      ∃ z, (frame.rectangle z).normal = .z ∧
        ∃ p : CapPort (s.capData z), s.capChoice z v = some p ∧
          r ∈ (s.capHostPatch z v p).profile.rectangles := by
  rw [s.capHostProfile_rectangles, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (hr | ⟨q, hq, hr⟩)
    · exact Or.inl hr
    · obtain ⟨z, hz, p, hp, rfl⟩ := (s.mem_capHostPatches v q).mp hq
      exact Or.inr ⟨z, hz, p, hp, hr⟩
  · rintro (hr | ⟨z, hz, p, hp, hr⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨s.capHostPatch z v p,
        (s.mem_capHostPatches v _).mpr ⟨z, hz, p, hp, rfl⟩, hr⟩

#print axioms capChoice_host_data
#print axioms capHostPatch_attached
#print axioms capHostPatches_original_data
#print axioms capHostProfile

end GlobalLayout
end
end GlueGeom
end Conj1
