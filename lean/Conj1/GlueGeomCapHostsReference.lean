import Mathlib
import Conj1.GlueGeomCapHostsIndexed

/-! The complete reference gate list for routing, and its exact relation to
the final gates of the actual material. No deletion-order filter is used. -/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

namespace GlobalLayout

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

def capHostReferenceGates (v : V) : List Rect := by
  classical
  exact s.labels.filterMap (fun z =>
    if (frame.rectangle z).normal = .z then
      (s.capChoice z v).map (s.capHostReferenceGate z) else none)

def capHostGateMap (v : V) (r : Rect) : Rect :=
  if (frame.rectangle v).normal = .x then r
  else mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall])) r

theorem capChoice_gate (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) :
    (s.capHostPatch z v p).gate = s.capHostGateMap v (s.capHostReferenceGate z p) := by
  rw [s.capHostPatch_gate, (s.capChoice_host_data z v hp).1]
  rfl

theorem mem_capHostReferenceGates (v : V) (r : Rect) :
    r ∈ s.capHostReferenceGates v ↔ ∃ z, (frame.rectangle z).normal = .z ∧
      ∃ p : CapPort (s.capData z), s.capChoice z v = some p ∧
        s.capHostReferenceGate z p = r := by
  classical
  constructor
  · intro hr
    obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hr
    by_cases hn : (frame.rectangle z).normal = .z
    · cases hc : s.capChoice z v with
      | none => simp [hn, hc] at hz
      | some p =>
        have he : s.capHostReferenceGate z p = r := by simpa [hn, hc] using hz
        exact ⟨z, hn, p, hc, he⟩
    · simp [hn] at hz
  · rintro ⟨z, hn, p, hp, rfl⟩
    exact List.mem_filterMap.mpr ⟨z, s.mem_labels z, by simp [hn, hp]⟩

/-- Exact list equality, preserving multiplicity and label order. -/
theorem capHostPatches_gates (v : V) :
    (s.capHostPatches v).map CapHosts.Patch.gate =
      (s.capHostReferenceGates v).map (s.capHostGateMap v) := by
  classical
  unfold capHostPatches capHostReferenceGates
  generalize s.labels = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    by_cases hz : (frame.rectangle z).normal = .z
    · cases hp : s.capChoice z v with
      | none => simp [hz, hp, ih]
      | some p => simp [hz, hp, ih, s.capChoice_gate z v hp]
    · simp [hz, ih]

/-- A route containing the mapped complete reference list contains each
actual attachment gate. Together with capHostPatches_attached this is hjoin. -/
theorem capHostPatches_gates_subset (v : V) (route : Profile)
    (hgates : ∀ r ∈ s.capHostReferenceGates v,
      (s.capHostGateMap v r).closed ⊆ route.carrier) :
    ∀ p ∈ s.capHostPatches v, p.gate.closed ⊆ route.carrier := by
  intro p hp
  have hm : p.gate ∈ (s.capHostPatches v).map CapHosts.Patch.gate :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [s.capHostPatches_gates] at hm
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
  simpa [he] using hgates r hr

#print axioms capHostPatches_gates
#print axioms capHostPatches_gates_subset

end GlobalLayout
end
end GlueGeom
end Conj1
