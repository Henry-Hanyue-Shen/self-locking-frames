import Mathlib
import Conj1.GlueGeomXYHosts
import Conj1.GlueGeomCapHostsReference

/-!
# One actual complete original panel per input vertex

The routing input is the explicit reference gate list below. Given actual
routed core Profiles containing those gates, the constructor attaches EVERY
cap port and EVERY low XY port, using proved positive-area overlaps. The
rectangle list is exact. Z panels use the single complete cap constructed
earlier. This file does not assume a final Design or a contact/motion claim.
Existence of the routed cores and their geometric exclusions belongs to the
fixed-gate routing application; it is not asserted here as an axiom.
-/

namespace Conj1
namespace GlueGeom

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

namespace XYLayout

variable (t : XYLayout s)

def fixedPatches (v : V) : List (CapHosts.Patch s.h) := by
  classical
  exact match (frame.rectangle v).normal with
    | .x => s.capHostPatches v ++ t.xHostPatches v
    | .y => s.capHostPatches v ++ if t.hasMacro v then [t.macroPatch v] else []
    | .z => []

/-- Canonical complete routing input. X gates are unchanged by Phi; Y gates
are mapped together with the routed core only AFTER a common h is chosen. -/
def referenceGates (v : V) : List Rect := by
  classical
  exact match (frame.rectangle v).normal with
    | .x => s.capHostReferenceGates v ++ (t.xHostPatches v).map CapHosts.Patch.gate
    | .y => s.capHostReferenceGates v ++ if t.hasMacro v then [(t.bandData v).gate] else []
    | .z => []

theorem fixedPatches_attached (v : V) (p : CapHosts.Patch s.h)
    (hp : p ∈ t.fixedPatches v) : p.Attached := by
  classical
  cases hn : (frame.rectangle v).normal with
  | x =>
    have hm : p ∈ s.capHostPatches v ∨ p ∈ t.xHostPatches v := by
      simpa [fixedPatches, hn] using hp
    rcases hm with hm | hm
    · exact s.capHostPatches_attached v p hm
    · exact t.xHostPatches_attached v p hm
  | y =>
    by_cases he : t.hasMacro v
    · have hm : p ∈ s.capHostPatches v ∨ p = t.macroPatch v := by
        simpa [fixedPatches, hn, he] using hp
      rcases hm with hm | rfl
      · exact s.capHostPatches_attached v p hm
      · exact t.macroPatch_attached v
    · exact s.capHostPatches_attached v p (by simpa [fixedPatches, hn, he] using hp)
  | z => simp [fixedPatches, hn] at hp

theorem fixedPatches_original_data (v : V) (p : CapHosts.Patch s.h)
    (hp : p ∈ t.fixedPatches v) :
    p.normal = (frame.rectangle v).normal ∧ p.support = (frame.rectangle v).support := by
  classical
  cases hn : (frame.rectangle v).normal with
  | x =>
    have hm : p ∈ s.capHostPatches v ∨ p ∈ t.xHostPatches v := by
      simpa [fixedPatches, hn] using hp
    rcases hm with hm | hm
    · simpa [hn] using s.capHostPatches_original_data v p hm
    · obtain ⟨y, _, _, rfl⟩ := (t.mem_xHostPatches v p).mp hm
      simp [hn]
  | y =>
    by_cases he : t.hasMacro v
    · have hm : p ∈ s.capHostPatches v ∨ p = t.macroPatch v := by
        simpa [fixedPatches, hn, he] using hp
      rcases hm with hm | rfl
      · simpa [hn] using s.capHostPatches_original_data v p hm
      · simp [hn]
    · simpa [hn] using s.capHostPatches_original_data v p
        (by simpa [fixedPatches, hn, he] using hp)
  | z => simp [fixedPatches, hn] at hp

theorem fixedPatches_gates (v : V) :
    (t.fixedPatches v).map CapHosts.Patch.gate =
      (t.referenceGates v).map (s.capHostGateMap v) := by
  classical
  cases hn : (frame.rectangle v).normal with
  | x =>
    simp only [fixedPatches, referenceGates, hn, List.map_append, s.capHostPatches_gates]
    congr 1
    simp [GlobalLayout.capHostGateMap, hn]
  | y =>
    by_cases he : t.hasMacro v
    · simp [fixedPatches, referenceGates, hn, he, s.capHostPatches_gates,
        GlobalLayout.capHostGateMap, finalGate]
    · simp [fixedPatches, referenceGates, hn, he, s.capHostPatches_gates]
  | z => simp [fixedPatches, referenceGates, hn]

/-- Actual output data of routing. The geometric exclusion properties are
additional statements about THIS reference family, not extra phantom material. -/
structure RoutedCores where
  reference : V → Profile
  gates : ∀ v, ∀ r ∈ t.referenceGates v, r.closed ⊆ (reference v).carrier

namespace RoutedCores

variable {t} (r : t.RoutedCores)

def finalRoute (v : V) : Profile :=
  if (frame.rectangle v).normal = .x then r.reference v
  else stretchProfile (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) (r.reference v)

theorem mapped_gate_subset (v : V) (q : Rect) (hq : q ∈ t.referenceGates v) :
    (s.capHostGateMap v q).closed ⊆ (r.finalRoute v).carrier := by
  by_cases hn : (frame.rectangle v).normal = .x
  · simpa [finalRoute, GlobalLayout.capHostGateMap, hn] using r.gates v q hq
  · simp only [finalRoute, GlobalLayout.capHostGateMap, hn, if_false,
      stretchProfile, mapRect_closed, mapProfile_carrier]
    exact Set.image_mono (r.gates v q hq)

theorem fixed_gate_subset (v : V) (p : CapHosts.Patch s.h) (hp : p ∈ t.fixedPatches v) :
    p.gate.closed ⊆ (r.finalRoute v).carrier := by
  have hm : p.gate ∈ (t.fixedPatches v).map CapHosts.Patch.gate :=
    List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [t.fixedPatches_gates] at hm
  obtain ⟨q, hq, he⟩ := List.mem_map.mp hm
  simpa only [he] using r.mapped_gate_subset v q hq

def hostProfile (v : V) : Profile :=
  mergeStarProfiles (r.finalRoute v) ((t.fixedPatches v).map CapHosts.Patch.profile) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact p.overlaps_route (t.fixedPatches_attached v p hp) (r.finalRoute v)
      (r.fixed_gate_subset v p hp))

theorem hostProfile_rectangles (v : V) :
    (r.hostProfile v).rectangles = (r.finalRoute v).rectangles ++
      (t.fixedPatches v).flatMap (fun p => p.profile.rectangles) := by
  simp only [hostProfile, mergeStarProfiles_rectangles, List.flatMap_map, Function.comp_def]

theorem mem_hostProfile_rectangles (v : V) (q : Rect) :
    q ∈ (r.hostProfile v).rectangles ↔ q ∈ (r.finalRoute v).rectangles ∨
      ∃ p ∈ t.fixedPatches v, q ∈ p.profile.rectangles := by
  rw [r.hostProfile_rectangles, List.mem_append, List.mem_flatMap]

def originalPlate (v : V) : Plate :=
  if (frame.rectangle v).normal = .z then s.capPlate v
  else {
    normal := (frame.rectangle v).normal
    support := (frame.rectangle v).support
    halfThickness := s.h
    thickness_pos := s.hpos
    profile := r.hostProfile v }

@[simp] theorem originalPlate_normal (v : V) :
    (r.originalPlate v).normal = (frame.rectangle v).normal := by
  unfold originalPlate
  split_ifs with hv <;> simp [hv]

@[simp] theorem originalPlate_support (v : V) :
    (r.originalPlate v).support = (frame.rectangle v).support := by
  unfold originalPlate
  split_ifs <;> rfl

@[simp] theorem originalPlate_thickness (v : V) :
    (r.originalPlate v).halfThickness = s.h := by
  unfold originalPlate
  split_ifs <;> rfl

theorem originalPlate_eq_cap (v : V) (hv : (frame.rectangle v).normal = .z) :
    r.originalPlate v = s.capPlate v := by simp [originalPlate, hv]

theorem originalPlate_profile (v : V) (hv : (frame.rectangle v).normal ≠ .z) :
    (r.originalPlate v).profile = r.hostProfile v := by simp [originalPlate, hv]

theorem mem_originalPlate_boxes (v : V) (hv : (frame.rectangle v).normal ≠ .z) (b : Box) :
    b ∈ (r.originalPlate v).boxes ↔
      ∃ q, (q ∈ (r.finalRoute v).rectangles ∨
        ∃ p ∈ t.fixedPatches v, q ∈ p.profile.rectangles) ∧
        q.extrude (frame.rectangle v).normal (frame.rectangle v).support s.h s.hpos.le = b := by
  simp only [Plate.boxes, r.originalPlate_profile v hv, List.mem_map,
    r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness,
    r.mem_hostProfile_rectangles]

end RoutedCores
end XYLayout

#print axioms XYLayout.fixedPatches_attached
#print axioms XYLayout.RoutedCores.hostProfile
#print axioms XYLayout.RoutedCores.originalPlate
#print axioms XYLayout.RoutedCores.mem_originalPlate_boxes

end
end GlueGeom
end Conj1
