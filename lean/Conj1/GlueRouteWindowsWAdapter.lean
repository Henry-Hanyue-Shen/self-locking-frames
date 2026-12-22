import Mathlib
import Conj1.GlueRoutingProfiles
import Conj1.GlueGeomRouteWindows

/-!
# The vertex-indexed adapter for the actual class routes

The routing construction supplies one attached profile for each X or Y label.
This file puts those same profiles on the original vertex type and proves the
complete gate and reference-window contracts. The Z branch is unused by those
contracts and is filled with the already constructed cap profile. No inhabited
instance for either normal class is needed.

Existence of `ClassRouteProfiles` is supplied by the routing construction; this
adapter does not assert existence from its interface alone.
-/

namespace Conj1
namespace GlueRouteWindowsW

noncomputable section
attribute [local instance] Classical.propDecidable

open GlueGeom GlueGeom.GlobalLayout GlueRoutingApp

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/-- Use the actual attached class profiles on precisely their original labels. -/
def classReference (d : ClassRouteProfiles s t) (v : V) : Profile :=
  if hx : (frame.rectangle v).normal = .x then d.xprofile ⟨v, hx⟩
  else if hy : (frame.rectangle v).normal = .y then d.yprofile ⟨v, hy⟩
  else (s.capPlate v).profile

@[simp] theorem classReference_x (d : ClassRouteProfiles s t) {v : V}
    (hv : (frame.rectangle v).normal = .x) :
    classReference d v = d.xprofile ⟨v, hv⟩ := by
  simp [classReference, hv]

@[simp] theorem classReference_y (d : ClassRouteProfiles s t) {v : V}
    (hv : (frame.rectangle v).normal = .y) :
    classReference d v = d.yprofile ⟨v, hv⟩ := by
  simp [classReference, hv]

@[simp] theorem classReference_z (d : ClassRouteProfiles s t) {v : V}
    (hv : (frame.rectangle v).normal = .z) :
    classReference d v = (s.capPlate v).profile := by
  simp [classReference, hv]

/-- Every gate in the literal reference list is contained in its actual route. -/
theorem classReference_gates (d : ClassRouteProfiles s t) :
    ∀ v, ∀ g ∈ t.referenceGates v, g.closed ⊆ (classReference d v).carrier := by
  intro v g hg
  cases hv : (frame.rectangle v).normal with
  | x =>
    rw [classReference_x d hv]
    have hm : g ∈ s.capHostReferenceGates v ∨
        g ∈ (t.xHostPatches v).map CapHosts.Patch.gate := by
      simpa only [XYLayout.referenceGates, hv, List.mem_append] using hg
    rcases hm with hc | hx
    · obtain ⟨z, hz, p, hp, rfl⟩ := (s.mem_capHostReferenceGates v g).mp hc
      have he : frame.graph.Adj z v :=
        (s.capChoice_present z v hz).mp (by simp [hp])
      exact d.facts.capX_gate ⟨(z, v), hz, hv, he⟩ p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      obtain ⟨y, hy, he, rfl⟩ := (t.mem_xHostPatches v q).mp hq
      rw [t.xHostPatch_gate]
      exact d.facts.xy_gate ⟨(y, v), hy, hv, he⟩
  | y =>
    rw [classReference_y d hv]
    have hm : g ∈ s.capHostReferenceGates v ∨
        (t.hasMacro v ∧ g = (t.bandData v).gate) := by
      by_cases hh : t.hasMacro v <;>
        simpa [XYLayout.referenceGates, hv, hh] using hg
    rcases hm with hc | ⟨hh, rfl⟩
    · obtain ⟨z, hz, p, hp, rfl⟩ := (s.mem_capHostReferenceGates v g).mp hc
      have he : frame.graph.Adj z v :=
        (s.capChoice_present z v hz).mp (by simp [hp])
      exact d.facts.capY_gate ⟨(z, v), hz, hv, he⟩ p hp
    · exact d.facts.macro_gate ⟨v, hv⟩ hh
  | z => simp [XYLayout.referenceGates, hv] at hg

/-- The same vertex-indexed family, with all actual cap/XY/macro gates attached. -/
def routedCores (d : ClassRouteProfiles s t) : t.RoutedCores where
  reference := classReference d
  gates := classReference_gates d

@[simp] theorem routedCores_reference (d : ClassRouteProfiles s t) :
    (routedCores d).reference = classReference d := rfl

/-- All five reference-window obligations hold for these very same cores. -/
theorem routeWindows (d : ClassRouteProfiles s t) :
    t.RouteWindows (routedCores d).reference := by
  change t.RouteWindows (classReference d)
  constructor
  · intro u v hne hn hnz
    cases hu : (frame.rectangle u).normal with
    | x =>
      have hv : (frame.rectangle v).normal = .x := hn.symm.trans hu
      rw [classReference_x d hu, classReference_x d hv]
      exact d.facts.separateX ⟨u, hu⟩ ⟨v, hv⟩
        (fun h => hne (congrArg Subtype.val h))
    | y =>
      have hv : (frame.rectangle v).normal = .y := hn.symm.trans hu
      rw [classReference_y d hu, classReference_y d hv]
      exact d.facts.separateY ⟨u, hu⟩ ⟨v, hv⟩
        (fun h => hne (congrArg Subtype.val h))
    | z => exact (hnz hu).elim
  · intro z v w hz he hw p hp
    cases hv : (frame.rectangle v).normal with
    | x =>
      have hwx : (frame.rectangle w).normal = .x := hw.trans hv
      rw [classReference_x d hwx]
      exact d.facts.capX_window ⟨(z, v), hz, hv, he⟩ ⟨w, hwx⟩ p hp
    | y =>
      have hwy : (frame.rectangle w).normal = .y := hw.trans hv
      rw [classReference_y d hwy]
      exact d.facts.capY_window ⟨(z, v), hz, hv, he⟩ ⟨w, hwy⟩ p hp
    | z =>
      exact (((frame.adjacency z v).mp he).1 (hz.trans hv.symm)).elim
  · intro y x w hy hx he hw
    rw [classReference_x d hw]
    exact d.facts.xy_window ⟨(y, x), hy, hx, he⟩ ⟨w, hw⟩
  · intro y w hy hw hm
    rw [classReference_y d hw]
    exact d.facts.macro_window ⟨y, hy⟩ ⟨w, hw⟩ hm
  · intro y hy p hp
    rw [classReference_y d hy] at hp
    exact d.facts.left ⟨y, hy⟩ p hp

end
end GlueRouteWindowsW
end Conj1

#print axioms Conj1.GlueRouteWindowsW.classReference_gates
#print axioms Conj1.GlueRouteWindowsW.routedCores
#print axioms Conj1.GlueRouteWindowsW.routeWindows
