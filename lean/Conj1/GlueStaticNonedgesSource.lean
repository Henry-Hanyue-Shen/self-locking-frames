import Mathlib
import Conj1.GlueGeomCapsIndexedMembership

/- -/

namespace Conj1
namespace GlueGeom
namespace GlobalLayout

open BlockGeom BlockGeom.Caps

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

private theorem choice_source (z : V) {p : CapPort (s.capData z)} (hp : p ∈ s.capChoices z) :
    ∃ v, s.capChoice z v = some p := by
  obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hp
  exact ⟨v, hv⟩

private theorem ordinary_choice_source (z : V) {p : OrdinaryPort (s.capData z)}
    (hp : p ∈ s.ordinaryPorts z) : ∃ v, s.capChoice z v = some (.ordinary p) := by
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
  cases q <;> simp at he
  subst p
  exact s.choice_source z hq

private theorem rootZ_choice_source (z : V) {p : KeyPort (s.capData z)}
    (hp : p ∈ s.rootZPorts z) : ∃ v, s.capChoice z v = some (.rootZ p) := by
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
  cases q <;> simp at he
  subst p
  exact s.choice_source z hq

private theorem rootY_choice_source (z : V) {p : GlobalCaps.RootYPort (s.capData z)}
    (hp : p ∈ s.rootYPorts z) : ∃ v, s.capChoice z v = some (.rootY p) := by
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
  cases q <;> simp at he
  subst p
  exact s.choice_source z hq

private theorem bridgeX_choice_source (z : V) {p : XPort (s.capData z)}
    (hp : p ∈ s.bridgeXPorts z) : ∃ v, s.capChoice z v = some (.bridgeX p) := by
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
  cases q <;> simp at he
  subst p
  exact s.choice_source z hq

private theorem bridgeY_choice_source (z : V) {p : YPort (s.capData z)}
    (hp : p ∈ s.bridgeYPorts z) : ∃ v, s.capChoice z v = some (.bridgeY p) := by
  obtain ⟨q, hq, he⟩ := List.mem_filterMap.mp hp
  cases q <;> simp at he
  subst p
  exact s.choice_source z hq

theorem cap_rect_source (z : V) {r : Rect} (hr : r ∈ (s.capPlate z).profile.rectangles) :
    r = mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) (core (s.capData z)) ∨
    ∃ v, ∃ p : CapPort (s.capData z), s.capChoice z v = some p ∧
      r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
        (globalScale_gt_one frame s.hpos s.hsmall) := by
  change r ∈ (GlobalCaps.finalProfile _ _ _ _ _ _ _ _ _).rectangles at hr
  rw [GlobalCaps.finalProfile_rectangles] at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    rw [GlobalCaps.referenceProfile_rectangles] at ha
    rcases List.mem_append.mp ha with ha | ha
    · rw [GlobalCaps.profile_rectangles] at ha
      rcases List.mem_append.mp ha with ha | ha
      · change a ∈ ordinaryRectangles _ (s.ordinaryPorts z) ++
          (s.rootZPorts z).flatMap KeyPort.rectangles at ha
        rcases List.mem_append.mp ha with ha | ha
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact Or.inl rfl
          · obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
            obtain ⟨v, hv⟩ := s.ordinary_choice_source z hp
            exact Or.inr ⟨v, .ordinary p, hv, List.mem_map.mpr ⟨a, hap, rfl⟩⟩
        · obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
          obtain ⟨v, hv⟩ := s.rootZ_choice_source z hp
          exact Or.inr ⟨v, .rootZ p, hv, List.mem_map.mpr ⟨a, hap, rfl⟩⟩
      · obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
        obtain ⟨v, hv⟩ := s.rootY_choice_source z hp
        exact Or.inr ⟨v, .rootY p, hv, List.mem_map.mpr ⟨a, hap, rfl⟩⟩
    · obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
      obtain ⟨v, hv⟩ := s.bridgeX_choice_source z hp
      exact Or.inr ⟨v, .bridgeX p, hv, List.mem_map.mpr ⟨a, hap, rfl⟩⟩
  · obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.mp hr
    obtain ⟨v, hv⟩ := s.bridgeY_choice_source z hp
    exact Or.inr ⟨v, .bridgeY p, hv, hrp⟩

#print axioms cap_rect_source

end GlobalLayout
end GlueGeom
end Conj1
