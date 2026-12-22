import Mathlib
import Conj1.BlockTwoNormalCycleFamily
import Conj1.BlockTwoNormalCycleMaterial

/- -/

namespace Conj1.BlockTwoNormalCycle.Static

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem X_solid (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) {i : V} (hi : (frame.rectangle i).normal = .x)
    {x : Point} (hx : x ∈ (Family.plate frame K c g i).solid) :
    ((frame.rectangle i).support - g.h ≤ x .x ∧
      x .x ≤ (frame.rectangle i).support + g.h) ∧
      Axis.x.project x ∈ (Family.xProfile frame K c g i).carrier := by
  have hp := (solid_iff (Family.plate frame K c g i) x).mp hx
  simpa only [Family.plate_normal, Family.plate_support, Family.plate_thickness,
    Family.plate_profile_X frame K c g hi, hi] using hp

theorem Y_solid (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) {j : V} (hj : (frame.rectangle j).normal = .y)
    {x : Point} (hx : x ∈ (Family.plate frame K c g j).solid) :
    ((frame.rectangle j).support - g.h ≤ x .y ∧
      x .y ≤ (frame.rectangle j).support + g.h) ∧
      Axis.y.project x ∈
        (YProfiles.profile frame K c g.h g.h_pos g.h_small j).carrier := by
  rw [Family.plate_Y frame K c g hj] at hx
  exact (solid_iff (YProfiles.plate frame K c g.h g.h_pos g.h_small j) x).mp hx

/-- Every actual Y point is rear-spine material or belongs to a true-edge
module. The latter conclusion retains the precise module, not just a box. -/
theorem Y_material (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) {j : V} (hj : (frame.rectangle j).normal = .y)
    {x : Point} (hx : x ∈ (Family.plate frame K c g j).solid) :
    x .x ≤ GlueGeom.globalCut frame + 1/10 ∨
      ∃ i, frame.graph.Adj i j ∧ (frame.rectangle i).normal = .x ∧
        Axis.y.project x ∈ (YProfiles.piece frame K c g.h g.h_pos g.h_small i j).carrier ∧
        |x .z - Coordinates.portHeight i j| ≤ 11*g.h := by
  obtain ⟨r, hr, hp⟩ := (Y_solid frame K c g hj hx).2
  rcases YProfiles.material_cases frame K c g.h g.h_pos g.h_small j hr hp with
    ⟨_, hrear⟩ | ⟨i, hij, hi, hr, hz⟩
  · exact Or.inl hrear
  · exact Or.inr ⟨i, hij, hi, ⟨r, hr, hp⟩, hz⟩

theorem projection_in_protection (frame : EndpointFrame V) (g : Geometry.Data frame)
    (i j : V) {x : Point}
    (hy : (frame.rectangle j).support - g.h ≤ x .y ∧
      x .y ≤ (frame.rectangle j).support + g.h)
    (hz : |x .z - Coordinates.portHeight i j| ≤ 11*g.h) :
    Axis.x.project x ∈ (Coordinates.protection frame i j).closed := by
  apply (Routing.mem_box _ _ _).mpr
  change |x .y - (frame.rectangle j).support| ≤ 1 ∧
    |x .z - Coordinates.portHeight i j| ≤ 1
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, ?_⟩ <;> linarith [g.h_small, hy.1, hy.2]

/-- Even a single CLOSED common point forces the intended graph edge. -/
theorem XY_touching_adj (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x) (hj : (frame.rectangle j).normal = .y)
    (ht : Touching (Family.plate frame K c g i) (Family.plate frame K c g j)) :
    frame.graph.Adj i j := by
  obtain ⟨x, hxi, hxj⟩ := ht
  have hX := X_solid frame K c g hi hxi
  have hY := Y_solid frame K c g hj hxj
  rcases Y_material frame K c g hj hxj with hrear | ⟨k, hkj, _, hp, hz⟩
  · have hb := Coordinates.rear_spine_behind frame g.h_small i
    exact (by linarith [hX.1.1] : False).elim
  · have hq := projection_in_protection frame g k j hY.1 hz
    have hik : i = k := by
      by_contra hne
      exact Set.disjoint_left.mp (Family.xProfile_foreign_protection frame K c g hne j)
        hX.2 hq
    simpa only [hik] using hkj

theorem XY_not_touching (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x) (hj : (frame.rectangle j).normal = .y)
    (hne : ¬ frame.graph.Adj i j) :
    ¬ Touching (Family.plate frame K c g i) (Family.plate frame K c g j) :=
  fun ht => hne (XY_touching_adj frame K c g hi hj ht)

/-- The entire key-host piece, including its full left extension, stops at
the key's original support. -/
theorem key_piece_rear (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (j : V) {x : Point}
    (hy : (frame.rectangle j).support - g.h ≤ x .y ∧
      x .y ≤ (frame.rectangle j).support + g.h)
    (hp : Axis.y.project x ∈
      (YProfiles.piece frame K c g.h g.h_pos g.h_small K j).carrier) :
    x .x ≤ (frame.rectangle K).support := by
  simp only [YProfiles.piece, if_pos rfl] at hp
  have hx : x ∈ (YProfiles.keyBase (YProfiles.origin frame K j)
      (GlueGeom.globalCut frame) g.h g.h_pos
      (YProfiles.left_gap frame g.h g.h_small K j)).solid := by
    apply (solid_iff _ x).mpr
    exact ⟨hy, hp⟩
  exact Ports.host_rear_bound (YProfiles.origin frame K j)
    (GlueGeom.globalCut frame - (YProfiles.origin frame K j) .x)
    g.h g.h_pos (by
      have h := YProfiles.left_gap frame g.h g.h_small K j
      linarith) hx

theorem key_front_X (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (hK : (frame.rectangle K).normal = .x)
    {j : V} (hj : (frame.rectangle j).normal = .x) (hjK : j ≠ K) :
    Disjoint (FrontRegion (Family.plate frame K c g K) .posX)
      (Family.plate frame K c g j).solid := by
  apply BlockTwoNormal.key_front_empty_of_material (by simpa using hK)
  intro x hx
  right
  have hp := (X_solid frame K c g hj hx).2
  simp only [Family.plate_normal, hK, Family.plate_profile_X frame K c g hK]
  intro hk
  exact Set.disjoint_left.mp (Family.xProfiles_disjoint frame K c g hjK.symm) hk hp

theorem key_front_Y (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (hK : (frame.rectangle K).normal = .x)
    {j : V} (hj : (frame.rectangle j).normal = .y) :
    Disjoint (FrontRegion (Family.plate frame K c g K) .posX)
      (Family.plate frame K c g j).solid := by
  apply BlockTwoNormal.key_front_empty_of_material (by simpa using hK)
  intro x hx
  have hY := Y_solid frame K c g hj hx
  rcases Y_material frame K c g hj hx with hrear | ⟨i, _, _, hp, hz⟩
  · left
    change x .x < (frame.rectangle K).support + g.h
    have hb := Coordinates.rear_spine_behind frame g.h_small K
    linarith [g.h_pos]
  · by_cases hi : i = K
    · subst i
      left
      change x .x < (frame.rectangle K).support + g.h
      linarith [key_piece_rear frame K c g j hY.1 hp, g.h_pos]
    · right
      have hq := projection_in_protection frame g i j hY.1 hz
      simp only [Family.plate_normal, hK, Family.plate_profile_X frame K c g hK]
      intro hk
      exact Set.disjoint_left.mp (Family.xProfile_foreign_protection frame K c g
        (fun h => hi h.symm) j)
        hk hq

/-- Whole closed front exclusion for every remaining original part. -/
theorem key_front (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (hK : (frame.rectangle K).normal = .x)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y)
    {j : V} (hjK : j ≠ K) :
    Disjoint (FrontRegion (Family.plate frame K c g K) .posX)
      (Family.plate frame K c g j).solid := by
  rcases hn j with hj | hj
  · exact key_front_X frame K c g hK hj hjK
  · exact key_front_Y frame K c g hK hj

theorem keyFrontClear (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (hK : (frame.rectangle K).normal = .x)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y) :
    KeyFrontClear K (plates frame g.h g.h_pos (Family.profiles frame K c g)) := by
  intro q hq
  cases q with
  | inr w => exact Fin.elim0 w
  | inl j =>
      exact key_front frame K c g hK hn (fun he => hq (congrArg Sum.inl he))

/-- Literal membership of the local base rectangles, including their original
list witnesses; this is stronger than mere closed-union containment. -/
theorem xBase_rectangles_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hj : j ∈ Family.xIncident frame i) :
    Profiles.baseRects (Family.xKind c i j) (frame.rectangle j).support
      (Coordinates.portHeight i j) g.h g.h_pos ⊆
        (Family.xProfile frame K c g i).rectangles := by
  intro r hr
  rw [Family.xProfile, Profiles.xFullProfile_rectangles]
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨Family.xSlot frame K c i j,
    (Family.mem_xSlots frame K c i _).mpr ⟨j, hj, rfl⟩, ?_⟩
  exact Profiles.baseRects_subset_xRects (Family.xKind c i j)
    (frame.rectangle j).support (Coordinates.portHeight i j) g.h g.h_pos hr

theorem xLocal_boxes_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x) (hj : j ∈ Family.xIncident frame i) :
    (Material.xLocalPlate frame K c g i j).boxes ⊆ (Family.plate frame K c g i).boxes := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  have hr' : r ∈ Profiles.baseRects (Family.xKind c i j) (frame.rectangle j).support
      (Coordinates.portHeight i j) g.h g.h_pos := by
    simpa only [Material.xLocalPlate, Profiles.baseProfile_rectangles] using hr
  have hf := xBase_rectangles_subset frame K c g hj hr'
  apply List.mem_map.mpr
  refine ⟨r, ?_, ?_⟩
  · rw [Family.plate_profile_X frame K c g hi]
    exact hf
  · simp only [Material.xLocalPlate, Family.plate_normal, Family.plate_support,
      Family.plate_thickness, hi]

theorem xLocal_solid_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x) (hj : j ∈ Family.xIncident frame i) :
    (Material.xLocalPlate frame K c g i j).solid ⊆ (Family.plate frame K c g i).solid := by
  rintro x ⟨b, hb, hx⟩
  exact ⟨b, xLocal_boxes_subset frame K c g hi hj hb, hx⟩

theorem yLocal_boxes_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x) (hj : (frame.rectangle j).normal = .y)
    (hij : frame.graph.Adj i j) :
    (YProfiles.localPlate frame K c g.h g.h_pos g.h_small i j).boxes ⊆
      (Family.plate frame K c g j).boxes := by
  rw [Family.plate_Y frame K c g hj]
  exact YProfiles.local_boxes_subset frame K c g.h g.h_pos g.h_small
    ((YProfiles.mem_incident frame i j).mpr ⟨hij, hi⟩)

theorem yLocal_solid_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x) (hj : (frame.rectangle j).normal = .y)
    (hij : frame.graph.Adj i j) :
    (YProfiles.localPlate frame K c g.h g.h_pos g.h_small i j).solid ⊆
      (Family.plate frame K c g j).solid := by
  rintro x ⟨b, hb, hx⟩
  exact ⟨b, yLocal_boxes_subset frame K c g hi hj hij hb, hx⟩

/-- A positive-area local patch is preserved in the complete actual family.
Both orientations and all three local kinds use this same literal embedding. -/
theorem local_face_lifts (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x) (hj : (frame.rectangle j).normal = .y)
    (hij : frame.graph.Adj i j)
    (hface : FaceContact (Material.xLocalPlate frame K c g i j)
      (YProfiles.localPlate frame K c g.h g.h_pos g.h_small i j)) :
    FaceContact (Family.plate frame K c g i) (Family.plate frame K c g j) := by
  obtain ⟨a, f, hf⟩ := hface
  refine ⟨a, f, ?_⟩
  intro x hx
  exact ⟨xLocal_solid_subset frame K c g hi
      ((Family.mem_xIncident frame i j).mpr ⟨hij, hj⟩) (hf hx).1,
    yLocal_solid_subset frame K c g hi hj hij (hf hx).2⟩

#print axioms XY_touching_adj
#print axioms XY_not_touching
#print axioms key_front
#print axioms keyFrontClear
#print axioms xLocal_boxes_subset
#print axioms local_face_lifts

end
end Conj1.BlockTwoNormalCycle.Static
