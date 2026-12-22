import Mathlib
import Conj1.Model
import Conj1.BlockGeomCaps

/-!
# Actual graph-indexed cap profiles

The finite input determines all supports, extrema, private rows and columns,
and the exact real-edge port list. No port existence, profile connectedness,
or material containment is supplied as a hypothesis. Rank is combinatorial
data; its st-numbering properties are separate later obligations.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Data chosen before geometry. The root normal has already been renamed z.
The indexing is independent of the deletion rank and may put the root last. -/
structure Setup (frame : EndpointFrame V) where
  allNormals : ∀ a : Axis, ∃ v, (frame.rectangle v).normal = a
  index : V ≃ Fin (Fintype.card V)
  rank : V → ℕ
  key : V
  key_normal : (frame.rectangle key).normal = .z
  h : ℝ
  hpos : 0 < h
  hsmall : h < 1/1000

variable {frame : EndpointFrame V} (s : Setup frame)

def Setup.axisSupports (s : Setup frame) (a : Axis) : Finset ℝ := by
  classical
  exact (Finset.univ.filter fun v => (frame.rectangle v).normal = a).image
    (fun v => (frame.rectangle v).support)

theorem Setup.support_mem (a : Axis) (v : V)
    (hv : (frame.rectangle v).normal = a) :
    (frame.rectangle v).support ∈ s.axisSupports a := by
  classical
  exact Finset.mem_image.mpr ⟨v, by simp [hv], rfl⟩

theorem Setup.supports_nonempty (a : Axis) : (s.axisSupports a).Nonempty := by
  obtain ⟨v, hv⟩ := s.allNormals a
  exact ⟨_, s.support_mem a v hv⟩

def Setup.axisMin (a : Axis) : ℝ := (s.axisSupports a).min' (s.supports_nonempty a)
def Setup.axisMax (a : Axis) : ℝ := (s.axisSupports a).max' (s.supports_nonempty a)

theorem Setup.min_le_support (a : Axis) (v : V)
    (hv : (frame.rectangle v).normal = a) :
    s.axisMin a ≤ (frame.rectangle v).support :=
  Finset.min'_le _ _ (s.support_mem a v hv)

theorem Setup.support_le_max (a : Axis) (v : V)
    (hv : (frame.rectangle v).normal = a) :
    (frame.rectangle v).support ≤ s.axisMax a :=
  Finset.le_max' _ _ (s.support_mem a v hv)

theorem Setup.min_le_max (a : Axis) : s.axisMin a ≤ s.axisMax a := by
  obtain ⟨v, hv⟩ := s.allNormals a
  exact (s.min_le_support a v hv).trans (s.support_le_max a v hv)

def Setup.data (z : V) : Caps.Data :=
  Caps.macroData (Fintype.card V) (s.index z).val
    (s.axisMin .x) (s.axisMax .x) (s.axisMin .y) (s.axisMax .y) s.h
    (s.min_le_max .x) (s.min_le_max .y) s.hpos s.hsmall

def Setup.xPort (z v : V) (hv : (frame.rectangle v).normal = .x) :
    Caps.XPort (s.data z) :=
  Caps.macroXPort (Fintype.card V) (s.index z).val (s.index v).val
    (s.axisMin .x) (s.axisMax .x) (s.axisMin .y) (s.axisMax .y) s.h
    (frame.rectangle v).support (s.min_le_max .x) (s.min_le_max .y)
    s.hpos s.hsmall (s.index v).isLt
    (s.min_le_support .x v hv) (s.support_le_max .x v hv)

def Setup.yPort (z v : V) (hv : (frame.rectangle v).normal = .y) :
    Caps.YPort (s.data z) :=
  Caps.macroYPort (Fintype.card V) (s.index z).val (s.index v).val
    (s.axisMin .x) (s.axisMax .x) (s.axisMin .y) (s.axisMax .y) s.h
    (frame.rectangle v).support (s.min_le_max .x) (s.min_le_max .y)
    s.hpos s.hsmall (s.index v).isLt
    (s.min_le_support .y v hv) (s.support_le_max .y v hv)

@[simp] theorem Setup.xPort_support (z v : V) (hv : (frame.rectangle v).normal = .x) :
    (s.xPort z v hv).a = (frame.rectangle v).support := rfl
@[simp] theorem Setup.yPort_support (z v : V) (hv : (frame.rectangle v).normal = .y) :
    (s.yPort z v hv).b = (frame.rectangle v).support := rfl

theorem Setup.xPort_row (z v : V) (hv : (frame.rectangle v).normal = .x) :
    (s.xPort z v hv).eta =
      capOrigin (s.axisMin .y) (macroWidth (Fintype.card V)) (s.index z).val +
        10*((s.index v).val+1 : ℝ) := by
  simp [Setup.xPort, Caps.macroXPort]

theorem Setup.yPort_column (z v : V) (hv : (frame.rectangle v).normal = .y) :
    (s.yPort z v hv).xi =
      capOrigin (s.axisMin .x) (macroWidth (Fintype.card V)) (s.index z).val +
        10*((s.index v).val+1 : ℝ) := by
  simp [Setup.yPort, Caps.macroYPort]

theorem Setup.depth_injective : Function.Injective (fun v => (s.index v).val) := by
  intro u v h
  exact s.index.injective (Fin.ext h)

/-- Every input label appears once, in the chosen finite index order. -/
def Setup.labels : List V := List.ofFn s.index.symm

theorem Setup.mem_labels (v : V) : v ∈ s.labels :=
  List.mem_ofFn.mpr ⟨s.index v, s.index.symm_apply_apply v⟩

def Setup.ordinaryChoice (z v : V) : Option (Caps.OrdinaryPort (s.data z)) := by
  classical
  exact if frame.graph.Adj z v then
    if hx : (frame.rectangle v).normal = .x then
      if s.rank v < s.rank z then some (.xEarlier (s.xPort z v hx))
      else some (.zEarlierX (s.xPort z v hx))
    else if hy : (frame.rectangle v).normal = .y then
      if s.rank v < s.rank z then some (.yEarlier (s.yPort z v hy))
      else some (.zEarlierY (s.yPort z v hy))
    else none
  else none

def Setup.keyChoice (z v : V) : Option (Caps.KeyPort (s.data z)) := by
  classical
  exact if frame.graph.Adj z v then
    if hx : (frame.rectangle v).normal = .x then some (.xHost (s.xPort z v hx))
    else if hy : (frame.rectangle v).normal = .y then some (.yHost (s.yPort z v hy))
    else none
  else none

theorem Setup.neighbor_normal_ne_z (s : Setup frame) (z v : V)
    (hz : (frame.rectangle z).normal = .z) (ha : frame.graph.Adj z v) :
    (frame.rectangle v).normal ≠ .z := by
  intro hv
  exact ((frame.adjacency z v).mp ha).1 (hz.trans hv.symm)

theorem Setup.ordinaryChoice_present (z v : V)
    (hz : (frame.rectangle z).normal = .z) :
    (s.ordinaryChoice z v).isSome = true ↔ frame.graph.Adj z v := by
  classical
  by_cases ha : frame.graph.Adj z v
  · have hn := s.neighbor_normal_ne_z z v hz ha
    cases hv : (frame.rectangle v).normal with
    | x => by_cases hr : s.rank v < s.rank z <;> simp [Setup.ordinaryChoice, ha, hv, hr]
    | y => by_cases hr : s.rank v < s.rank z <;> simp [Setup.ordinaryChoice, ha, hv, hr]
    | z => exact (hn hv).elim
  · simp [Setup.ordinaryChoice, ha]

theorem Setup.keyChoice_present (z v : V)
    (hz : (frame.rectangle z).normal = .z) :
    (s.keyChoice z v).isSome = true ↔ frame.graph.Adj z v := by
  classical
  by_cases ha : frame.graph.Adj z v
  · have hn := s.neighbor_normal_ne_z z v hz ha
    cases hv : (frame.rectangle v).normal with
    | x => simp [Setup.keyChoice, ha, hv]
    | y => simp [Setup.keyChoice, ha, hv]
    | z => exact (hn hv).elim
  · simp [Setup.keyChoice, ha]

def Setup.ordinaryPorts (z : V) : List (Caps.OrdinaryPort (s.data z)) :=
  s.labels.filterMap (s.ordinaryChoice z)
def Setup.keyPorts (z : V) : List (Caps.KeyPort (s.data z)) :=
  s.labels.filterMap (s.keyChoice z)

/-- No fictitious port: every stored port comes from a real input neighbor. -/
theorem Setup.mem_ordinaryPorts (z : V) (hz : (frame.rectangle z).normal = .z)
    (p : Caps.OrdinaryPort (s.data z)) :
    p ∈ s.ordinaryPorts z ↔ ∃ v, frame.graph.Adj z v ∧ s.ordinaryChoice z v = some p := by
  constructor
  · intro hp
    obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hp
    refine ⟨v, (s.ordinaryChoice_present z v hz).mp ?_, hv⟩
    simp [hv]
  · rintro ⟨v, _, hv⟩
    exact List.mem_filterMap.mpr ⟨v, s.mem_labels v, hv⟩

theorem Setup.mem_keyPorts (z : V) (hz : (frame.rectangle z).normal = .z)
    (p : Caps.KeyPort (s.data z)) :
    p ∈ s.keyPorts z ↔ ∃ v, frame.graph.Adj z v ∧ s.keyChoice z v = some p := by
  constructor
  · intro hp
    obtain ⟨v, _, hv⟩ := List.mem_filterMap.mp hp
    refine ⟨v, (s.keyChoice_present z v hz).mp ?_, hv⟩
    simp [hv]
  · rintro ⟨v, _, hv⟩
    exact List.mem_filterMap.mpr ⟨v, s.mem_labels v, hv⟩

/-- Every real neighbor contributes its actual ordinary port. -/
theorem Setup.ordinary_neighbor_chosen (z v : V)
    (hz : (frame.rectangle z).normal = .z) (ha : frame.graph.Adj z v) :
    ∃ p ∈ s.ordinaryPorts z, s.ordinaryChoice z v = some p := by
  have ht := (s.ordinaryChoice_present z v hz).mpr ha
  cases hp : s.ordinaryChoice z v with
  | none => simp [hp] at ht
  | some p => exact ⟨p, (s.mem_ordinaryPorts z hz p).mpr ⟨v, ha, hp⟩, rfl⟩

theorem Setup.key_neighbor_chosen (z v : V)
    (hz : (frame.rectangle z).normal = .z) (ha : frame.graph.Adj z v) :
    ∃ p ∈ s.keyPorts z, s.keyChoice z v = some p := by
  have ht := (s.keyChoice_present z v hz).mpr ha
  cases hp : s.keyChoice z v with
  | none => simp [hp] at ht
  | some p => exact ⟨p, (s.mem_keyPorts z hz p).mpr ⟨v, ha, hp⟩, rfl⟩

def Setup.profile (z : V) : Profile :=
  if z = s.key then Caps.keyProfile (s.data z) (s.keyPorts z)
  else Caps.ordinaryProfile (s.data z) (s.ordinaryPorts z)

def Setup.plate (z : V) : Plate where
  normal := .z
  support := (frame.rectangle z).support
  halfThickness := s.h
  thickness_pos := s.hpos
  profile := s.profile z

@[simp] theorem Setup.plate_normal (z : V) (hz : (frame.rectangle z).normal = .z) :
    (s.plate z).normal = (frame.rectangle z).normal := hz.symm
@[simp] theorem Setup.plate_support (z : V) :
    (s.plate z).support = (frame.rectangle z).support := rfl
@[simp] theorem Setup.plate_thickness (z : V) : (s.plate z).halfThickness = s.h := rfl

/-- Literal material: one actual core and only the selected real-edge lists. -/
theorem Setup.profile_rectangles (z : V) :
    (s.profile z).rectangles = if z = s.key then
      Caps.core (s.data z) :: (s.keyPorts z).flatMap Caps.KeyPort.rectangles
    else Caps.core (s.data z) :: (s.ordinaryPorts z).flatMap Caps.OrdinaryPort.rectangles := by
  by_cases hz : z = s.key <;>
    simp [Setup.profile, hz, Caps.keyRectangles, Caps.ordinaryRectangles]

theorem Setup.ordinary_upper_bounds (z : V) (hz : z ≠ s.key) :
    UpperBound (s.plate z) .x (s.axisMax .x + 3*s.h) ∧
    UpperBound (s.plate z) .y (s.axisMax .y + 3*s.h) := by
  simpa [Setup.plate, Setup.profile, hz, Setup.data, Caps.macroData,
    Caps.ordinaryPlate] using
    Caps.ordinaryPlate_upper_bounds (s.data z) (s.ordinaryPorts z) (frame.rectangle z).support

theorem Setup.key_upper_bounds :
    UpperBound (s.plate s.key) .x (s.axisMax .x + 6*s.h) ∧
    UpperBound (s.plate s.key) .y (s.axisMax .y + 6*s.h) := by
  simpa [Setup.plate, Setup.profile, Setup.data, Caps.macroData, Caps.keyPlate] using
    Caps.keyPlate_upper_bounds (s.data s.key) (s.keyPorts s.key) (frame.rectangle s.key).support

theorem Setup.profile_in_macroEnvelope (z : V) :
    (s.profile z).carrier ⊆
      (macroCapEnvelope (Fintype.card V) (s.index z).val
        (s.axisMin .x) (s.axisMax .x) (s.axisMin .y) (s.axisMax .y)
        (s.min_le_max .x) (s.min_le_max .y)).carrier := by
  unfold Setup.profile
  split
  · exact Caps.keyProfile_in_macroEnvelope (Fintype.card V) (s.index z).val
      (s.axisMin .x) (s.axisMax .x) (s.axisMin .y) (s.axisMax .y) s.h
      (s.min_le_max .x) (s.min_le_max .y) s.hpos s.hsmall (s.keyPorts z)
  · exact Caps.ordinaryProfile_in_macroEnvelope (Fintype.card V) (s.index z).val
      (s.axisMin .x) (s.axisMax .x) (s.axisMin .y) (s.axisMax .y) s.h
      (s.min_le_max .x) (s.min_le_max .y) s.hpos s.hsmall (s.ordinaryPorts z)

/-- Closed actual cap projections are disjoint even at repeated supports. -/
theorem Setup.profile_disjoint {z w : V} (hzw : z ≠ w) :
    Disjoint (s.profile z).carrier (s.profile w).carrier := by
  have hi : (s.index z).val ≠ (s.index w).val := by
    intro h
    exact hzw (s.depth_injective h)
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact (macroCapEnvelope_disjoint (N := Fintype.card V)
      (aMin := s.axisMin .x) (aMax := s.axisMax .x)
      (bMin := s.axisMin .y) (bMax := s.axisMax .y)
      (ha := s.min_le_max .x) (hb := s.min_le_max .y) hlt).mono
        (s.profile_in_macroEnvelope z) (s.profile_in_macroEnvelope w)
  · exact (macroCapEnvelope_disjoint (N := Fintype.card V)
      (aMin := s.axisMin .x) (aMax := s.axisMax .x)
      (bMin := s.axisMin .y) (bMax := s.axisMax .y)
      (ha := s.min_le_max .x) (hb := s.min_le_max .y) hgt).symm.mono
        (s.profile_in_macroEnvelope z) (s.profile_in_macroEnvelope w)

theorem Setup.ordinary_port_rect_mem (z : V) (hz : z ≠ s.key)
    (p : Caps.OrdinaryPort (s.data z)) (hp : p ∈ s.ordinaryPorts z)
    {r : Rect} (hr : r ∈ p.rectangles) : r ∈ (s.profile z).rectangles := by
  rw [s.profile_rectangles, if_neg hz]
  exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hr⟩))

theorem Setup.key_port_rect_mem (p : Caps.KeyPort (s.data s.key))
    (hp : p ∈ s.keyPorts s.key) {r : Rect} (hr : r ∈ p.rectangles) :
    r ∈ (s.profile s.key).rectangles := by
  rw [s.profile_rectangles, if_pos rfl]
  exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hr⟩))

theorem Setup.ordinary_choice_rect_mem (z v : V) (hz : z ≠ s.key)
    {p : Caps.OrdinaryPort (s.data z)} (hp : s.ordinaryChoice z v = some p)
    {r : Rect} (hr : r ∈ p.rectangles) : r ∈ (s.profile z).rectangles := by
  apply s.ordinary_port_rect_mem z hz p _ hr
  exact List.mem_filterMap.mpr ⟨v, s.mem_labels v, hp⟩

theorem Setup.key_choice_rect_mem (v : V) {p : Caps.KeyPort (s.data s.key)}
    (hp : s.keyChoice s.key v = some p) {r : Rect} (hr : r ∈ p.rectangles) :
    r ∈ (s.profile s.key).rectangles := by
  apply s.key_port_rect_mem p _ hr
  exact List.mem_filterMap.mpr ⟨v, s.mem_labels v, hp⟩

/-- Exact extrusion inclusion, usable for actual face-contact witnesses. -/
theorem Setup.extrude_mem_boxes (z : V) {r : Rect}
    (hr : r ∈ (s.profile z).rectangles) :
    r.extrude .z (frame.rectangle z).support s.h s.hpos.le ∈ (s.plate z).boxes :=
  List.mem_map.mpr ⟨r, hr, rfl⟩

theorem Setup.keyPort_source (p : Caps.KeyPort (s.data s.key))
    (hp : p ∈ s.keyPorts s.key) :
    (∃ v, ∃ hv : (frame.rectangle v).normal = .x,
      frame.graph.Adj s.key v ∧ p = .xHost (s.xPort s.key v hv)) ∨
    (∃ v, ∃ hv : (frame.rectangle v).normal = .y,
      frame.graph.Adj s.key v ∧ p = .yHost (s.yPort s.key v hv)) := by
  classical
  obtain ⟨v, ha, hc⟩ := (s.mem_keyPorts s.key s.key_normal p).mp hp
  by_cases hx : (frame.rectangle v).normal = .x
  · left
    refine ⟨v, hx, ha, ?_⟩
    have he : some (Caps.KeyPort.xHost (s.xPort s.key v hx)) = some p := by
      simpa [Setup.keyChoice, ha, hx] using hc
    exact (Option.some.inj he).symm
  · by_cases hy : (frame.rectangle v).normal = .y
    · right
      refine ⟨v, hy, ha, ?_⟩
      have he : some (Caps.KeyPort.yHost (s.yPort s.key v hy)) = some p := by
        simpa [Setup.keyChoice, ha, hx, hy] using hc
      exact (Option.some.inj he).symm
    · simp [Setup.keyChoice, ha, hx, hy] at hc

theorem Setup.core_before_x (z : V) : (s.data z).rx < s.axisMin .x-s.h := by
  have hf := capOrigin_far_left (base := s.axisMin .x)
    (macroWidth_pos (Fintype.card V))
    (show (0 : ℝ) ≤ ((s.index z).val : ℝ) by positivity)
  change capOrigin (s.axisMin .x) (macroWidth (Fintype.card V)) (s.index z).val +
    macroWidth (Fintype.card V) < s.axisMin .x-s.h
  linarith [s.hsmall]

theorem Setup.core_before_y (z : V) : (s.data z).ry < s.axisMin .y-s.h := by
  have hf := capOrigin_far_left (base := s.axisMin .y)
    (macroWidth_pos (Fintype.card V))
    (show (0 : ℝ) ≤ ((s.index z).val : ℝ) by positivity)
  change capOrigin (s.axisMin .y) (macroWidth (Fintype.card V)) (s.index z).val +
    macroWidth (Fintype.card V) < s.axisMin .y-s.h
  linarith [s.hsmall]

/-- Any key footprint point reaching any X slab belongs to a real key-X
row. Core and every entire key-Y column are strictly behind all X slabs. -/
theorem Setup.key_x_slab_rows {u : PlanePoint} (hu : u ∈ (s.profile s.key).carrier)
    (hx : s.axisMin .x-s.h ≤ u 0) :
    ∃ v, ∃ hv : (frame.rectangle v).normal = .x, frame.graph.Adj s.key v ∧
      (s.xPort s.key v hv).eta-1 ≤ u 1 ∧ u 1 ≤ (s.xPort s.key v hv).eta+1 := by
  obtain ⟨r, hr, hur⟩ := hu
  rw [s.profile_rectangles, if_pos rfl] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have hb : u 0 ≤ (s.data s.key).rx := (hur 0).2
    linarith [s.core_before_x s.key]
  · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
    rcases s.keyPort_source p hp with ⟨v, hv, ha, rfl⟩ | ⟨v, hv, _, rfl⟩
    · have hb := Caps.keyX_row_window (s.data s.key) (s.xPort s.key v hv) hr
      exact ⟨v, hv, ha, hb.1.trans (hur 1).1, (hur 1).2.trans hb.2⟩
    · have hb := Caps.keyY_column_window (s.data s.key) (s.yPort s.key v hv) hr
      have hu0 := (hur 0).2.trans hb.2
      have hcol := (s.yPort s.key v hv).column_high
      linarith [s.core_before_x s.key]

theorem Setup.key_y_slab_columns {u : PlanePoint} (hu : u ∈ (s.profile s.key).carrier)
    (hy : s.axisMin .y-s.h ≤ u 1) :
    ∃ v, ∃ hv : (frame.rectangle v).normal = .y, frame.graph.Adj s.key v ∧
      (s.yPort s.key v hv).xi-1 ≤ u 0 ∧ u 0 ≤ (s.yPort s.key v hv).xi+1 := by
  obtain ⟨r, hr, hur⟩ := hu
  rw [s.profile_rectangles, if_pos rfl] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have hb : u 1 ≤ (s.data s.key).ry := (hur 1).2
    linarith [s.core_before_y s.key]
  · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
    rcases s.keyPort_source p hp with ⟨v, hv, _, rfl⟩ | ⟨v, hv, ha, rfl⟩
    · have hb := Caps.keyX_row_window (s.data s.key) (s.xPort s.key v hv) hr
      have hu1 := (hur 1).2.trans hb.2
      have hrow := (s.xPort s.key v hv).row_high
      linarith [s.core_before_y s.key]
    · have hb := Caps.keyY_column_window (s.data s.key) (s.yPort s.key v hv) hr
      exact ⟨v, hv, ha, hb.1.trans (hur 0).1, (hur 0).2.trans hb.2⟩

#print axioms Setup.profile
#print axioms Setup.mem_ordinaryPorts
#print axioms Setup.ordinary_neighbor_chosen
#print axioms Setup.profile_rectangles
#print axioms Setup.profile_in_macroEnvelope
#print axioms Setup.profile_disjoint
#print axioms Setup.key_x_slab_rows
#print axioms Setup.key_y_slab_columns
#print axioms Setup.extrude_mem_boxes

end
end CapAssembly
end BlockGeom
end Conj1
