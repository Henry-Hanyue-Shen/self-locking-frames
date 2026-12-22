import Conj1.LetterATopology
import Conj1.LetterAParameters
import Conj1.LetterASeparation

/-!
# Letter A: the full edgeless case

One square per vertex, placed in private tangent-coordinate slots beyond all
prescribed supports, handles repeated planes and the empty vertex type. Both
outputs satisfy the full representation structures, including the disk
condition. These theorems do not assert the existence result for graphs with
edges.
-/

noncomputable section

namespace Conj1.LetterA
namespace Edgeless

variable {V : Type*} [Fintype V]

def index (v : V) : ℕ := (Fintype.equivFin V v).val

theorem index_injective : Function.Injective (index (V := V)) := by
  intro u v h
  apply (Fintype.equivFin V).injective
  exact Fin.ext h

def slot (R : ℝ) (v : V) : ℝ := R + 3 + 3 * (index v : ℝ)

theorem slot_lower (R : ℝ) (v : V) : R + 2 < slot R v := by
  have hn : (0 : ℝ) ≤ index v := Nat.cast_nonneg _
  dsimp [slot]
  linarith

theorem slots_separated (R : ℝ) (u v : V) (hne : u ≠ v) :
    slot R u + 1 < slot R v ∨ slot R v + 1 < slot R u := by
  have hi : index u ≠ index v := fun h => hne (index_injective h)
  rcases lt_or_gt_of_ne hi with huv | hvu
  · have hcast : (index u : ℝ) + 1 ≤ (index v : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt huv)
    left
    dsimp [slot]
    linarith
  · have hcast : (index v : ℝ) + 1 ≤ (index u : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hvu)
    right
    dsimp [slot]
    linarith

def square (R : ℝ) (v : V) : Rect where
  lo := fun _ => slot R v
  hi := fun _ => slot R v + 1
  positive _ := by linarith

def profile (R : ℝ) (v : V) : Profile :=
  GlueGeom.rectangleProfile (square R v)

theorem profile_simple (R : ℝ) (v : V) : IsSimpleProfile (profile R v) :=
  rectangleProfile_simple (square R v)

def plate (χ : V → Axis) (s : V → ℝ) (R : ℝ) (v : V) : Plate where
  normal := χ v
  support := s v
  halfThickness := 1 / 10
  thickness_pos := by norm_num
  profile := profile R v

theorem mem_plate (χ : V → Axis) (s : V → ℝ) (R : ℝ) (v : V) (p : Point) :
    p ∈ (plate χ s R v).solid ↔
      (s v - 1 / 10 ≤ p (χ v) ∧ p (χ v) ≤ s v + 1 / 10) ∧
      ∀ j, slot R v ≤ p ((χ v).tangent j) ∧
        p ((χ v).tangent j) ≤ slot R v + 1 := by
  rw [BlockTwoNormalCycle.solid_iff]
  change ((s v - 1 / 10 ≤ p (χ v) ∧ p (χ v) ≤ s v + 1 / 10) ∧
    (χ v).project p ∈ (GlueGeom.rectangleProfile (square R v)).carrier) ↔ _
  rw [GlueGeom.rectangleProfile_carrier]
  rfl

theorem plates_not_touching (χ : V → Axis) (s : V → ℝ) (R : ℝ)
    (hs : ∀ v, |s v| < R) (u v : V) (hne : u ≠ v) :
    ¬ Touching (plate χ s R u) (plate χ s R v) := by
  rintro ⟨p, hp, hq⟩
  obtain ⟨hpn, hpt⟩ := (mem_plate χ s R u p).mp hp
  obtain ⟨hqn, hqt⟩ := (mem_plate χ s R v p).mp hq
  by_cases hn : χ u = χ v
  · have hu := hpt 0
    have hv := hqt 0
    rw [← hn] at hv
    rcases slots_separated R u v hne with huv | hvu
    · linarith [hu.2, hv.1]
    · linarith [hv.2, hu.1]
  · obtain ⟨j, hj⟩ := BlockTwoNormalCycle.tangent_cover (χ v) (χ u) hn
    have hv := hqt j
    rw [hj] at hv
    have hsu : s u < R := (le_abs_self (s u)).trans_lt (hs u)
    have hslot := slot_lower R v
    linarith [hpn.2, hv.1]

theorem polygon_subset_solid (χ : V → Axis) (s : V → ℝ) (R : ℝ) (v : V) :
    polygonSet (χ v) (s v) (profile R v) ⊆ (plate χ s R v).solid := by
  intro p hp
  obtain ⟨hn, ht⟩ := hp
  rw [BlockTwoNormalCycle.solid_iff]
  change (s v - 1 / 10 ≤ p (χ v) ∧ p (χ v) ≤ s v + 1 / 10) ∧
    (χ v).project p ∈ (profile R v).carrier
  refine ⟨?_, ht⟩
  rw [hn]
  constructor <;> linarith

theorem polygons_disjoint (χ : V → Axis) (s : V → ℝ) (R : ℝ)
    (hs : ∀ v, |s v| < R) (u v : V) (hne : u ≠ v) :
    Disjoint (polygonSet (χ u) (s u) (profile R u))
      (polygonSet (χ v) (s v) (profile R v)) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact plates_not_touching χ s R hs u v hne
    ⟨p, polygon_subset_solid χ s R u hp, polygon_subset_solid χ s R v hq⟩

theorem rectangle_count (R : ℝ) (v : V) : (profile R v).rectangles.length = 1 := rfl

end Edgeless

/-- Full zero-thickness representation of every finite edgeless graph with
arbitrary prescribed normal directions and supports, including repetitions. -/
theorem edgeless_zero {V : Type*} [Fintype V] (χ : V → Axis) (s : V → ℝ) :
    Nonempty (ZeroRepresentation (⊥ : SimpleGraph V) χ s) := by
  obtain ⟨R, _, hs⟩ := exists_support_radius s
  refine ⟨{
    profile := Edgeless.profile R
    simple := Edgeless.profile_simple R
    edge := ?_
    nonedge := ?_
    no_triple := ?_ }⟩
  · intro u v he
    cases he
  · intro u v huv _
    exact Edgeless.polygons_disjoint χ s R hs u v huv
  · intro u v w huv _ _
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro p ⟨⟨hp, hq⟩, _⟩
    exact Set.disjoint_left.mp (Edgeless.polygons_disjoint χ s R hs u v huv) hp hq

/-- Full positive-thickness representation of every finite edgeless graph.
The common half-thickness is exactly `1/10`, independent of repeated supports. -/
theorem edgeless_thick {V : Type*} [Fintype V] (χ : V → Axis) (s : V → ℝ) :
    Nonempty (ThickRepresentation (⊥ : SimpleGraph V) χ s) := by
  obtain ⟨R, _, hs⟩ := exists_support_radius s
  refine ⟨{
    plate := Edgeless.plate χ s R
    h := 1 / 10
    positive := by norm_num
    normal := fun _ => rfl
    support := fun _ => rfl
    common_thickness := fun _ => rfl
    simple := Edgeless.profile_simple R
    interiors_disjoint := ?_
    contact_graph := ?_
    nonedge := ?_ }⟩
  · intro u v huv
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Edgeless.plates_not_touching χ s R hs u v huv
      ⟨p, interior_subset hp, interior_subset hq⟩
  · intro u v huv
    constructor
    · intro he
      cases he
    · intro hf
      exact (Edgeless.plates_not_touching χ s R hs u v huv
        (Gadgets.faceContact_touching hf)).elim
  · intro u v huv _
    exact strictlySeparated_plates_of_not_touching _ _
      (Edgeless.plates_not_touching χ s R hs u v huv)

#print axioms edgeless_zero
#print axioms edgeless_thick
#print axioms Edgeless.rectangle_count

end Conj1.LetterA

end
