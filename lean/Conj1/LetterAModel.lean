import Conj1.Model
import Conj1.GadgetsTypes
import Conj1.BlockTwoNormalCycleCore

/-!
# Exact static model for Letter A

The disk condition is explicit: connected interior alone does not exclude holes.
The target propositions below have no endpoint-frame, graph-connectivity, routing,
or mechanical-lock premise. In particular they include empty vertex types and
repeated supports. This file defines the targets; it does not prove existence.
-/

namespace Conj1.LetterA

def colourIndex : Axis → ℕ
  | .x => 0
  | .y => 1
  | .z => 2

def ProperColouring {V : Type*} (G : SimpleGraph V) (χ : V → Axis) : Prop :=
  ∀ u v, G.Adj u v → χ u ≠ χ v

def DistinctSupports {V : Type*} (χ : V → Axis) (s : V → ℝ) : Prop :=
  ∀ u v, χ u = χ v → s u = s v → u = v

/-- A compact planar square, used only as the topological disk model. -/
def unitSquare : Set PlanePoint := {p | ∀ j, 0 ≤ p j ∧ p j ≤ 1}

/-- The finite rectangle representation is inherited from `Profile`.
The homeomorphism is an additional, essential simplicity requirement. -/
def IsSimpleProfile (q : Profile) : Prop :=
  Nonempty (q.carrier ≃ₜ unitSquare)

/-- Lift a planar set into the exact prescribed supporting plane. -/
def inPlane (a : Axis) (s : ℝ) (Q : Set PlanePoint) : Set Point :=
  {p | p a = s ∧ a.project p ∈ Q}

def polygonSet (a : Axis) (s : ℝ) (q : Profile) : Set Point :=
  inPlane a s q.carrier

def polygonRelInterior (a : Axis) (s : ℝ) (q : Profile) : Set Point :=
  inPlane a s (interior q.carrier)

def polygonBoundary (a : Axis) (s : ℝ) (q : Profile) : Set Point :=
  inPlane a s (frontier q.carrier)

/-- A nondegenerate segment parallel to the remaining coordinate axis. -/
structure ContactSegment (a b : Axis) where
  box : Box
  transverse : a ≠ b
  flat_first : box.lo a = box.hi a
  flat_second : box.lo b = box.hi b
  positive : ∀ c, c ≠ a → c ≠ b → box.lo c < box.hi c

/-- The entire intersection is one straight segment, interior to the earlier
polygon and on the straight boundary of the later polygon. -/
def OrientedSegmentContact (a b : Axis) (s t : ℝ) (p q : Profile) : Prop :=
  ∃ e : ContactSegment a b,
    polygonSet a s p ∩ polygonSet b t q = e.box.closed ∧
    e.box.closed ⊆ polygonRelInterior a s p ∧
    e.box.closed ⊆ polygonBoundary b t q

/-- Quantitative separation of CLOSED sets; in particular it forbids point
and edge touching. The margin is allowed to depend on the pair. -/
def StrictlySeparated (S T : Set Point) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ S, ∀ q ∈ T, ε ≤ dist p q

theorem StrictlySeparated.disjoint {S T : Set Point}
    (h : StrictlySeparated S T) : Disjoint S T := by
  obtain ⟨ε, hε, hg⟩ := h
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hz := hg p hp p hq
  rw [dist_self] at hz
  exact (not_le_of_gt hε) hz

theorem StrictlySeparated.symm {S T : Set Point}
    (h : StrictlySeparated S T) : StrictlySeparated T S := by
  obtain ⟨ε, hε, hg⟩ := h
  refine ⟨ε, hε, ?_⟩
  intro p hp q hq
  simpa only [dist_comm] using hg q hq p hp

structure ZeroRepresentation {V : Type*} (G : SimpleGraph V)
    (χ : V → Axis) (s : V → ℝ) where
  profile : V → Profile
  simple : ∀ v, IsSimpleProfile (profile v)
  edge : ∀ u v, G.Adj u v → colourIndex (χ u) < colourIndex (χ v) →
    OrientedSegmentContact (χ u) (χ v) (s u) (s v) (profile u) (profile v)
  nonedge : ∀ u v, u ≠ v → ¬ G.Adj u v →
    Disjoint (polygonSet (χ u) (s u) (profile u))
      (polygonSet (χ v) (s v) (profile v))
  no_triple : ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
    polygonSet (χ u) (s u) (profile u) ∩
      polygonSet (χ v) (s v) (profile v) ∩
        polygonSet (χ w) (s w) (profile w) = ∅

structure ThickRepresentation {V : Type*} (G : SimpleGraph V)
    (χ : V → Axis) (s : V → ℝ) where
  plate : V → Plate
  h : ℝ
  positive : 0 < h
  normal : ∀ v, (plate v).normal = χ v
  support : ∀ v, (plate v).support = s v
  common_thickness : ∀ v, (plate v).halfThickness = h
  simple : ∀ v, IsSimpleProfile (plate v).profile
  interiors_disjoint : ∀ u v, u ≠ v →
    Disjoint (interior (plate u).solid) (interior (plate v).solid)
  contact_graph : ∀ u v, u ≠ v →
    (G.Adj u v ↔ FaceContact (plate u) (plate v))
  nonedge : ∀ u v, u ≠ v → ¬ G.Adj u v →
    StrictlySeparated (plate u).solid (plate v).solid

/-- The common-thickness solids really are the normal extrusions of the
profiles in the prescribed midplanes, including all boundaries. -/
theorem ThickRepresentation.solid_iff {V : Type*} {G : SimpleGraph V}
    {χ : V → Axis} {s : V → ℝ} (r : ThickRepresentation G χ s)
    (v : V) (p : Point) :
    p ∈ (r.plate v).solid ↔
      (s v - r.h ≤ p (χ v) ∧ p (χ v) ≤ s v + r.h) ∧
        (χ v).project p ∈ (r.plate v).profile.carrier := by
  rw [BlockTwoNormalCycle.solid_iff, r.normal, r.support, r.common_thickness]

/-- Reuse the existing proved bridge from constituent-box collision to
actual topological interior overlap, rather than identifying them by fiat. -/
theorem interiors_disjoint_of_no_collision {p q : Plate}
    (h : ¬ Collision p q 0) : Disjoint (interior p.solid) (interior q.solid) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact h ((Gadgets.collision_zero_iff_interiors_overlap p q).mpr ⟨x, hx, hy⟩)

/- -/
def ZeroThicknessStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    (χ : V → Axis) (s : V → ℝ), ProperColouring G χ →
      Nonempty (ZeroRepresentation G χ s)

/-- Exact target proposition for positive thickness, including repeated supports. -/
def ThickStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V)
    (χ : V → Axis) (s : V → ℝ), ProperColouring G χ →
      Nonempty (ThickRepresentation G χ s)

#print axioms StrictlySeparated.disjoint
#print axioms ThickRepresentation.solid_iff
#print axioms interiors_disjoint_of_no_collision

end Conj1.LetterA
