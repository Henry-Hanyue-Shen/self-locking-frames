import Mathlib
import Conj1.BlockTwoNormalCycleGeometry
import Conj1.BlockTwoNormalCycleAssembly
import Conj1.BlockTwoNormalCycleProfiles
import Conj1.BlockTwoNormalCycleYProfiles

/-!
# One actual family of profiles for a two-normal block

Every choice uses the same st numbering and the same routed grid and thickness.
The lists contain exactly the selected true-edge local modules, their literal
connecting bars, and the actual routed core or rear spine. Unused grid cells
contain no port. Closed and constituent-open material checks remain separate.
-/

namespace Conj1.BlockTwoNormalCycle.Family

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem gate_closed_eq (b Z : ℝ) :
    (Profiles.xGate b Z).closed = (Routing.gate b Z).closed := by
  ext p
  rw [Profiles.rect_closed_iff, Routing.mem_gate]
  rfl

theorem window_closed_eq (b Z : ℝ) :
    (Profiles.xWindow b Z).closed = (Routing.box b Z).closed := by
  ext p
  rw [Profiles.rect_closed_iff]
  change (_ ∧ _ ∧ _ ∧ _) ↔ p ∈ (Routing.rectangle _ _ _ _ _ _).closed
  rw [Routing.mem_rectangle]
  rfl

def xIncident (frame : EndpointFrame V) (i : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun j => frame.graph.Adj i j ∧ (frame.rectangle j).normal = .y)

@[simp] theorem mem_xIncident (frame : EndpointFrame V) (i j : V) :
    j ∈ xIncident frame i ↔ frame.graph.Adj i j ∧ (frame.rectangle j).normal = .y := by
  classical
  simp [xIncident]

def xKind {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) (i j : V) : Profiles.PortKind :=
  if i = K then .key else if c.order.rank i < c.order.rank j then .t else .u

def xSlot (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (i j : V) : Profiles.XSlot :=
  ⟨xKind c i j, (frame.rectangle j).support, Coordinates.portHeight i j⟩

def xSlots (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (i : V) : List Profiles.XSlot :=
  (xIncident frame i).toList.map (xSlot frame K c i)

theorem mem_xSlots (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (i : V) (s : Profiles.XSlot) :
    s ∈ xSlots frame K c i ↔ ∃ j ∈ xIncident frame i, xSlot frame K c i j = s := by
  simp [xSlots]

theorem x_gates (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (i : V) :
    ∀ s ∈ xSlots frame K c i, (Profiles.xGate s.b s.Z).closed ⊆ (g.C i).carrier := by
  intro s hs
  obtain ⟨j, _, rfl⟩ := (mem_xSlots frame K c i s).mp hs
  change (Profiles.xGate (frame.rectangle j).support (Coordinates.portHeight i j)).closed ⊆ _
  rw [gate_closed_eq]
  exact g.gate_subset i j

def xProfile (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (i : V) : Profile :=
  Profiles.xFullProfile (g.C i) (xSlots frame K c i) g.h g.h_pos g.h_small
    (x_gates frame K c g i)

@[simp] theorem xProfile_carrier (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (i : V) :
    (xProfile frame K c g i).carrier = (g.C i).carrier ∪
      {p | ∃ j ∈ xIncident frame i,
        p ∈ ((xSlot frame K c i j).piece g.h g.h_pos g.h_small).carrier} := by
  rw [xProfile, Profiles.xFullProfile_carrier]
  ext p
  simp only [Set.mem_union, Set.mem_setOf_eq, mem_xSlots]
  constructor
  · rintro (hp | ⟨s, ⟨j, hj, rfl⟩, hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨j, hj, hp⟩
  · rintro (hp | ⟨j, hj, hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨xSlot frame K c i j, ⟨j, hj, rfl⟩, hp⟩

theorem xPiece_subset_protection (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (i j : V) :
    ((xSlot frame K c i j).piece g.h g.h_pos g.h_small).carrier ⊆
      (Coordinates.protection frame i j).closed := by
  have hp := Profiles.xProfile_subset_window (xKind c i j)
    (frame.rectangle j).support (Coordinates.portHeight i j) g.h g.h_pos g.h_small
  rw [window_closed_eq] at hp
  exact hp

theorem xProfile_subset_D (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (i : V) :
    (xProfile frame K c g i).carrier ⊆ g.D i := by
  intro p hp
  rw [xProfile_carrier] at hp
  rcases hp with hp | ⟨j, _, hp⟩
  · exact g.C_subset_D i hp
  · exact g.protection_subset_D i j (xPiece_subset_protection frame K c g i j hp)

theorem xProfiles_disjoint (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V} (hij : i ≠ j) :
    Disjoint (xProfile frame K c g i).carrier (xProfile frame K c g j).carrier :=
  (g.D_disjoint hij).mono (xProfile_subset_D frame K c g i)
    (xProfile_subset_D frame K c g j)

/-- Route material never enters any central Y thickness band inside a
protection box. This includes the actual gates at unused nonedge cells. -/
theorem route_not_in_slab (frame : EndpointFrame V) (g : Geometry.Data frame)
    {i j k : V} {p : PlanePoint} (hp : p ∈ (g.C k).carrier)
    (hq : p ∈ (Coordinates.protection frame i j).closed)
    (hslab : |p 0 - (frame.rectangle j).support| ≤ g.h) : False := by
  obtain ⟨_, hg⟩ := g.entry k i j p hp hq
  have hgate := (Routing.mem_gate _ _ p).mp hg
  have hband := (abs_le.mp hslab).2
  linarith [g.h_small, hgate.1]

/-- Within an actual Y slab and protected cell, the whole X profile reduces
to the true edge's actual base module. The edge is derived, not assumed. -/
theorem xProfile_closed_reduces (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V} {p : PlanePoint}
    (hp : p ∈ (xProfile frame K c g i).carrier)
    (hq : p ∈ (Coordinates.protection frame i j).closed)
    (hslab : |p 0 - (frame.rectangle j).support| ≤ g.h) :
    j ∈ xIncident frame i ∧
      p ∈ profileSet (Profiles.baseRects (xKind c i j)
        (frame.rectangle j).support (Coordinates.portHeight i j) g.h g.h_pos) := by
  rw [xProfile_carrier] at hp
  rcases hp with hp | ⟨k, hk, hp⟩
  · exact (route_not_in_slab frame g hp hq hslab).elim
  · have hpk := xPiece_subset_protection frame K c g i k hp
    have hkj : k = j := by
      by_contra hne
      have hpairs : (i,k) ≠ (i,j) := fun h => hne (congrArg Prod.snd h)
      exact Set.disjoint_left.mp (Geometry.protection_disjoint frame hpairs) hpk hq
    subst k
    refine ⟨hk, ?_⟩
    exact (Profiles.xProfile_mem_slab_iff (xKind c i j)
      (frame.rectangle j).support (Coordinates.portHeight i j)
      g.h g.h_pos g.h_small hslab).mp hp

/-- Full foreign-cell exclusion follows from whole compact-envelope
separation, before inspecting any particular port or motion. -/
theorem xProfile_foreign_protection (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i k : V} (hik : i ≠ k)
    (j : V) :
    Disjoint (xProfile frame K c g i).carrier (Coordinates.protection frame k j).closed :=
  (g.D_disjoint hik).mono (xProfile_subset_D frame K c g i) (g.protection_subset_D k j)

def profiles (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (v : V) : Profile :=
  if (frame.rectangle v).normal = .x then xProfile frame K c g v
  else YProfiles.profile frame K c g.h g.h_pos g.h_small v

def plate (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (g : Geometry.Data frame) (v : V) : Plate :=
  originalPlate frame g.h g.h_pos (profiles frame K c g) v

@[simp] theorem plate_normal (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (v : V) :
    (plate frame K c g v).normal = (frame.rectangle v).normal := rfl

@[simp] theorem plate_support (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (v : V) :
    (plate frame K c g v).support = (frame.rectangle v).support := rfl

@[simp] theorem plate_thickness (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) (v : V) :
    (plate frame K c g v).halfThickness = g.h := rfl

theorem plate_profile_X (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {v : V}
    (hv : (frame.rectangle v).normal = .x) :
    (plate frame K c g v).profile = xProfile frame K c g v := by
  simp only [plate, originalPlate, profiles, if_pos hv]

theorem plate_Y (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {v : V}
    (hv : (frame.rectangle v).normal = .y) :
    plate frame K c g v = YProfiles.plate frame K c g.h g.h_pos g.h_small v := by
  have hn : (frame.rectangle v).normal ≠ .x := by simp [hv]
  simp [plate, originalPlate, profiles, hn, YProfiles.plate, hv]

theorem XX_not_touching (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x) (hj : (frame.rectangle j).normal = .x)
    (hij : i ≠ j) : ¬ Touching (plate frame K c g i) (plate frame K c g j) := by
  apply same_normal_not_touching (by simp [hi, hj])
  rw [plate_profile_X frame K c g hi, plate_profile_X frame K c g hj]
  exact xProfiles_disjoint frame K c g hij

#print axioms xProfile
#print axioms xProfile_subset_D
#print axioms xProfile_closed_reduces
#print axioms XX_not_touching

end
end Conj1.BlockTwoNormalCycle.Family
