import Mathlib
import Conj1.BlockTwoNormalCycleCore
import Conj1.BlockTwoNormalCycleCoordinates

/-!
# Unconditional routed envelopes and one common thickness

The routes are actual finite-list Profiles supplied by the explicit separated
window construction. Protection boxes are added ONLY to the virtual envelopes
used for clearance. They are never inserted into an actual profile.
-/

namespace Conj1.BlockTwoNormalCycle.Geometry

open Set

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem cell_pair_injective {i j k l : V}
    (h : Coordinates.cell (Coordinates.index i) (Coordinates.index j) =
      Coordinates.cell (Coordinates.index k) (Coordinates.index l)) :
    i = k ∧ j = l := by
  have hp : (Coordinates.index j, Coordinates.index i) =
      (Coordinates.index l, Coordinates.index k) := finProdFinEquiv.injective h
  exact ⟨Coordinates.index.injective (congrArg Prod.snd hp),
    Coordinates.index.injective (congrArg Prod.fst hp)⟩

/-- Distinct grid cells have disjoint CLOSED protection boxes. No assumption
on the horizontal support coordinates is used. -/
theorem protection_disjoint (frame : EndpointFrame V) {i j k l : V}
    (hne : (i, j) ≠ (k, l)) :
    Disjoint (Coordinates.protection frame i j).closed
      (Coordinates.protection frame k l).closed := by
  have hcell : Coordinates.cell (Coordinates.index i) (Coordinates.index j) ≠
      Coordinates.cell (Coordinates.index k) (Coordinates.index l) := by
    intro he
    obtain ⟨hi, hj⟩ := cell_pair_injective he
    exact hne (Prod.ext hi hj)
  have hgap : 10 ≤ |Coordinates.portHeight i j - Coordinates.portHeight k l| :=
    Coordinates.height_gap hcell
  rw [Set.disjoint_left]
  intro p hp hq
  have hpz : |p 1 - Coordinates.portHeight i j| ≤ 1 :=
    ((Routing.mem_box _ _ p).mp hp).2
  have hqz : |p 1 - Coordinates.portHeight k l| ≤ 1 :=
    ((Routing.mem_box _ _ p).mp hq).2
  have hh := Routing.common_center_bound hpz hqz
  linarith

theorem protection_disjoint_labels (frame : EndpointFrame V) {i k : V}
    (hik : i ≠ k) (j l : V) :
    Disjoint (Coordinates.protection frame i j).closed
      (Coordinates.protection frame k l).closed :=
  protection_disjoint frame (fun h => hik (congrArg Prod.fst h))

/-- Virtual only: this does not change the actual corridor Profile. -/
def envelope (frame : EndpointFrame V) (C : V → Profile) (i : V) : Set PlanePoint :=
  (C i).carrier ∪ ⋃ j : V, (Coordinates.protection frame i j).closed

def envelopeRectangles (frame : EndpointFrame V) (C : V → Profile) (i : V) : List Rect :=
  (C i).rectangles ++ Finset.univ.toList.map (fun j => Coordinates.protection frame i j)

theorem envelope_eq_profileSet (frame : EndpointFrame V) (C : V → Profile) (i : V) :
    envelope frame C i = profileSet (envelopeRectangles frame C i) := by
  have hboxes : profileSet (Finset.univ.toList.map (fun j => Coordinates.protection frame i j)) =
      ⋃ j : V, (Coordinates.protection frame i j).closed := by
    ext p
    simp only [profileSet, Set.mem_setOf_eq, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and, Set.mem_iUnion]
    constructor
    · rintro ⟨r, ⟨j, rfl⟩, hp⟩
      exact ⟨j, hp⟩
    · rintro ⟨j, hp⟩
      exact ⟨Coordinates.protection frame i j, ⟨j, rfl⟩, hp⟩
  rw [envelopeRectangles, GlueGeom.profileSet_append, hboxes]
  rfl

theorem envelope_isCompact (frame : EndpointFrame V) (C : V → Profile) (i : V) :
    IsCompact (envelope frame C i) := by
  rw [envelope_eq_profileSet]
  exact profileSet_compact _

theorem route_subset_envelope (frame : EndpointFrame V) (C : V → Profile) (i : V) :
    (C i).carrier ⊆ envelope frame C i := Set.subset_union_left

theorem protection_subset_envelope (frame : EndpointFrame V) (C : V → Profile) (i j : V) :
    (Coordinates.protection frame i j).closed ⊆ envelope frame C i := by
  intro p hp
  exact Or.inr (Set.mem_iUnion.mpr ⟨j, hp⟩)

theorem envelopes_disjoint (frame : EndpointFrame V) (C : V → Profile)
    (hC : ∀ i k, i ≠ k → Disjoint (C i).carrier (C k).carrier)
    (hforeign : ∀ k i j, k ≠ i →
      Disjoint (C k).carrier (Coordinates.protection frame i j).closed)
    {i k : V} (hik : i ≠ k) :
    Disjoint (envelope frame C i) (envelope frame C k) := by
  rw [Set.disjoint_left]
  intro p hp hq
  simp only [envelope, Set.mem_union, Set.mem_iUnion] at hp hq
  rcases hp with hp | ⟨j, hp⟩ <;> rcases hq with hq | ⟨l, hq⟩
  · exact Set.disjoint_left.mp (hC i k hik) hp hq
  · exact Set.disjoint_left.mp (hforeign i k l hik) hp hq
  · exact Set.disjoint_left.mp (hforeign k i j hik.symm) hq hp
  · exact Set.disjoint_left.mp (protection_disjoint_labels frame hik j l) hp hq

/-- The exact fixed choice is made AFTER obtaining the uniform envelope gap. -/
def thickness (rho : ℝ) : ℝ := min (1/2000) (rho/100)

theorem thickness_pos {rho : ℝ} (hrho : 0 < rho) : 0 < thickness rho := by
  apply lt_min
  · norm_num
  · exact div_pos hrho (by norm_num)

theorem thickness_small (rho : ℝ) : thickness rho < 1/1000 := by
  have h := min_le_left (1/2000 : ℝ) (rho/100)
  dsimp [thickness]
  linarith

theorem thickness_lift {rho : ℝ} (hrho : 0 < rho) : 12 * thickness rho < rho := by
  have h := min_le_right (1/2000 : ℝ) (rho/100)
  dsimp [thickness]
  linarith

/- -/
structure Data (frame : EndpointFrame V) where
  C : V → Profile
  gate_subset : ∀ i j, (Coordinates.gate frame i j).closed ⊆ (C i).carrier
  route_disjoint : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier
  foreign_protection : ∀ k i j, k ≠ i →
    Disjoint (C k).carrier (Coordinates.protection frame i j).closed
  entry : ∀ k i j p, p ∈ (C k).carrier → p ∈ (Coordinates.protection frame i j).closed →
    k = i ∧ p ∈ (Coordinates.gate frame i j).closed
  envelope_compact : ∀ i, IsCompact (envelope frame C i)
  envelope_disjoint : ∀ i j, i ≠ j → Disjoint (envelope frame C i) (envelope frame C j)
  rho : ℝ
  rho_pos : 0 < rho
  clearance : ∀ i j, i ≠ j → ∀ p ∈ envelope frame C i, ∀ q ∈ envelope frame C j,
    rho ≤ dist p q
  h : ℝ
  h_eq : h = min (1/2000) (rho/100)
  h_pos : 0 < h
  h_small : h < 1/1000
  lift_lt : 12 * h < rho

def Data.D {frame : EndpointFrame V} (g : Data frame) (i : V) : Set PlanePoint :=
  envelope frame g.C i

@[simp] theorem Data.D_eq {frame : EndpointFrame V} (g : Data frame) (i : V) :
    g.D i = (g.C i).carrier ∪ ⋃ j : V, (Coordinates.protection frame i j).closed := rfl

theorem Data.D_compact {frame : EndpointFrame V} (g : Data frame) (i : V) :
    IsCompact (g.D i) := g.envelope_compact i

theorem Data.D_disjoint {frame : EndpointFrame V} (g : Data frame) {i j : V} (hij : i ≠ j) :
    Disjoint (g.D i) (g.D j) := g.envelope_disjoint i j hij

theorem Data.route_subset_D {frame : EndpointFrame V} (g : Data frame) (i : V) :
    (g.C i).carrier ⊆ g.D i := route_subset_envelope frame g.C i

theorem Data.C_subset_D {frame : EndpointFrame V} (g : Data frame) (i : V) :
    (g.C i).carrier ⊆ g.D i := g.route_subset_D i

theorem Data.protection_subset_D {frame : EndpointFrame V} (g : Data frame) (i j : V) :
    (Coordinates.protection frame i j).closed ⊆ g.D i :=
  protection_subset_envelope frame g.C i j

theorem Data.entry_buffer {frame : EndpointFrame V} (g : Data frame) {k i j : V}
    {p : PlanePoint} (hp : p ∈ (g.C k).carrier)
    (hq : p ∈ (Coordinates.protection frame i j).closed) :
    (frame.rectangle j).support + 1/2 ≤ p 0 ∧
      |p 1 - Coordinates.portHeight i j| ≤ 1/10 := by
  have hg := (g.entry k i j p hp hq).2
  obtain ⟨h₁, -, h₃, h₄⟩ := (Routing.mem_gate _ _ p).mp hg
  refine ⟨h₁, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

/-- Unconditional for every nonempty finite frame, including coincident and
arbitrarily close supports. Graph/normal assumptions are unnecessary here. -/
theorem exists_data (frame : EndpointFrame V) : Nonempty (Data frame) := by
  obtain ⟨C, hg, hd, hf, he⟩ := Coordinates.exists_routes frame
  have hcompact := envelope_isCompact frame C
  have hdisjoint : ∀ i j, i ≠ j → Disjoint (envelope frame C i) (envelope frame C j) :=
    fun _ _ hij => envelopes_disjoint frame C hd hf hij
  obtain ⟨rho, hrho, hclear⟩ := finite_envelope_clearance (envelope frame C) hcompact hdisjoint
  exact ⟨{ C := C
           gate_subset := hg
           route_disjoint := hd
           foreign_protection := hf
           entry := he
           envelope_compact := hcompact
           envelope_disjoint := hdisjoint
           rho := rho
           rho_pos := hrho
           clearance := hclear
           h := thickness rho
           h_eq := rfl
           h_pos := thickness_pos hrho
           h_small := thickness_small rho
           lift_lt := thickness_lift hrho }⟩

def data (frame : EndpointFrame V) : Data frame := Classical.choice (exists_data frame)

#print axioms protection_disjoint
#print axioms envelopes_disjoint
#print axioms exists_data

end
end Conj1.BlockTwoNormalCycle.Geometry
