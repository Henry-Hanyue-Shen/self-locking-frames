import Mathlib
import Conj1.Model
import Conj1.LockComb
import Conj1.Graph
import Conj1.GlueGeom

/-!
# Conditional assembly into the binding Design type

This is a verified-geometry CONSUMER, not the upper-bound existence theorem.
`StaticGeometry` must be constructed from routing and actual gadgets; its
existence is not asserted. All final masks, contact patches, foreign-material
exclusions and whole-front checks remain explicit inputs. The nontrivial
consequences here are the Model lock (via LockComb), two-handed recursive
separation (via the complete schedule), and exactly one key per auxiliary.
-/

namespace Conj1
namespace GlueGeom

section AuxiliaryKeys

variable (V : Type*) [DecidableEq V] (n : ℕ)

/-- The construction chooses exactly the auxiliary labels as keys. -/
def auxiliaryKeys : Finset (V ⊕ Fin n) :=
  (Finset.univ : Finset (Fin n)).map
    ⟨Sum.inr, by intro a b h; cases h; rfl⟩

@[simp] theorem inr_mem_auxiliaryKeys (w : Fin n) :
    Sum.inr w ∈ auxiliaryKeys V n := by
  simp [auxiliaryKeys]

@[simp] theorem inl_not_mem_auxiliaryKeys (v : V) :
    Sum.inl v ∉ auxiliaryKeys V n := by
  simp [auxiliaryKeys]

theorem mem_auxiliaryKeys (p : V ⊕ Fin n) :
    p ∈ auxiliaryKeys V n ↔ ∃ w : Fin n, p = Sum.inr w := by
  cases p <;> simp [auxiliaryKeys]

@[simp] theorem card_auxiliaryKeys : (auxiliaryKeys V n).card = n := by
  simp [auxiliaryKeys]

theorem auxiliaryKeys_compl :
    (auxiliaryKeys V n : Set (V ⊕ Fin n))ᶜ = Set.range Sum.inl := by
  ext p
  cases p <;> simp [auxiliaryKeys]

end AuxiliaryKeys

section GlobalLock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge coverage is supplied by Graph; all lock arguments are from LockComb.
The local strong connectivity hypothesis concerns the FINAL actual masks. -/
theorem global_lock_of_block_strong (G : SimpleGraph V) (hG : G.Connected)
    (n : ℕ) (plate : V ⊕ Fin n → Plate)
    (hblock : ∀ B : {s : Finset V // s ∈ blocks G}, ∀ d : LockComb.Ray,
      LockComb.TerminalStrong (LockComb.Blocks (actualMasks plate) d)
        ((Sum.inl : V → V ⊕ Fin n) '' (B.val : Set V))) :
    Conj1.LocalLock plate (auxiliaryKeys V n) := by
  apply localLock_of_lockComb
  apply LockComb.global_localLock G hG (Sum.inl : V → V ⊕ Fin n)
    (actualMasks plate) (auxiliaryKeys V n : Set (V ⊕ Fin n))
    (fun B : {s : Finset V // s ∈ blocks G} => (B.val : Set V))
  · exact auxiliaryKeys_compl V n
  · intro a b hab
    obtain ⟨B, ⟨hB, ha, hb⟩, _⟩ := existsUnique_mem_blocks_of_adj G hab
    exact ⟨⟨B, hB⟩, ha, hb⟩
  · exact hblock

end GlobalLock

section Assembly

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The genuinely geometric obligations, before lock/schedule composition.
This structure is NOT an existence assumption on arbitrary endpoint frames.
Profiles are the Model profiles, hence connected interiors and regularity are
part of the supplied geometric data, not consequences of this packaging. -/
structure StaticGeometry (frame : EndpointFrame V) (n : ℕ) where
  plate : V ⊕ Fin n → Plate
  h : ℝ
  h_pos : 0 < h
  common_thickness : ∀ p, (plate p).halfThickness = h
  original_normal : ∀ v, (plate (.inl v)).normal = (frame.rectangle v).normal
  original_support : ∀ v, (plate (.inl v)).support = (frame.rectangle v).support
  initial_clear : ∀ p q, p ≠ q → PlateClear (plate p) (plate q) 0
  edge_face : ∀ u v, frame.graph.Adj u v →
    FaceContact (plate (.inl u)) (plate (.inl v))
  nonedge_clear : ∀ u v, u ≠ v → ¬ frame.graph.Adj u v →
    ∀ a ∈ (plate (.inl u)).boxes, ∀ b ∈ (plate (.inl v)).boxes, ClosedBoxClear a b
  edge_mask : ∀ u v, frame.graph.Adj u v →
    ∃ d : Dir, F (plate (.inl u)) (plate (.inl v)) = {d}
  hostLeft : Fin n → V
  hostRight : Fin n → V
  host_edge : ∀ w, frame.graph.Adj (hostLeft w) (hostRight w)
  auxiliary_contact : ∀ w p, p ≠ Sum.inr w → Touching (plate (.inr w)) (plate p) →
    p = Sum.inl (hostLeft w) ∨ p = Sum.inl (hostRight w)
  unique_free : ∀ w, (FreeRays plate (.inr w)).card = 1
  frontDirection : Fin n → Dir
  front_empty : ∀ w p, p ≠ Sum.inr w →
    Disjoint (FrontRegion (plate (.inr w)) (frontDirection w)) (plate p).solid

/-- Auxiliary locality already forbids touching between distinct wedges. -/
theorem StaticGeometry.auxiliaries_nontouching {frame : EndpointFrame V} {n : ℕ}
    (g : StaticGeometry frame n) (w z : Fin n) (hne : w ≠ z) :
    ¬ Touching (g.plate (.inr w)) (g.plate (.inr z)) := by
  intro ht
  have hzw : (Sum.inr z : V ⊕ Fin n) ≠ Sum.inr w := by
    intro he
    exact hne (Sum.inr.inj he).symm
  rcases g.auxiliary_contact w (.inr z) hzw ht with h | h <;> cases h

/- -/
noncomputable def design_of_verified_geometry {frame : EndpointFrame V} {n : ℕ}
    (g : StaticGeometry frame n) (hconn : frame.graph.Connected)
    (path : V ⊕ Fin n → AxisPath) (order : List (V ⊕ Fin n))
    (hnodup : order.Nodup) (hne : order ≠ [])
    (hcomplete : ∀ p, p ∈ order)
    (hsafe : SafeSchedule g.plate path order)
    (hblock : ∀ B : {s : Finset V // s ∈ blocks frame.graph}, ∀ d : LockComb.Ray,
      LockComb.TerminalStrong (LockComb.Blocks (actualMasks g.plate) d)
        ((Sum.inl : V → V ⊕ Fin n) '' (B.val : Set V))) : Design frame where
  numAux := n
  plate := g.plate
  h := g.h
  h_pos := g.h_pos
  common_thickness := g.common_thickness
  original_normal := g.original_normal
  original_support := g.original_support
  interior_disjoint := fun p q hne => not_collision_of_clear (g.initial_clear p q hne)
  contacts := contacts_exact frame.graph (fun v => g.plate (.inl v))
    g.edge_face g.nonedge_clear
  nonedges_disjoint := fun u v hne hn =>
    not_touching_of_closed_clear (g.nonedge_clear u v hne hn)
  real_joint := by
    intro u v huv
    obtain ⟨d, hd⟩ := g.edge_mask u v huv
    exact realJoint_of_singleton hd
  hostLeft := g.hostLeft
  hostRight := g.hostRight
  host_edge := g.host_edge
  auxiliary_contact := g.auxiliary_contact
  keys := auxiliaryKeys V n
  auxiliary_key := inr_mem_auxiliaryKeys V n
  unique_free := by
    intro p hp
    obtain ⟨w, rfl⟩ := (mem_auxiliaryKeys V n p).mp hp
    exact g.unique_free w
  keys_nontouching := by
    intro p hp q hq hne
    obtain ⟨w, rfl⟩ := (mem_auxiliaryKeys V n p).mp hp
    obtain ⟨z, rfl⟩ := (mem_auxiliaryKeys V n q).mp hq
    apply g.auxiliaries_nontouching w z
    intro hwz
    apply hne
    rw [hwz]
  hand_rule := by
    intro p hp
    obtain ⟨w, rfl⟩ := (mem_auxiliaryKeys V n p).mp hp
    exact ⟨g.frontDirection w, g.front_empty w⟩
  separable := separable_univ_of_schedule g.plate path order hnodup hne hcomplete hsafe
  locked := global_lock_of_block_strong frame.graph hconn n g.plate hblock

theorem design_of_verified_geometry_keyCount {frame : EndpointFrame V} {n : ℕ}
    (g : StaticGeometry frame n) (hconn : frame.graph.Connected)
    (path : V ⊕ Fin n → AxisPath) (order : List (V ⊕ Fin n))
    (hnodup : order.Nodup) (hne : order ≠ [])
    (hcomplete : ∀ p, p ∈ order) (hsafe : SafeSchedule g.plate path order)
    (hblock : ∀ B : {s : Finset V // s ∈ blocks frame.graph}, ∀ d : LockComb.Ray,
      LockComb.TerminalStrong (LockComb.Blocks (actualMasks g.plate) d)
        ((Sum.inl : V → V ⊕ Fin n) '' (B.val : Set V))) :
    (design_of_verified_geometry g hconn path order hnodup hne hcomplete hsafe hblock).keyCount
      = n := by
  change (auxiliaryKeys V n).card = n
  exact card_auxiliaryKeys V n

end Assembly

#print axioms global_lock_of_block_strong
#print axioms design_of_verified_geometry

end GlueGeom
end Conj1
