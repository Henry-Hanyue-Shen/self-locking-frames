import Mathlib
import Conj1.Model
import Conj1.Graph
import Conj1.GlueGeomProfiles

/-! The unconditional one-original, zero-key branch of the global theorem. -/

namespace Conj1
namespace GlueGeom

def unitRect : Rect where
  lo := fun _ => 0
  hi := fun _ => 1
  positive := by intro j; norm_num

def singleOriginalPlate {V : Type*} [Fintype V] [DecidableEq V]
    (frame : EndpointFrame V) (v : V) : Plate where
  normal := (frame.rectangle v).normal
  support := (frame.rectangle v).support
  halfThickness := 1
  thickness_pos := by norm_num
  profile := rectangleProfile unitRect

theorem sum_fin_zero_eq {V : Type*} [Subsingleton V] (a b : V ⊕ Fin 0) : a = b := by
  cases a with
  | inr w => exact Fin.elim0 w
  | inl v =>
      cases b with
      | inr w => exact Fin.elim0 w
      | inl z => exact congrArg Sum.inl (Subsingleton.elim v z)

/-- No routing, gadget, order or geometry-existence assumption in this branch. -/
def singletonDesign {V : Type*} [Fintype V] [DecidableEq V]
    [Subsingleton V] [Nonempty V] (frame : EndpointFrame V) : Design frame where
  numAux := 0
  plate := Sum.elim (singleOriginalPlate frame) Fin.elim0
  h := 1
  h_pos := by norm_num
  common_thickness := by
    intro p
    cases p with
    | inl v => rfl
    | inr w => exact Fin.elim0 w
  original_normal := by intro v; rfl
  original_support := by intro v; rfl
  interior_disjoint := by
    intro p q hne
    exact (hne (sum_fin_zero_eq p q)).elim
  contacts := by
    intro u v hne
    exact (hne (Subsingleton.elim u v)).elim
  nonedges_disjoint := by
    intro u v hne
    exact (hne (Subsingleton.elim u v)).elim
  real_joint := by
    intro u v huv
    exact (huv.ne (Subsingleton.elim u v)).elim
  hostLeft := Fin.elim0
  hostRight := Fin.elim0
  host_edge := by intro w; exact Fin.elim0 w
  auxiliary_contact := by intro w; exact Fin.elim0 w
  keys := ∅
  auxiliary_key := by intro w; exact Fin.elim0 w
  unique_free := by simp
  keys_nontouching := by simp
  hand_rule := by simp
  separable := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have he : (Finset.univ : Finset (V ⊕ Fin 0)) = {Sum.inl v} := by
      ext p
      simp [sum_fin_zero_eq p (Sum.inl v)]
    rw [he]
    exact Separable.singleton (Sum.inl v)
  locked := by
    intro S hne hproper
    obtain ⟨p, hp⟩ := hne
    apply False.elim
    apply hproper
    ext q
    simp only [Finset.mem_univ, iff_true]
    rwa [sum_fin_zero_eq q p]

theorem exists_design_singleton {V : Type*} [Fintype V] [DecidableEq V]
    [Subsingleton V] [Nonempty V] (frame : EndpointFrame V) :
    ∃ D : Design frame, D.keyCount = numBlocks frame.graph := by
  refine ⟨singletonDesign frame, ?_⟩
  have hcard : Fintype.card V ≤ 1 := by
    change (Finset.univ : Finset V).card ≤ 1
    exact Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
  rw [numBlocks_eq_zero_of_card_le_one frame.graph hcard]
  rfl

#print axioms exists_design_singleton

end GlueGeom
end Conj1
