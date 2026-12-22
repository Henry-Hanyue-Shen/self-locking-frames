import Conj1.LetterAForestInitial
import Conj1.LetterARectilinearGeneric

/-! A regular closed finite union of possibly degenerate boxes is already
the union of its positive-area boxes. This permits exact clipping even when
several cut coordinates coincide. -/

noncomputable section

namespace Conj1.LetterA.Trace

def closedBoxUnion {A : Type*} (b : A → Detour.ClosedBox) : Set PlanePoint :=
  ⋃ i, (b i).carrier

abbrev PositiveBoxIndex {A : Type*} (b : A → Detour.ClosedBox) :=
  {i : A // ∀ j, (b i).lo j < (b i).hi j}

instance positiveBoxIndexFintype {A : Type*} [Fintype A] (b : A → Detour.ClosedBox) :
    Fintype (PositiveBoxIndex b) := by
  classical
  unfold PositiveBoxIndex
  infer_instance

def positiveBoxRect {A : Type*} (b : A → Detour.ClosedBox) (i : PositiveBoxIndex b) : Rect where
  lo := (b i.val).lo
  hi := (b i.val).hi
  positive := i.property

def positiveBoxUnion {A : Type*} (b : A → Detour.ClosedBox) : Set PlanePoint :=
  ⋃ i : PositiveBoxIndex b, (positiveBoxRect b i).closed

theorem positiveBoxUnion_closed {A : Type*} [Fintype A] (b : A → Detour.ClosedBox) :
    IsClosed (positiveBoxUnion b) :=
  isClosed_iUnion_of_finite (fun i => (Leaf.rect_compact (positiveBoxRect b i)).isClosed)

theorem closedBoxUnion_eq_positive {A : Type*} [Fintype A] (b : A → Detour.ClosedBox)
    (hregular : closure (interior (closedBoxUnion b)) = closedBoxUnion b) :
    closedBoxUnion b = positiveBoxUnion b := by
  classical
  let C : Fin 2 → Finset ℝ := fun j => Finset.univ.image (fun i => (b i).lo j)
  have hinside : interior (closedBoxUnion b) ⊆ positiveBoxUnion b := by
    intro p hp
    by_contra hn
    have hopen : IsOpen (interior (closedBoxUnion b) ∩ (positiveBoxUnion b)ᶜ) :=
      isOpen_interior.inter (positiveBoxUnion_closed b).isOpen_compl
    obtain ⟨y, hy, hgood⟩ := Rectilinear.exists_good_in_open C hopen ⟨p, hp, hn⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (interior_subset hy.1)
    have hpos : ∀ j, (b i).lo j < (b i).hi j := by
      intro j
      apply lt_of_le_of_ne ((b i).ordered j)
      intro heq
      have hj : y j = (b i).lo j :=
        le_antisymm (by rw [heq]; exact (hi j).2) (hi j).1
      apply hgood j
      rw [hj]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact hy.2 (Set.mem_iUnion.mpr ⟨⟨i, hpos⟩, hi⟩)
  apply Set.Subset.antisymm
  · rw [← hregular]
    exact closure_minimal hinside (positiveBoxUnion_closed b)
  · rintro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨i.val, hi⟩

def positiveBoxRectangles {A : Type*} [Fintype A] (b : A → Detour.ClosedBox) : List Rect :=
  Finset.univ.toList.map (positiveBoxRect b)

theorem positiveBoxRectangles_carrier {A : Type*} [Fintype A] (b : A → Detour.ClosedBox) :
    profileSet (positiveBoxRectangles b) = positiveBoxUnion b := by
  classical
  ext p
  constructor
  · rintro ⟨r, hr, hp⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact Set.mem_iUnion.mpr ⟨i, hp⟩
  · intro hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    exact ⟨positiveBoxRect b i, List.mem_map.mpr ⟨i, by simp, rfl⟩, hi⟩

def closedBoxesProfile {A : Type*} [Fintype A] (b : A → Detour.ClosedBox)
    (hc : IsConnected (interior (closedBoxUnion b)))
    (hr : closure (interior (closedBoxUnion b)) = closedBoxUnion b) : Profile where
  rectangles := positiveBoxRectangles b
  connected_interior := by
    rw [positiveBoxRectangles_carrier, ← closedBoxUnion_eq_positive b hr]
    exact hc
  regular := by
    rw [positiveBoxRectangles_carrier, ← closedBoxUnion_eq_positive b hr]
    exact hr

theorem closedBoxesProfile_carrier {A : Type*} [Fintype A] (b : A → Detour.ClosedBox)
    (hc : IsConnected (interior (closedBoxUnion b)))
    (hr : closure (interior (closedBoxUnion b)) = closedBoxUnion b) :
    (closedBoxesProfile b hc hr).carrier = closedBoxUnion b :=
  (positiveBoxRectangles_carrier b).trans (closedBoxUnion_eq_positive b hr).symm

#print axioms closedBoxUnion_eq_positive
#print axioms closedBoxesProfile

end Conj1.LetterA.Trace

end
