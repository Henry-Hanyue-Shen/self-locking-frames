import Mathlib
import Conj1.Model

/-!
# Positive-width profile attachment

Routed corridors and local ports must overlap in planar INTERIOR. Closed
connectedness or a point contact is not sufficient. These lemmas build the
actual Model.Profile after such overlaps are established. The star version
formalizes attaching any finite collection of connected pieces to ONE core;
it does not assert that the globally prescribed ports can be routed to it.

Mathlib API checked against v4.30.0, Topology/Connected/Basic.lean:
IsConnected.union and IsConnected.subset_closure.
-/

namespace Conj1
namespace GlueGeom

theorem rect_closed_eq_pi (r : Rect) :
    r.closed = Set.pi Set.univ (fun j => Set.Icc (r.lo j) (r.hi j)) := by
  ext x
  change (∀ j, r.lo j ≤ x j ∧ x j ≤ r.hi j) ↔
    (∀ j ∈ (Set.univ : Set (Fin 2)), r.lo j ≤ x j ∧ x j ≤ r.hi j)
  constructor
  · intro h j _
    exact h j
  · intro h j
    exact h j (Set.mem_univ j)

theorem rect_interior_eq_pi (r : Rect) :
    interior r.closed = Set.pi Set.univ (fun j => Set.Ioo (r.lo j) (r.hi j)) := by
  rw [rect_closed_eq_pi, interior_pi_set Set.finite_univ]
  simp only [interior_Icc]

/- -/
def rectangleProfile (r : Rect) : Profile where
  rectangles := [r]
  connected_interior := by
    have he : profileSet [r] = r.closed := by ext x; simp [profileSet]
    rw [he, rect_interior_eq_pi]
    exact isConnected_univ_pi.mpr (fun j => isConnected_Ioo (r.positive j))
  regular := by
    have he : profileSet [r] = r.closed := by ext x; simp [profileSet]
    rw [he, rect_interior_eq_pi, closure_pi_set, rect_closed_eq_pi]
    congr 1
    funext j
    exact closure_Ioo (r.positive j).ne

@[simp] theorem rectangleProfile_carrier (r : Rect) :
    (rectangleProfile r).carrier = r.closed := by
  ext x
  simp [Profile.carrier, rectangleProfile, profileSet]

theorem profileSet_append (rs ss : List Rect) :
    profileSet (rs ++ ss) = profileSet rs ∪ profileSet ss := by
  ext x
  simp [profileSet, or_and_right, exists_or]

/-- A union of regular closed sets is regular closed. -/
theorem regular_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : closure (interior s) = s) (ht : closure (interior t) = t) :
    closure (interior (s ∪ t)) = s ∪ t := by
  have hclosedS : IsClosed s := by rw [← hs]; exact isClosed_closure
  have hclosedT : IsClosed t := by rw [← ht]; exact isClosed_closure
  have hsub : interior s ∪ interior t ⊆ interior (s ∪ t) :=
    Set.union_subset (interior_mono Set.subset_union_left)
      (interior_mono Set.subset_union_right)
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (hclosedS.union hclosedT)
  · have hc : closure (interior s ∪ interior t) = s ∪ t := by
      rw [closure_union, hs, ht]
    calc
      s ∪ t = closure (interior s ∪ interior t) := hc.symm
      _ ⊆ closure (interior (s ∪ t)) := closure_mono hsub

/-- The interior of the union can contain additional seam points. They lie
in the closure of the connected union of the two original interiors. -/
theorem connected_interior_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : closure (interior s) = s) (ht : closure (interior t) = t)
    (hcs : IsConnected (interior s)) (hct : IsConnected (interior t))
    (hoverlap : (interior s ∩ interior t).Nonempty) :
    IsConnected (interior (s ∪ t)) := by
  have hsub : interior s ∪ interior t ⊆ interior (s ∪ t) :=
    Set.union_subset (interior_mono Set.subset_union_left)
      (interior_mono Set.subset_union_right)
  apply (IsConnected.union hoverlap hcs hct).subset_closure hsub
  rw [closure_union, hs, ht]
  exact interior_subset

/-- Merge overlapping actual profiles without filling any protection envelope. -/
def mergeProfiles (p q : Profile)
    (hoverlap : (interior p.carrier ∩ interior q.carrier).Nonempty) : Profile where
  rectangles := p.rectangles ++ q.rectangles
  connected_interior := by
    rw [profileSet_append]
    exact connected_interior_union p.regular q.regular
      p.connected_interior q.connected_interior hoverlap
  regular := by
    rw [profileSet_append]
    exact regular_union p.regular q.regular

@[simp] theorem mergeProfiles_carrier (p q : Profile)
    (hoverlap : (interior p.carrier ∩ interior q.carrier).Nonempty) :
    (mergeProfiles p q hoverlap).carrier = p.carrier ∪ q.carrier :=
  profileSet_append p.rectangles q.rectangles

/-- All finite branches attach to the same core. Every output is a single
finite rectangle list with connected interior, not a collection of block copies. -/
theorem exists_profile_attached_to_core (core : Profile) (pieces : List Profile)
    (hattach : ∀ p ∈ pieces, (interior core.carrier ∩ interior p.carrier).Nonempty) :
    ∃ q : Profile, q.carrier = core.carrier ∪
      {x | ∃ p ∈ pieces, x ∈ p.carrier} := by
  induction pieces with
  | nil =>
      refine ⟨core, ?_⟩
      ext x
      simp
  | cons p rest ih =>
      obtain ⟨q, hq⟩ := ih (fun r hr => hattach r (List.mem_cons_of_mem p hr))
      have hcore : core.carrier ⊆ q.carrier := by
        rw [hq]
        exact Set.subset_union_left
      have hov : (interior q.carrier ∩ interior p.carrier).Nonempty := by
        obtain ⟨x, hx, hy⟩ := hattach p (List.mem_cons_self)
        exact ⟨x, interior_mono hcore hx, hy⟩
      refine ⟨mergeProfiles q p hov, ?_⟩
      rw [mergeProfiles_carrier, hq]
      ext x
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
      aesop

#print axioms mergeProfiles
#print axioms exists_profile_attached_to_core

end GlueGeom
end Conj1
