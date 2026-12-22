import Mathlib
import Conj1.Model
import Conj1.GlueGeom
import Conj1.GlueGeomRouting
import Conj1.GlueGeomMaterial

/-!
# Assemble every global label once and prove full-profile noncontact

`labelProfile` appends all actual port profiles of one panel to its one routed
profile. The route is concrete output of `routingProfile`; this constructor
does not take final connectedness or final noncontact as assumptions.

The disjointness proof classifies actual material into route or local port
envelope. Collar material outside a protection box is allowed ONLY when it
belongs to that label's actual routed carrier. Thus the expanded bottom collar
of an R--X bridge is not lost when passing from the local port to the panel.
-/

namespace Conj1
namespace GlueGeom

section LabelProfiles

variable {A E : Type*} [DecidableEq A] [Fintype E] [DecidableEq E]

noncomputable def labelPieces (lab : E → A) (port : E → Profile) (a : A) : List Profile :=
  ((Finset.univ.filter fun e => lab e = a).toList).map port

theorem mem_labelPieces (lab : E → A) (port : E → Profile) (a : A) (p : Profile) :
    p ∈ labelPieces lab port a ↔ ∃ e, lab e = a ∧ port e = p := by
  simp [labelPieces]

noncomputable def labelProfile (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (a : A) : Profile :=
  attachProfiles (route a) (labelPieces lab port a) (by
    intro p hp
    obtain ⟨e, he, rfl⟩ := (mem_labelPieces lab port a p).mp hp
    simpa only [he] using hjoin e)

theorem labelProfile_carrier (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (a : A) :
    (labelProfile route lab port hjoin a).carrier =
      (route a).carrier ∪ {x | ∃ e, lab e = a ∧ x ∈ (port e).carrier} := by
  rw [labelProfile, attachProfiles_carrier]
  ext x
  simp only [Set.mem_union, Set.mem_setOf_eq, mem_labelPieces]
  aesop

theorem labelProfile_mem_rectangles (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (a : A) (r : Rect) :
    r ∈ (labelProfile route lab port hjoin a).rectangles ↔
      r ∈ (route a).rectangles ∨ ∃ e, lab e = a ∧ r ∈ (port e).rectangles := by
  rw [labelProfile, attachProfiles_mem_rectangles]
  simp only [mem_labelPieces]
  aesop

/-- Every collar outside its local envelope must be actual routed material. -/
theorem labelProfile_material (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (envelope : E → Set PlanePoint)
    (hport : ∀ e, (port e).carrier ⊆ envelope e ∪ (route (lab e)).carrier)
    (a : A) {x : PlanePoint} (hx : x ∈ (labelProfile route lab port hjoin a).carrier) :
    x ∈ (route a).carrier ∨ ∃ e, lab e = a ∧ x ∈ envelope e := by
  rw [labelProfile_carrier] at hx
  rcases hx with hx | ⟨e, he, hx⟩
  · exact Or.inl hx
  · rcases hport e hx with hx | hx
    · exact Or.inr ⟨e, he, hx⟩
    · left; simpa only [he] using hx

/-- Full permanent profiles of different labels are disjoint, derived from
route exclusion and local containment, rather than postulated as output. -/
theorem labelProfile_disjoint (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (envelope : E → Set PlanePoint)
    (hport : ∀ e, (port e).carrier ⊆ envelope e ∪ (route (lab e)).carrier)
    (hroutes : ∀ a b, a ≠ b → Disjoint (route a).carrier (route b).carrier)
    (hforeign : ∀ a e, a ≠ lab e → Disjoint (route a).carrier (envelope e))
    (henv : ∀ e f, lab e ≠ lab f → Disjoint (envelope e) (envelope f))
    (a b : A) (hab : a ≠ b) :
    Disjoint (labelProfile route lab port hjoin a).carrier
      (labelProfile route lab port hjoin b).carrier := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases labelProfile_material route lab port hjoin envelope hport a hx with hx | ⟨e, he, hx⟩
  · rcases labelProfile_material route lab port hjoin envelope hport b hy with hy | ⟨f, hf, hy⟩
    · exact Set.disjoint_left.mp (hroutes a b hab) hx hy
    · exact Set.disjoint_left.mp (hforeign a f (by simpa only [hf] using hab)) hx hy
  · rcases labelProfile_material route lab port hjoin envelope hport b hy with hy | ⟨f, hf, hy⟩
    · exact Set.disjoint_left.mp (hforeign b e (by simpa only [he] using hab.symm)) hy hx
    · exact Set.disjoint_left.mp (henv e f (by simpa only [he, hf] using hab)) hx hy

end LabelProfiles

/-- Disjoint closed coordinate boxes have a strict gap in some coordinate.
The witness point in the contrapositive is the coordinatewise maximum of lows. -/
theorem closed_clear_of_disjoint {a b : Box} (hdisj : Disjoint a.closed b.closed) :
    ClosedBoxClear a b := by
  classical
  by_contra hn
  simp only [ClosedBoxClear, not_exists, not_or, not_lt] at hn
  let x : Point := fun i => max (a.lo i) (b.lo i)
  have ha : x ∈ a.closed := by
    intro i
    exact ⟨le_max_left _ _, max_le (a.ordered i) (hn i).1⟩
  have hb : x ∈ b.closed := by
    intro i
    exact ⟨le_max_right _ _, max_le (hn i).2 (b.ordered i)⟩
  exact Set.disjoint_left.mp hdisj ha hb

theorem closed_clear_of_not_touching {p q : Plate} (hnot : ¬ Touching p q) :
    ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, ClosedBoxClear a b := by
  intro a ha b hb
  apply closed_clear_of_disjoint
  rw [Set.disjoint_left]
  intro x hx hy
  exact hnot ⟨x, ⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩

/-- Parallel support values need not be distinct. Planar noncontact excludes
all three-dimensional closed contacts, hence also point and edge contacts. -/
theorem parallel_not_touching {p q : Plate} (hnormal : p.normal = q.normal)
    (hdisj : Disjoint p.profile.carrier q.profile.carrier) : ¬ Touching p q := by
  rintro ⟨x, hx, hy⟩
  have hpx := ((mem_solid_iff p x).mp hx).2.2
  have hqx := ((mem_solid_iff q x).mp hy).2.2
  rw [hnormal] at hpx
  exact Set.disjoint_left.mp hdisj hpx hqx

theorem parallel_closed_clear {p q : Plate} (hnormal : p.normal = q.normal)
    (hdisj : Disjoint p.profile.carrier q.profile.carrier) :
    ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, ClosedBoxClear a b :=
  closed_clear_of_not_touching (parallel_not_touching hnormal hdisj)

#print axioms labelProfile
#print axioms labelProfile_disjoint
#print axioms parallel_closed_clear

end GlueGeom
end Conj1
