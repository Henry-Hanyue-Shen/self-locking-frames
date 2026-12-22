import Conj1.LetterAContactGuards
import Conj1.LetterAAttachmentGeometry
import Conj1.LetterATraceContacts
import Conj1.LetterATraceTrimFinite

/-! Literal positive-side contact tongues attached to an actual zero
representation. This is the local geometry produced by the forest stages,
not a replacement for an existence theorem. -/
noncomputable section
namespace Conj1.LetterA

theorem orderedEdge_transverse {V : Type*} {G : SimpleGraph V} {χ : V → Axis}
    (e : OrderedEdge G χ) : χ e.val.1 ≠ χ e.val.2 := by
  intro he
  have hh := e.property.2
  rw [he] at hh
  exact (lt_irrefl _) hh

structure ContactLeaf {V : Type*} {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (r : ZeroRepresentation G χ s) (e : OrderedEdge G χ) where
  interval : Forest.ObstacleInterval
  contact : Forest.ContactInterval interval
  zone : Forest.LeafTipZone (r.profile e.val.2) interval contact
  axis : interval.axis = Trace.traceIndex (χ e.val.2) (χ e.val.1)
  level : interval.level = s e.val.1
  exact_contact : r.edgeContact e =
    (Trace.sectionSegment (orderedEdge_transverse e) (s e.val.1) (s e.val.2)
      contact.lo contact.hi contact.positive).box.closed

abbrev LeafSystem {V : Type*} {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (r : ZeroRepresentation G χ s) := ∀ e : OrderedEdge G χ, ContactLeaf r e

namespace ContactLeaf
variable {V : Type*} {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {r : ZeroRepresentation G χ s} {e : OrderedEdge G χ} (L : ContactLeaf r e)

def segment : ContactSegment (χ e.val.1) (χ e.val.2) :=
  Trace.sectionSegment (orderedEdge_transverse e) (s e.val.1) (s e.val.2)
    L.contact.lo L.contact.hi L.contact.positive

theorem projected_contact : (χ e.val.2).project '' r.edgeContact e = L.contact.carrier := by
  rw [L.exact_contact, Trace.sectionSegment_projected, Forest.ContactInterval.carrier_eq_image,
    L.axis, L.level]

theorem lifted_contact : planeLift (χ e.val.2) (s e.val.2) '' L.contact.carrier = r.edgeContact e := by
  rw [← L.projected_contact, Set.image_image]
  apply Set.Subset.antisymm
  · rintro p ⟨x, hx, rfl⟩
    dsimp only
    rw [planeLift_project_eq _ _ x hx.2.1]
    exact hx
  · intro p hp
    exact ⟨p, hp, planeLift_project_eq _ _ p hp.2.1⟩

include L in
theorem contact_receiver : r.edgeContact e ⊆
    polygonRelInterior (χ e.val.1) (s e.val.1) (r.profile e.val.1) := by
  obtain ⟨b, hb, hi, _⟩ := r.edge e.val.1 e.val.2 e.property.1 e.property.2
  rw [ZeroRepresentation.edgeContact, hb]
  exact hi

theorem shrink_inside (U : Set Point) (hU : IsOpen U) (hcontact : r.edgeContact e ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      planeLift (χ e.val.2) (s e.val.2) '' (L.zone.shrink ε hε).window.closed ⊆ U := by
  have hpre : IsOpen ((planeLift (χ e.val.2) (s e.val.2)) ⁻¹' U) :=
    hU.preimage (continuous_planeLift _ _)
  have hj : L.contact.carrier ⊆ (planeLift (χ e.val.2) (s e.val.2)) ⁻¹' U := by
    intro p hp
    apply hcontact
    rw [← L.lifted_contact]
    exact ⟨p, hp, rfl⟩
  obtain ⟨δ, hδ, hs⟩ := L.zone.shrink_window_inside_open _ hpre hj
  exact ⟨δ, hδ, fun ε hε hb p hp => by
    obtain ⟨q, hq, rfl⟩ := hp
    exact hs ε hε hb hq⟩

#print axioms projected_contact
#print axioms lifted_contact
#print axioms shrink_inside
end ContactLeaf
end Conj1.LetterA
end


