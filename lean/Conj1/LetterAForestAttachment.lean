import Conj1.LetterAObstacleCollars
import Conj1.LetterATraceSites

/-! Exact interface for the controlled finite labelled forest attachment.

This file fixes the geometric constructor's input/output signature. It defines
the construction principle as an open proposition; it does not assert it as a
theorem or introduce an axiom. Subsequent conditional graph assembly can refer
to this interface while the geometric constructor is proved independently.
-/

noncomputable section

namespace Conj1.LetterA.Forest

/-- A bounded open neighborhood of the whole contact segment, including its
endpoints, in which the resulting profile has the literal one-sided tongue
picture needed for shortening and positive-thickness face contact. -/
structure LeafTipZone (q : Profile) (I : ObstacleInterval) (J : ContactInterval I) where
  depth : ℝ
  margin : ℝ
  depth_pos : 0 < depth
  margin_pos : 0 < margin
  local_picture : ∀ p : PlanePoint,
    |p I.axis - I.level| < depth →
    J.lo - margin < p (Trace.other I.axis) → p (Trace.other I.axis) < J.hi + margin →
    (p ∈ q.carrier ↔ I.level ≤ p I.axis ∧
      J.lo ≤ p (Trace.other I.axis) ∧ p (Trace.other I.axis) ≤ J.hi)

/-- Controlled inputs sufficient for the X/Y/Z stages. The additional
critical-line clauses match the chosen terminal sites: each terminal crosses
at most one future critical line and no forced contact tip lies on one. -/
structure AttachmentInput (L K T : Type*) [Fintype L] [Fintype K] [Fintype T] where
  obstacle : K → ObstacleInterval
  contact : ∀ k, ContactInterval (obstacle k)
  owner : K → Option L
  terminal : T → Rect
  terminal_label : T → L
  site : T → PlanePoint
  critical : Fin 2 → Finset ℝ
  obstacles_disjoint : ∀ i k, i ≠ k → Disjoint (obstacle i).carrier (obstacle k).carrier
  terminals_disjoint : ∀ i t, i ≠ t → Disjoint (terminal i).closed (terminal t).closed
  terminal_obstacle : ∀ t k, Disjoint (terminal t).closed (obstacle k).carrier
  site_interior : ∀ t, site t ∈ interior (terminal t).closed
  terminal_generic : ∀ t j c, c ∈ critical j →
    c ≠ (terminal t).lo j ∧ c ≠ (terminal t).hi j
  terminal_line_site : ∀ t j c, c ∈ critical j →
    (terminal t).lo j ≤ c → c ≤ (terminal t).hi j → site t j = c
  site_one_line : ∀ t, ¬ (site t 0 ∈ critical 0 ∧ site t 1 ∈ critical 1)
  tip_avoids_critical : ∀ k, owner k ≠ none → ∀ j c, c ∈ critical j →
    ∀ p ∈ (contact k).carrier, p j ≠ c

structure AttachmentOutput {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) where
  profile : L → Profile
  simple : ∀ a, IsSimpleProfile (profile a)
  disjoint : ∀ a b, a ≠ b → Disjoint (profile a).carrier (profile b).carrier
  terminal_included : ∀ t, (D.terminal t).closed ⊆ (profile (D.terminal_label t)).carrier
  assigned_contact : ∀ a k, D.owner k = some a →
    (profile a).carrier ∩ (D.obstacle k).carrier = (D.contact k).carrier
  other_obstacle : ∀ a k, D.owner k ≠ some a →
    Disjoint (profile a).carrier (D.obstacle k).carrier
  leaf_tip : ∀ a k, D.owner k = some a → LeafTipZone (profile a) (D.obstacle k) (D.contact k)
  generic : ∀ a j c, c ∈ D.critical j → Trace.Generic (profile a).rectangles j c
  isolated_sites : ∀ j c, c ∈ D.critical j →
    Function.Injective (fun t : {t : T // D.site t j = c} =>
      connectedComponentIn (Trace.trace j c (profile (D.terminal_label t.val)).carrier)
        (D.site t.val (Trace.other j)))
  complement_pathConnected : IsPathConnected
    ((⋃ a, (profile a).carrier) ∪ (⋃ k, (D.obstacle k).carrier))ᶜ

/- -/
def AttachmentPrinciple : Prop :=
  ∀ (L K T : Type) [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T), Nonempty (AttachmentOutput D)

theorem AttachmentOutput.site_interior {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    {D : AttachmentInput L K T} (R : AttachmentOutput D) (t : T) :
    D.site t ∈ interior (R.profile (D.terminal_label t)).carrier :=
  interior_mono (R.terminal_included t) (D.site_interior t)

#print axioms AttachmentOutput.site_interior

end Conj1.LetterA.Forest

end
