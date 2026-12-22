import Conj1.LetterAGraphTrimming
import Conj1.LetterAOrderedThickening

/-! Concrete finite trims retain every outgoing receiver region and realize
one flat, positive-area face at every oriented contact. -/
noncomputable section
namespace Conj1.LetterA

structure TrimmedFamily {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    {r : ZeroRepresentation G χ s} (B : GuardedLeafSystem r) (h : ℝ) where
  profile : V → Profile
  simple : ∀ v, IsSimpleProfile (profile v)
  deletes : ∀ v, (profile v).carrier ⊆ (r.profile v).carrier
  unchanged : ∀ v p, (∀ e : IncomingEdge G χ v, p ∉ (B.incomingZone v e).window.closed) →
    (p ∈ (profile v).carrier ↔ p ∈ (r.profile v).carrier)
  local_tip : ∀ v (e : IncomingEdge G χ v) p,
    p ∈ Forest.TipInnerWindow (B.incomingZone v e) →
    (p ∈ (profile v).carrier ↔ (B.incomingInterval v e).level + h ≤ p (B.incomingInterval v e).axis ∧
      (B.incomingContact v e).lo ≤ p (Trace.other (B.incomingInterval v e).axis) ∧
      p (Trace.other (B.incomingInterval v e).axis) ≤ (B.incomingContact v e).hi)

theorem exists_trimmedFamily {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    {r : ZeroRepresentation G χ s} (B : GuardedLeafSystem r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ δ → Nonempty (TrimmedFamily B h) := by
  obtain ⟨δ, hδ, htrim⟩ := B.trim_family
  refine ⟨δ, hδ, ?_⟩
  intro h hpos hbound
  obtain ⟨q, hsimple, hsub, hsame, hlocal⟩ := htrim h hpos hbound
  exact ⟨⟨q, hsimple, hsub, hsame, hlocal⟩⟩

namespace TrimmedFamily
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {r : ZeroRepresentation G χ s} {B : GuardedLeafSystem r} {h : ℝ} (T : TrimmedFamily B h)

theorem receiver (e : OrderedEdge G χ) (p : Point)
    (hg : p ∈ BoxGuard.opened (B.leaf e).segment.box B.width)
    (hr : p ∈ (B.leaf e).localRegion) :
    (χ e.val.1).project p ∈ (T.profile e.val.1).carrier := by
  apply (T.unchanged _ _ (B.receiver_avoids_windows e p hg)).mpr
  exact interior_subset hr.1

theorem later_iff (e : OrderedEdge G χ) (p : Point)
    (hr : p ∈ (B.leaf e).localRegion) :
    (χ e.val.2).project p ∈ (T.profile e.val.2).carrier ↔
      s e.val.1 + h ≤ p (χ e.val.1) ∧
        (B.leaf e).contact.lo ≤ p (Trace.remaining (χ e.val.1) (χ e.val.2)) ∧
        p (Trace.remaining (χ e.val.1) (χ e.val.2)) ≤ (B.leaf e).contact.hi := by
  have hh := T.local_tip e.val.2 ⟨e, rfl⟩ ((χ e.val.2).project p)
    (by rw [B.incomingZone_inner]; exact hr.2)
  change _ ↔ (B.leaf e).interval.level + h ≤ (χ e.val.2).project p (B.leaf e).interval.axis ∧
    (B.leaf e).contact.lo ≤ (χ e.val.2).project p (Trace.other (B.leaf e).interval.axis) ∧
    (χ e.val.2).project p (Trace.other (B.leaf e).interval.axis) ≤ (B.leaf e).contact.hi at hh
  rw [(B.leaf e).axis, (B.leaf e).level,
    project_traceIndex (orderedEdge_transverse e), project_other_traceIndex (orderedEdge_transverse e)] at hh
  exact hh

theorem local_flat (hh : 0 < h) (e : OrderedEdge G χ) (p : Point)
    (hr : p ∈ (B.leaf e).localRegion)
    (hp : p ∈ (profilePlate χ s T.profile h hh e.val.1).solid)
    (hq : p ∈ (profilePlate χ s T.profile h hh e.val.2).solid) :
    p (χ e.val.1) = s e.val.1 + h := by
  have ha := (BlockTwoNormalCycle.solid_iff _ _).mp hp
  have hb := (BlockTwoNormalCycle.solid_iff _ _).mp hq
  exact le_antisymm ha.1.2 ((T.later_iff e p hr).mp hb.2).1

theorem face (hh : 0 < h) (η : ℝ) (hη : h < η) (hηγ : η < B.width)
    (hregion : ∀ e, BoxGuard.closed (B.leaf e).segment.box η ⊆ (B.leaf e).localRegion)
    (e : OrderedEdge G χ) :
    FaceContact (profilePlate χ s T.profile h hh e.val.1)
      (profilePlate χ s T.profile h hh e.val.2) := by
  let L := B.leaf e
  refine ⟨χ e.val.1, contactFace (orderedEdge_transverse e) (s e.val.1) (s e.val.2)
    L.contact.lo L.contact.hi h L.contact.positive hh, ?_⟩
  intro p hp
  have hbox : p ∈ BoxGuard.closed L.segment.box h :=
    contactFace_near_segment (orderedEdge_transverse e) _ _ _ _ _ L.contact.positive hh hp
  have hlocal : p ∈ L.localRegion := hregion e (BoxGuard.closed_mono _ hη.le hbox)
  have hglobal : p ∈ BoxGuard.opened L.segment.box B.width :=
    BoxGuard.closed_subset_open _ (hη.trans hηγ) hbox
  have ha := contactFace_first (orderedEdge_transverse e) _ _ _ _ _ L.contact.positive hh hp
  have hb := contactFace_second (orderedEdge_transverse e) _ _ _ _ _ L.contact.positive hh hp
  have hc := contactFace_remaining (orderedEdge_transverse e) _ _ _ _ _ L.contact.positive hh hp
  constructor
  · apply (BlockTwoNormalCycle.solid_iff _ _).mpr
    refine ⟨?_, T.receiver e p hglobal hlocal⟩
    change s e.val.1 - h ≤ p (χ e.val.1) ∧ p (χ e.val.1) ≤ s e.val.1 + h
    rw [ha]
    constructor <;> linarith
  · apply (BlockTwoNormalCycle.solid_iff _ _).mpr
    refine ⟨hb, (T.later_iff e p hlocal).mpr ?_⟩
    exact ⟨ha.ge, hc⟩

#print axioms local_flat
#print axioms face
end TrimmedFamily
end Conj1.LetterA
end
