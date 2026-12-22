import Conj1.LetterAContactFrame

/-! Concrete simultaneous profile trims indexed by incoming graph edges.
The windows are disjoint because their actual lifts lie in disjoint contact
boxes. Outgoing receiver regions remain untouched. -/
noncomputable section
namespace Conj1.LetterA

abbrev IncomingEdge {V : Type*} (G : SimpleGraph V) (χ : V → Axis) (v : V) :=
  {e : OrderedEdge G χ // e.val.2 = v}

instance incomingEdgeFintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : V → Axis) (v : V) : Fintype (IncomingEdge G χ v) := by
  classical
  unfold IncomingEdge OrderedEdge
  infer_instance

namespace GuardedLeafSystem
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {r : ZeroRepresentation G χ s} (B : GuardedLeafSystem r)

def incomingInterval (v : V) (e : IncomingEdge G χ v) : Forest.ObstacleInterval :=
  (B.leaf e.val).interval

def incomingContact (v : V) (e : IncomingEdge G χ v) :
    Forest.ContactInterval (B.incomingInterval v e) := (B.leaf e.val).contact

def incomingZone (v : V) (e : IncomingEdge G χ v) :
    Forest.LeafTipZone (r.profile v) (B.incomingInterval v e) (B.incomingContact v e) := by
  rcases e with ⟨e, he⟩
  subst v
  exact (B.leaf e).zone

theorem incomingZone_window (v : V) (e : IncomingEdge G χ v) :
    (B.incomingZone v e).window = (B.leaf e.val).zone.window := by
  rcases e with ⟨e, he⟩
  subst v
  rfl

theorem incomingZone_inner (v : V) (e : IncomingEdge G χ v) :
    Forest.TipInnerWindow (B.incomingZone v e) = Forest.TipInnerWindow (B.leaf e.val).zone := by
  rcases e with ⟨e, he⟩
  subst v
  rfl

theorem incoming_disjoint (v : V) (e f : IncomingEdge G χ v) (hef : e ≠ f) :
    Disjoint (B.incomingZone v e).window.closed (B.incomingZone v f).window.closed := by
  rw [B.incomingZone_window, B.incomingZone_window]
  apply Set.disjoint_left.mpr
  intro p hp hq
  have he : planeLift (χ v) (s v) p ∈ BoxGuard.closed (B.leaf e.val).segment.box B.width := by
    apply BoxGuard.open_subset_closed
    have hh := B.window_inside e.val (Set.mem_image_of_mem _ hp)
    simpa only [e.property] using hh
  have hf : planeLift (χ v) (s v) p ∈ BoxGuard.closed (B.leaf f.val).segment.box B.width := by
    apply BoxGuard.open_subset_closed
    have hh := B.window_inside f.val (Set.mem_image_of_mem _ hq)
    simpa only [f.property] using hh
  exact Set.disjoint_left.mp (B.disjoint e.val f.val (fun h => hef (Subtype.ext h))) he hf

theorem receiver_avoids_windows (e : OrderedEdge G χ) (p : Point)
    (hp : p ∈ BoxGuard.opened (B.leaf e).segment.box B.width)
    (f : IncomingEdge G χ e.val.1) :
    (χ e.val.1).project p ∉ (B.incomingZone e.val.1 f).window.closed := by
  rw [B.incomingZone_window]
  intro hf
  have hef : e ≠ f.val := by
    intro hh
    have he : e.val.2 = e.val.1 := by simpa only [← hh] using f.property
    exact e.property.1.ne he.symm
  have he : normalFoot (χ e.val.1) (s e.val.1) p ∈
      BoxGuard.closed (B.leaf e).segment.box B.width := by
    apply BoxGuard.open_subset_closed
    apply BoxGuard.foot_open _ _ _ _ _ B.positive hp
    · exact Trace.jointPoint_first _ _ _ _ _
    · exact Trace.jointPoint_first _ _ _ _ _
  have hmem := B.window_inside f.val (Set.mem_image_of_mem _ hf)
  have hfoot : planeLift (χ f.val.val.2) (s f.val.val.2) ((χ e.val.1).project p) =
      normalFoot (χ e.val.1) (s e.val.1) p := by
    rw [f.property]
    exact lift_project_foot _ _ _
  rw [hfoot] at hmem
  exact Set.disjoint_left.mp (B.disjoint e f.val hef) he (BoxGuard.open_subset_closed _ _ hmem)

theorem trim_family : ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ δ →
    ∃ q' : V → Profile, (∀ v, IsSimpleProfile (q' v)) ∧
      (∀ v, (q' v).carrier ⊆ (r.profile v).carrier) ∧
      (∀ v p, (∀ e : IncomingEdge G χ v, p ∉ (B.incomingZone v e).window.closed) →
        (p ∈ (q' v).carrier ↔ p ∈ (r.profile v).carrier)) ∧
      (∀ v (e : IncomingEdge G χ v) p, p ∈ Forest.TipInnerWindow (B.incomingZone v e) →
        (p ∈ (q' v).carrier ↔ (B.incomingInterval v e).level + h ≤ p (B.incomingInterval v e).axis ∧
          (B.incomingContact v e).lo ≤ p (Trace.other (B.incomingInterval v e).axis) ∧
          p (Trace.other (B.incomingInterval v e).axis) ≤ (B.incomingContact v e).hi)) :=
  Forest.finite_family_tip_trimming (IncomingEdge G χ) r.profile r.simple
    B.incomingInterval B.incomingContact B.incomingZone B.incoming_disjoint

#print axioms incoming_disjoint
#print axioms receiver_avoids_windows
#print axioms trim_family
end GuardedLeafSystem
end Conj1.LetterA
end

