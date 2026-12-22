import Conj1.LetterATraceCollars
import Conj1.LetterAIntervalsAttachmentZones
import Conj1.LetterAFreeTerminals

/-! Concrete indexing, labels, and literal leaf geometry for the initial
rectangular seeds of the controlled attachment construction. -/

noncomputable section

namespace Conj1.LetterA.Forest

abbrev AssignedObstacle {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) := {k : K // D.owner k ≠ none}

instance assignedObstacleFintype {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) : Fintype (AssignedObstacle D) := by
  classical
  unfold AssignedObstacle
  infer_instance

theorem assigned_owner_exists {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (k : AssignedObstacle D) : ∃ a, D.owner k.val = some a := by
  cases hk : D.owner k.val with
  | none => exact False.elim (k.property hk)
  | some a => exact ⟨a, rfl⟩

def assignedOwner {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (k : AssignedObstacle D) : L :=
  Classical.choose (assigned_owner_exists D k)

theorem assignedOwner_eq {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (k : AssignedObstacle D) :
    D.owner k.val = some (assignedOwner D k) := Classical.choose_spec (assigned_owner_exists D k)

abbrev SeedIndex {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) := L ⊕ (T ⊕ AssignedObstacle D)

def seedLabel {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) : SeedIndex D → L :=
  Sum.elim id (Sum.elim D.terminal_label (assignedOwner D))

def seedObstacle {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) : SeedIndex D → Option K :=
  Sum.elim (fun _ => none) (Sum.elim (fun _ => none) (fun k => some k.val))

def seedRectangle {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect) : SeedIndex D → Rect :=
  Sum.elim free (Sum.elim D.terminal (fun k => (D.contact k.val).collar ε hε))

def seedProfile {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect) (i : SeedIndex D) : Profile :=
  GlueGeom.rectangleProfile (seedRectangle D ε hε free i)

theorem seedProfile_carrier {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect) (i : SeedIndex D) :
    (seedProfile D ε hε free i).carrier = (seedRectangle D ε hε free i).closed :=
  GlueGeom.rectangleProfile_carrier _

theorem seedProfile_simple {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect) (i : SeedIndex D) :
    IsSimpleProfile (seedProfile D ε hε free i) := by
  unfold IsSimpleProfile
  rw [seedProfile_carrier]
  exact ⟨rectangleHomeomorphUnitSquare _⟩

def ContactInterval.collarLeafTip {I : ObstacleInterval} (J : ContactInterval I)
    (ε : ℝ) (hε : 0 < ε) : LeafTipZone (GlueGeom.rectangleProfile (J.collar ε hε)) I J where
  depth := ε / 2
  margin := 1
  depth_pos := by positivity
  margin_pos := by norm_num
  local_picture p hn hlo hhi := by
    rw [GlueGeom.rectangleProfile_carrier, J.mem_collar ε hε p]
    constructor
    · exact fun hp => ⟨hp.1.1, hp.2⟩
    · intro hp
      refine ⟨⟨hp.1, ?_⟩, hp.2⟩
      have hu := (abs_lt.mp hn).2
      linarith

theorem seed_assigned_exact {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (i : SeedIndex D) (k : K) (hi : seedObstacle D i = some k) :
    (seedProfile D ε hε free i).carrier ∩ (D.obstacle k).carrier = (D.contact k).carrier := by
  rcases i with a | t | a
  · cases hi
  · cases hi
  · have hk : a.val = k := Option.some.inj hi
    subst k
    rw [seedProfile_carrier, Set.inter_comm]
    exact (D.contact a.val).intersection_exact ε hε

def seed_assigned_leaf {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (i : SeedIndex D) (k : K) (hi : seedObstacle D i = some k) :
    LeafTipZone (seedProfile D ε hε free i) (D.obstacle k) (D.contact k) := by
  rcases i with a | t | a
  · cases hi
  · cases hi
  · have hk : a.val = k := Option.some.inj hi
    subst k
    exact (D.contact a.val).collarLeafTip ε hε

def rectClosedBox (r : Rect) : Detour.ClosedBox where
  lo := r.lo
  hi := r.hi
  ordered j := (r.positive j).le

theorem seedLabel_surjective {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) : Function.Surjective (seedLabel D) :=
  fun a => ⟨Sum.inl a, rfl⟩

theorem seed_obstacle_owner {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (i : SeedIndex D) (k : K)
    (hi : seedObstacle D i = some k) : D.owner k = some (seedLabel D i) := by
  rcases i with a | t | a
  · cases hi
  · cases hi
  · have hk : a.val = k := Option.some.inj hi
    subst k
    exact assignedOwner_eq D a

theorem rectangle_generic_of_line_absent (r : Rect) (j : Fin 2) (c : ℝ)
    (ha : ¬ (r.lo j ≤ c ∧ c ≤ r.hi j)) : c ≠ r.lo j ∧ c ≠ r.hi j := by
  constructor
  · intro heq
    apply ha
    rw [heq]
    exact ⟨le_rfl, (r.positive j).le⟩
  · intro heq
    apply ha
    rw [heq]
    exact ⟨(r.positive j).le, le_rfl⟩

theorem rectangle_trace_empty_of_line_absent (r : Rect) (j : Fin 2) (c : ℝ)
    (ha : ¬ (r.lo j ≤ c ∧ c ≤ r.hi j)) : Trace.trace j c r.closed = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro t ht
  exact ha ((Trace.mem_trace_rect j c t r).mp ht).1

#print axioms ContactInterval.collarLeafTip
#print axioms seed_assigned_leaf
#print axioms seed_obstacle_owner

end Conj1.LetterA.Forest

end
