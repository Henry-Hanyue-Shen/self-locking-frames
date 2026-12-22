import Conj1.LetterAIntervalsAttachmentSeedPorts
import Conj1.LetterAForestPortedFamily

/-! The actual initial PortedForest, with one ambient rectangle chart per
seed and the previously constructed protected ports and literal leaf tips. -/

noncomputable section

namespace Conj1.LetterA.Forest

def seedOwner {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (k : K) : Option (SeedIndex D) := by
  classical
  exact if hk : D.owner k = none then none else some (Sum.inr (Sum.inr ⟨k, hk⟩))

theorem seedOwner_some_iff {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (k : K) (i : SeedIndex D) :
    seedOwner D k = some i ↔ seedObstacle D i = some k := by
  classical
  constructor
  · intro hi
    by_cases hk : D.owner k = none
    · simp [seedOwner, hk] at hi
    · have he : some (Sum.inr (Sum.inr (⟨k, hk⟩ : AssignedObstacle D))) = some i := by
        simpa only [seedOwner, dif_neg hk] using hi
      rw [← Option.some.inj he]
      rfl
  · intro hi
    rcases i with a | t | a
    · cases hi
    · cases hi
    · have he : a.val = k := Option.some.inj hi
      subst k
      simp [seedOwner, a.property]

theorem seedOwner_none_iff {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (k : K) : seedOwner D k = none ↔ D.owner k = none := by
  classical
  unfold seedOwner
  split_ifs with hk <;> simp [hk]

theorem seedOwner_label {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (k : K) :
    (seedOwner D k).map (seedLabel D) = D.owner k := by
  classical
  by_cases hk : D.owner k = none
  · simp [seedOwner, hk]
  · rw [seedOwner, dif_neg hk]
    exact (assignedOwner_eq D ⟨k, hk⟩).symm

def initialSeedTip {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (P : InitialSeedPorts D ε hε free) (i : SeedIndex D) (k : K)
    (hi : seedOwner D k = some i) :
    LeafTipZone (seedProfile D ε hε free i) (D.obstacle k) (D.contact k) := by
  have hk := (seedOwner_some_iff D k i).mp hi
  rcases i with a | t | a
  · cases hk
  · cases hk
  · have he : a.val = k := Option.some.inj hk
    subst k
    exact P.leaf a

theorem initialSeedTip_guard {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (P : InitialSeedPorts D ε hε free) (i a : SeedIndex D) (k : K)
    (ha : seedOwner D k = some a) :
    Disjoint (P.port i).guard.closed (initialSeedTip D ε hε free P a k ha).window.closed := by
  have hk := (seedOwner_some_iff D k a).mp ha
  rcases a with b | t | b
  · cases hk
  · cases hk
  · have he : b.val = k := Option.some.inj hk
    subst k
    exact (P.leaf_guard b i).symm

def initialPortedForest {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (P : InitialSeedPorts D ε hε free)
    (hpair : ∀ i j : SeedIndex D, i ≠ j →
      Disjoint (seedRectangle D ε hε free i).closed (seedRectangle D ε hε free j).closed)
    (hother : ∀ i k, seedObstacle D i ≠ some k →
      Disjoint (seedRectangle D ε hε free i).closed (D.obstacle k).carrier) :
    PortedForest (SeedIndex D) K D.obstacle D.contact where
  profile := seedProfile D ε hε free
  chart i := Detour.rectChart (seedRectangle D ε hε free i)
  chart_carrier i := by
    rw [seedProfile_carrier]
    ext p
    exact (Detour.rectChart_norm_le_iff _ p).symm
  port := P.port
  owner := seedOwner D
  disjoint := by
    intro i j hij
    rw [seedProfile_carrier, seedProfile_carrier]
    exact hpair i j hij
  intervals_disjoint := D.obstacles_disjoint
  assigned i k hi := seed_assigned_exact D ε hε free i k ((seedOwner_some_iff D k i).mp hi)
  avoids := by
    intro i k hi
    rw [seedProfile_carrier]
    exact hother i k (fun he => hi ((seedOwner_some_iff D k i).mpr he))
  tip := initialSeedTip D ε hε free P
  guards_disjoint := P.guards_disjoint
  guard_other := by
    intro i j hij
    rw [seedProfile_carrier]
    exact P.other_seed i j hij
  guard_interval := P.obstacle
  guard_tip := initialSeedTip_guard D ε hε free P

theorem initialPortedForest_untouched {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (P : InitialSeedPorts D ε hε free) (hpair hother) (i : SeedIndex D) :
    ((initialPortedForest D ε hε free P hpair hother).profile i).carrier =
      ((initialPortedForest D ε hε free P hpair hother).port i).terminal.closed := by
  change (seedProfile D ε hε free i).carrier = (P.port i).terminal.closed
  rw [P.terminal, seedProfile_carrier]

theorem initialPortedForest_generic {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (P : InitialSeedPorts D ε hε free) (hpair hother)
    (hgen : ∀ i j c, c ∈ D.critical j →
      c ≠ (seedRectangle D ε hε free i).lo j ∧ c ≠ (seedRectangle D ε hε free i).hi j)
    (i : SeedIndex D) (j : Fin 2) (c : ℝ) (hc : c ∈ D.critical j) :
    Trace.Generic ((initialPortedForest D ε hε free P hpair hother).profile i).rectangles j c := by
  intro r hr
  have he : r = seedRectangle D ε hε free i := by
    simpa only [initialPortedForest, seedProfile, GlueGeom.rectangleProfile, List.mem_singleton] using hr
  subst r
  exact hgen i j c hc

theorem initialPortedForest_terminal {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (P : InitialSeedPorts D ε hε free) (hpair hother) (t : T) :
    ((initialPortedForest D ε hε free P hpair hother).profile (Sum.inr (Sum.inl t))).carrier =
      (D.terminal t).closed := seedProfile_carrier _ _ _ _ _

theorem InitialSeedPorts.guard_critical_lines {L K T : Type*}
    [Fintype L] [Fintype K] [Fintype T]
    {D : AttachmentInput L K T} {ε : ℝ} {hε : 0 < ε} {free : L → Rect}
    (P : InitialSeedPorts D ε hε free) (i : SeedIndex D) (j : Fin 2) (c : ℝ)
    (hc : c ∈ D.critical j) : Disjoint (P.port i).guard.closed {p | p j = c} := by
  apply Set.disjoint_left.mpr
  intro p hp hn
  change p j = c at hn
  have he : Trace.linePoint j c (p (Trace.other j)) = p := by
    simpa only [hn] using Trace.linePoint_coordinates j p
  have hm : p (Trace.other j) ∈ Trace.trace j c (P.port i).guard.closed := by
    change Trace.linePoint j c (p (Trace.other j)) ∈ (P.port i).guard.closed
    rw [he]
    exact hp
  rw [P.critical i j c hc] at hm
  exact hm

theorem initial_terminal_sites_isolated {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (j : Fin 2) (c : ℝ) :
    Function.Injective (fun t : CriticalTerminal D j c =>
      connectedComponentIn
        (Trace.trace j c (seedProfile D ε hε free (Sum.inr (Sum.inl t.val))).carrier)
        (D.site t.val (Trace.other j))) := by
  intro t u heq
  by_contra htu
  have hsite : D.site t.val ∈ (D.terminal t.val).closed := interior_subset (D.site_interior t.val)
  have he : Trace.linePoint j c (D.site t.val (Trace.other j)) = D.site t.val := by
    simpa only [t.property] using Trace.linePoint_coordinates j (D.site t.val)
  have ht : D.site t.val (Trace.other j) ∈
      Trace.trace j c (seedProfile D ε hε free (Sum.inr (Sum.inl t.val))).carrier := by
    change Trace.linePoint j c (D.site t.val (Trace.other j)) ∈
      (seedProfile D ε hε free (Sum.inr (Sum.inl t.val))).carrier
    rw [he, seedProfile_carrier]
    exact hsite
  have hcomp := mem_connectedComponentIn ht
  dsimp only at heq
  rw [heq] at hcomp
  have hu := connectedComponentIn_subset _ _ hcomp
  change Trace.linePoint j c (D.site t.val (Trace.other j)) ∈
    (seedProfile D ε hε free (Sum.inr (Sum.inl u.val))).carrier at hu
  rw [he, seedProfile_carrier] at hu
  exact Set.disjoint_left.mp (D.terminals_disjoint t.val u.val
    (fun heq => htu (Subtype.ext heq))) hsite hu

#print axioms initialPortedForest
#print axioms initial_terminal_sites_isolated

end Conj1.LetterA.Forest

end
