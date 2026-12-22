import Conj1.LetterAIntervalsAttachmentPorts

/-! Initial free-face ports for the actual seed construction, with guards
avoiding all critical lines and every obstacle. Assigned contact windows are
shrunk after choosing the ports, so they avoid every route guard as well. -/

noncomputable section

namespace Conj1.LetterA.Forest

def seedAxis {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) : SeedIndex D → Fin 2 :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun k => (D.obstacle k.val).axis))

structure InitialSeedPorts {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect) where
  port : ∀ i, UpperPort (seedProfile D ε hε free i)
  terminal : ∀ i, (port i).terminal = seedRectangle D ε hε free i
  axis : ∀ i, (port i).axis = seedAxis D i
  remainder : ∀ i, (port i).remainder = ∅
  guards_disjoint : ∀ i j, i ≠ j → Disjoint (port i).guard.closed (port j).guard.closed
  other_seed : ∀ i j, i ≠ j → Disjoint (port i).guard.closed (seedRectangle D ε hε free j).closed
  obstacle : ∀ i k, Disjoint (port i).guard.closed (D.obstacle k).carrier
  critical : ∀ i j c, c ∈ D.critical j → Trace.trace j c (port i).guard.closed = ∅
  leaf : ∀ k : AssignedObstacle D,
    LeafTipZone (seedProfile D ε hε free (Sum.inr (Sum.inr k)))
      (D.obstacle k.val) (D.contact k.val)
  leaf_pairwise : ∀ k l : AssignedObstacle D, k ≠ l →
    Disjoint (leaf k).window.closed (leaf l).window.closed
  leaf_guard : ∀ k i, Disjoint (leaf k).window.closed (port i).guard.closed

theorem initial_seed_ports {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (ε : ℝ) (hε : 0 < ε) (free : L → Rect)
    (hpair : ∀ i j : SeedIndex D, i ≠ j →
      Disjoint (seedRectangle D ε hε free i).closed (seedRectangle D ε hε free j).closed)
    (hgen : ∀ i j c, c ∈ D.critical j →
      c ≠ (seedRectangle D ε hε free i).lo j ∧ c ≠ (seedRectangle D ε hε free i).hi j)
    (hother : ∀ i k, seedObstacle D i ≠ some k →
      Disjoint (seedRectangle D ε hε free i).closed (D.obstacle k).carrier) :
    Nonempty (InitialSeedPorts D ε hε free) := by
  classical
  let r := seedRectangle D ε hε free
  let j := seedAxis D
  have hex i := exists_good_upper_face_point (r i) (j i) D.critical
    (fun c hc => (hgen i (j i) c hc).2)
  choose p hpface hptrans hpgood using hex
  have hp i : p i ∈ (r i).closed := by
    intro k
    by_cases hk : k = j i
    · subst k
      rw [hpface i]
      exact ⟨((r i).positive _).le, le_rfl⟩
    · exact ⟨(hptrans i k hk).1.le, (hptrans i k hk).2.le⟩
  have hpobs i k : p i ∉ (D.obstacle k).carrier := by
    by_cases hown : seedObstacle D i = some k
    · rcases i with a | t | a
      · cases hown
      · cases hown
      · have hk : a.val = k := Option.some.inj hown
        subst k
        intro hob
        have hn := ((D.obstacle a.val).mem_carrier (p (Sum.inr (Sum.inr a)))).mp hob |>.1
        have hf := hpface (Sum.inr (Sum.inr a))
        simp only [j, seedAxis, r, seedRectangle, Sum.elim_inr, ContactInterval.collar,
          if_pos rfl, ite_true] at hf
        linarith
    · exact Set.disjoint_left.mp (hother i k hown) (hp i)
  let B := ⋃ k, (D.obstacle k).carrier
  have hB : IsClosed B := (isCompact_iUnion (fun k => closedBox_compact (D.obstacle k).box)).isClosed
  have hpB i : p i ∉ B := by
    intro hb
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hb
    exact hpobs i k hk
  obtain ⟨P, hPdata, hPpair, hPseed, hPB, hPcrit⟩ :=
    exists_rectangle_family_ports r j p hpface hptrans hpair D.critical hpgood B hB hpB
  have hPobs i k : Disjoint (P i).guard.closed (D.obstacle k).carrier := by
    apply Set.disjoint_left.mpr
    intro z hz hk
    exact Set.disjoint_left.mp (hPB i) hz (Set.mem_iUnion.mpr ⟨k, hk⟩)
  let Q := ⋃ i, (P i).guard.closed
  have hQ : IsClosed Q := (isCompact_iUnion (fun i => Leaf.rect_compact (P i).guard)).isClosed
  let Z (k : AssignedObstacle D) := (D.contact k.val).collarLeafTip ε hε
  have hcontact (k : AssignedObstacle D) : (D.contact k.val).carrier ⊆ Qᶜ := by
    intro z hz hm
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
    have hzI : z ∈ (D.obstacle k.val).carrier := by
      apply ((D.obstacle k.val).mem_carrier z).mpr
      exact ⟨hz.1, (D.contact k.val).left_margin.le.trans hz.2.1,
        hz.2.2.trans (D.contact k.val).right_margin.le⟩
    exact Set.disjoint_left.mp (hPobs i k.val) hi hzI
  obtain ⟨d, hd, hw⟩ := finite_leaf_tip_windows D.obstacle D.contact
    (fun k : AssignedObstacle D => k.val) (fun _ _ h => Subtype.ext h)
    (fun k => GlueGeom.rectangleProfile ((D.contact k.val).collar ε hε)) Z
    D.obstacles_disjoint (fun _ => Qᶜ) (fun _ => hQ.isOpen_compl) hcontact
  obtain ⟨hinside, hwpair, _⟩ := hw d hd le_rfl
  refine ⟨{
    port := P
    terminal := fun i => (hPdata i).1
    axis := fun i => (hPdata i).2.1
    remainder := fun i => (hPdata i).2.2
    guards_disjoint := hPpair
    other_seed := hPseed
    obstacle := hPobs
    critical := hPcrit
    leaf := fun k => (Z k).shrink d hd
    leaf_pairwise := hwpair
    leaf_guard := ?_ }⟩
  intro k i
  apply Set.disjoint_left.mpr
  intro z hz hi
  exact hinside k hz (Set.mem_iUnion.mpr ⟨i, hi⟩)

theorem exists_initial_ported_seeds {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (bound : ℝ) (hbound : 0 < bound) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ε < bound ∧ ∃ free : L → Rect,
      (∀ i j : SeedIndex D, i ≠ j →
        Disjoint (seedRectangle D ε hε free i).closed (seedRectangle D ε hε free j).closed) ∧
      (∀ i j c, c ∈ D.critical j →
        c ≠ (seedRectangle D ε hε free i).lo j ∧ c ≠ (seedRectangle D ε hε free i).hi j) ∧
      (∀ i k, seedObstacle D i ≠ some k →
        Disjoint (seedRectangle D ε hε free i).closed (D.obstacle k).carrier) ∧
      Nonempty (InitialSeedPorts D ε hε free) := by
  obtain ⟨ε, hε, hb, free, hp, hg, _, _, ho, _⟩ := exists_attachment_seed_rectangles D bound hbound
  exact ⟨ε, hε, hb, free, hp, hg, ho, initial_seed_ports D ε hε free hp hg ho⟩

#print axioms initial_seed_ports
#print axioms exists_initial_ported_seeds

end Conj1.LetterA.Forest

end
