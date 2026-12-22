import Conj1.LetterAForestConstructionState
import Conj1.LetterARectilinearBridgeGenericPorted
import Conj1.LetterARectilinearBridgeCritical

/-! The actual local merge preserves the finite construction's literal
rectangle genericity and every old critical-line trace at one new width. -/

noncomputable section

namespace Conj1.LetterA.Forest.AttachmentState

variable {L K T A : Type*} [Fintype L] [Fintype K] [Fintype T] [Fintype A]
  {D : AttachmentInput L K T} (S : AttachmentState D A)

theorem exists_merge_patch (a b : A) (hab : a ≠ b) (hbg : ¬ S.grown b) :
    ∃ P : MergePatch S.forest a b,
      (∀ j c, c ∈ D.critical j → Trace.Generic P.profile.rectangles j c) ∧
      (∀ j c, c ∈ D.critical j → ∀ i,
        Disjoint (Trace.trace j c P.added) (Trace.trace j c (S.forest.profile i).carrier)) := by
  classical
  let F := S.forest
  have hb : (F.profile b).carrier = (F.port b).terminal.closed := S.untouched b hbg
  obtain ⟨route⟩ := F.select_bridge D.critical a b hab hb
  have hQT : Disjoint (F.profile a).carrier (F.port b).guard.closed :=
    (F.guard_other b a (Ne.symm hab)).symm
  have hQt : Disjoint (F.profile a).carrier (F.port b).terminal.closed := by
    rw [← hb]
    exact F.disjoint a b hab
  have hgt : ∀ j c, c ∈ D.critical j → c ≠ (F.port b).terminal.lo j ∧ c ≠ (F.port b).terminal.hi j :=
    fun j c hc => rectangle_bounds_generic (F.profile b) (F.port b).terminal hb j c (S.generic b j c hc)
  obtain ⟨δ₁, hδ₁, hrealize⟩ := route.realize_ported_profile_generic (F.port a) (F.port b).terminal
    (F.port b).guard (F.port b).axis Set.subset_union_left Set.Subset.rfl
    (interior_mono (F.port b).collar_in_terminal) (F.port b).past_face hQT hQt (F.simple a)
    (S.generic a) hgt
  obtain ⟨δ₂, hδ₂, htrace⟩ := route.new_traces_disjoint_old
    (Leaf.rect_compact _).isClosed (Leaf.rect_compact _).isClosed (F.bridgeObstacles_closed a b)
    (fun x hx => (hx _).2.trans_lt (F.port a).past_face)
    (fun x hx => (hx _).2.trans_lt (F.port b).past_face)
    (S.guard_critical a) (S.guard_critical b)
  let ε := min δ₁ δ₂
  have hε : 0 < ε := lt_min hδ₁ hδ₂
  obtain ⟨p, hp, hs, hg, ⟨H, him⟩, ⟨tube⟩, port, ht, hj, hE, hguard⟩ :=
    hrealize ε hε (min_le_left _ _)
  let added := Rectilinear.tubeCarrier ε hε route.x route.vertices
  have haddO : Disjoint added (F.bridgeObstacles a b) := by
    apply Set.disjoint_left.mpr
    intro x hx hO
    apply tube.contained ?_ hO
    rwa [tube.carrier]
  let P : MergePatch F a b := {
    profile := p
    added := added
    added_compact := Rectilinear.tubeCarrier_compact ε hε route.x route.vertices
    carrier := by rw [hb]; exact hp
    ambient := H
    image := him
    port := port
    terminal := ht
    axis := hj
    guard_subset := fun x hx => interior_subset (hguard hx)
    added_obstacle := by
      intro k
      apply haddO.mono_right
      intro x hx
      exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩))
    added_other := by
      intro c hca hcb
      apply haddO.mono_right
      intro x hx
      exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, Or.inl hx⟩))
    added_guard := by
      intro c hca hcb
      apply haddO.mono_right
      intro x hx
      exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, Or.inr hx⟩)) }
  refine ⟨P, hg, ?_⟩
  intro j c hc i
  exact (htrace ε hε (min_le_right _ _) j c hc).mono_right
    (fun z hz => F.bridge_profile_subset a b hb i hz)

#print axioms exists_merge_patch

end Conj1.LetterA.Forest.AttachmentState

end
