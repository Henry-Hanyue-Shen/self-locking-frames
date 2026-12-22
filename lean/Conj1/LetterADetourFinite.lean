import Conj1.LetterADetourRadial

/-! Finite composition of supported radial detours. -/

noncomputable section

namespace Conj1.LetterA.Detour

theorem plane_rank_gt_one : 1 < Module.rank ℝ PlanePoint := by
  simp [PlanePoint, rank_fin_fun]

theorem finite_points_complement_pathConnected {I : Type*} [Finite I]
    (c : I → PlanePoint) : IsPathConnected (Set.range c)ᶜ := by
  exact (Set.finite_range c).countable.isPathConnected_compl_of_one_lt_rank plane_rank_gt_one

/-- A finite set of obstacles can be removed from a path by composing its
local push-outs. The initial path only has to avoid their finitely many centers.
The surrounding supports are disjoint, and the endpoints lie outside them. -/
theorem joinedIn_complement_of_localPush {I : Type*} [Fintype I]
    (K U : I → Set PlanePoint) (P : ∀ i, LocalPush (K i) (U i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (x y : PlanePoint) (hx : ∀ i, x ∉ U i) (hy : ∀ i, y ∉ U i) :
    JoinedIn (⋃ i, K i)ᶜ x y := by
  classical
  let F : Finset I → Set PlanePoint := fun is =>
    {z | z ∉ Set.range (fun i => (P i).center) ∧ ∀ i ∈ is, z ∉ K i}
  have hxC : x ∉ Set.range (fun i => (P i).center) := by
    rintro ⟨i, hi⟩
    exact hx i (hi ▸ (P i).subset (P i).center_mem)
  have hyC : y ∉ Set.range (fun i => (P i).center) := by
    rintro ⟨i, hi⟩
    exact hy i (hi ▸ (P i).subset (P i).center_mem)
  have hind : ∀ is : Finset I, JoinedIn (F is) x y := by
    intro is
    induction is using Finset.induction_on with
    | empty =>
        have hp := (finite_points_complement_pathConnected (fun i => (P i).center)).joinedIn
          x hxC y hyC
        exact hp.mono (fun z hz => ⟨hz, by simp⟩)
    | @insert i is hni ih =>
        have hsource : F is ⊆ ({(P i).center}ᶜ : Set PlanePoint) := by
          intro z hz he
          apply hz.1
          exact ⟨i, (Set.mem_singleton_iff.mp he).symm⟩
        have hp := ih.map_continuousOn ((P i).continuous.mono hsource)
        have hmaps : (P i).map '' F is ⊆ F (insert i is) := by
          rintro z ⟨w, hw, rfl⟩
          have hwc : ∀ j, w ≠ (P j).center := by
            intro j he
            exact hw.1 ⟨j, he.symm⟩
          have hmove : (P i).map w = w ∨ (P i).map w ∈ U i := by
            by_cases hwu : w ∈ U i
            · exact Or.inr ((P i).mapsWithin w (hwc i) hwu)
            · exact Or.inl ((P i).fixed w hwu)
          constructor
          · rintro ⟨j, hj⟩
            by_cases hji : j = i
            · subst j
              exact (P i).avoids w (hwc i) (hj ▸ (P i).center_mem)
            · rcases hmove with he | hu
              · exact hwc j (he.symm.trans hj.symm)
              · exact Set.disjoint_left.mp (hdisj i j (fun he => hji he.symm)) hu
                  (hj ▸ (P j).subset (P j).center_mem)
          · intro j hj hzk
            rcases Finset.mem_insert.mp hj with hji | hj
            · subst j
              exact (P i).avoids w (hwc i) hzk
            · have hji : i ≠ j := fun he => hni (he.symm ▸ hj)
              rcases hmove with he | hu
              · exact hw.2 j hj (he ▸ hzk)
              · exact Set.disjoint_left.mp (hdisj i j hji) hu ((P j).subset hzk)
        have hp' := hp.mono hmaps
        simpa only [(P i).fixed x (hx i), (P i).fixed y (hy i)] using hp'
  apply (hind Finset.univ).mono
  intro z hz hzK
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzK
  exact hz.2 i (Finset.mem_univ i) hi

/-- Ambient disks in pairwise disjoint surrounding disks admit a connecting
path between any two points outside all surrounding disks. -/
theorem joinedIn_ambient_disks_complement {I : Type*} [Fintype I]
    (h : I → PlanePoint ≃ₜ PlanePoint) (r R : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hR : ∀ i, r i < R i)
    (hdisj : ∀ i j, i ≠ j → Disjoint (ambientBall (h i) (R i)) (ambientBall (h j) (R j)))
    (x y : PlanePoint) (hx : ∀ i, R i < ‖h i x‖) (hy : ∀ i, R i < ‖h i y‖) :
    JoinedIn (⋃ i, ambientBall (h i) (r i))ᶜ x y := by
  apply joinedIn_complement_of_localPush _ _
    (fun i => ambientLocalPush (h i) (r i) (R i) (hr i) (hR i)) hdisj x y
  · intro i
    exact not_le_of_gt (hx i)
  · intro i
    exact not_le_of_gt (hy i)

#print axioms plane_rank_gt_one
#print axioms finite_points_complement_pathConnected
#print axioms joinedIn_complement_of_localPush
#print axioms joinedIn_ambient_disks_complement

end Conj1.LetterA.Detour

end

