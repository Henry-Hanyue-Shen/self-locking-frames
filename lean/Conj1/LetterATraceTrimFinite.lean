import Conj1.LetterATraceTrimExact

/-! Compatible finite tip deletions. The intermediate profiles are actual
finite-rectangle profiles; disjoint fixed windows preserve every earlier edit
and provide the original local geometry for every later edit. -/

noncomputable section

namespace Conj1.LetterA.Forest

def TipInnerWindow {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}
    (Z : LeafTipZone q I J) : Set PlanePoint :=
  {p | |p I.axis - I.level| < Z.depth / 4 ∧
    J.lo - Z.margin / 4 < p (Trace.other I.axis) ∧
    p (Trace.other I.axis) < J.hi + Z.margin / 4}

theorem tipInnerWindow_subset {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}
    (Z : LeafTipZone q I J) : TipInnerWindow Z ⊆ Z.window.closed := by
  intro p hp k
  obtain ⟨hn, hl, hu⟩ := hp
  obtain ⟨hnl, hnu⟩ := abs_lt.mp hn
  rcases Trace.eq_fixed_or_other I.axis k with hk | hk
  · subst k
    simp only [LeafTipZone.window, if_pos rfl, ite_true]
    constructor <;> linarith [Z.depth_pos]
  · subst k
    simp only [LeafTipZone.window, if_neg (Trace.other_ne I.axis)]
    constructor <;> linarith [Z.margin_pos]

theorem finite_tip_trimming {A : Type*} [Fintype A] (q : Profile)
    (hsimple : IsSimpleProfile q) (I : A → ObstacleInterval)
    (J : ∀ i, ContactInterval (I i)) (Z : ∀ i, LeafTipZone q (I i) (J i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Z i).window.closed (Z j).window.closed) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ δ →
      ∃ q' : Profile, IsSimpleProfile q' ∧ q'.carrier ⊆ q.carrier ∧
        (∀ p, (∀ i, p ∉ (Z i).window.closed) → (p ∈ q'.carrier ↔ p ∈ q.carrier)) ∧
        (∀ i p, p ∈ TipInnerWindow (Z i) →
          (p ∈ q'.carrier ↔ (I i).level + h ≤ p (I i).axis ∧
            (J i).lo ≤ p (Trace.other (I i).axis) ∧ p (Trace.other (I i).axis) ≤ (J i).hi)) := by
  classical
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound
    (fun i => (Z i).depth / 16) (fun i => by linarith [(Z i).depth_pos])
  refine ⟨δ, hδ, ?_⟩
  intro h hpos hbound
  have hdepth i : h < (Z i).depth / 8 := by
    have hm := hbound.trans (hmin i)
    linarith [(Z i).depth_pos]
  have build : ∀ s : Finset A, ∃ q' : Profile,
      IsSimpleProfile q' ∧ q'.carrier ⊆ q.carrier ∧
      (∀ p, (∀ i ∈ s, p ∉ (Z i).window.closed) → (p ∈ q'.carrier ↔ p ∈ q.carrier)) ∧
      (∀ i ∈ s, ∀ p ∈ TipInnerWindow (Z i),
        p ∈ q'.carrier ↔ (I i).level + h ≤ p (I i).axis ∧
          (J i).lo ≤ p (Trace.other (I i).axis) ∧ p (Trace.other (I i).axis) ≤ (J i).hi) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨q, hsimple, Set.Subset.rfl, fun _ _ => Iff.rfl, by simp⟩
    | @insert i s his ih =>
      obtain ⟨r, hrsimple, hrsub, hsame, hlocal⟩ := ih
      have hiSame : ∀ p ∈ (Z i).window.closed, p ∈ r.carrier ↔ p ∈ q.carrier := by
        intro p hp
        apply hsame p
        intro j hj hpj
        have hij : i ≠ j := fun heq => his (heq.symm ▸ hj)
        exact Set.disjoint_left.mp (hdisj i j hij) hp hpj
      let W := (Z i).transfer_window r hiSame
      have hW : W.window.closed ⊆ (Z i).window.closed :=
        (Z i).transfer_window_subset r hiSame
      have hwdepth : h < W.depth / 4 := by
        change h < ((Z i).depth / 2) / 4
        linarith [hdepth i]
      let r' := W.exactTrimmedProfile h hpos hwdepth
      have hr' : IsSimpleProfile r' := W.exactTrimmedProfile_simple hrsimple h hpos hwdepth
      have hunchanged (p : PlanePoint) (hp : p ∉ (Z i).window.closed) :
          p ∈ r'.carrier ↔ p ∈ r.carrier :=
        W.exactTrimmedProfile_unchanged h hpos hwdepth
          (fun hwp => hp (hW (interior_subset hwp)))
      refine ⟨r', hr', (W.exactTrimmedProfile_subset h hpos hwdepth).trans hrsub, ?_, ?_⟩
      · intro p hp
        exact (hunchanged p (hp i (Finset.mem_insert_self _ _))).trans
          (hsame p (fun j hj => hp j (Finset.mem_insert_of_mem hj)))
      · intro j hj p hp
        rcases Finset.mem_insert.mp hj with hji | hj
        · subst j
          obtain ⟨hn, hl, hu⟩ := hp
          apply W.exactTrimmedProfile_local h hpos hwdepth p
          · change |p (I i).axis - (I i).level| < ((Z i).depth / 2) / 2
            linarith
          · change (J i).lo - ((Z i).margin / 2) / 2 < p (Trace.other (I i).axis)
            linarith
          · change p (Trace.other (I i).axis) < (J i).hi + ((Z i).margin / 2) / 2
            linarith
        · have hji : j ≠ i := fun heq => his (heq ▸ hj)
          have hnot : p ∉ (Z i).window.closed :=
            Set.disjoint_left.mp (hdisj j i hji) (tipInnerWindow_subset (Z j) hp)
          exact (hunchanged p hnot).trans (hlocal j hj p hp)
  obtain ⟨q', hsimple', hsub, hsame, hlocal⟩ := build Finset.univ
  exact ⟨q', hsimple', hsub, fun p hp => hsame p (fun i _ => hp i),
    fun i p hp => hlocal i (Finset.mem_univ _) p hp⟩

/-- A single positive shortening bound for every vertex profile. The tip
index type is allowed to depend on the vertex, so vertices with no incoming
contacts are included directly. -/
theorem finite_family_tip_trimming {V : Type*} [Fintype V]
    (A : V → Type*) [∀ v, Fintype (A v)]
    (q : V → Profile) (hsimple : ∀ v, IsSimpleProfile (q v))
    (I : ∀ v, A v → ObstacleInterval)
    (J : ∀ v i, ContactInterval (I v i))
    (Z : ∀ v i, LeafTipZone (q v) (I v i) (J v i))
    (hdisj : ∀ v i j, i ≠ j → Disjoint (Z v i).window.closed (Z v j).window.closed) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ δ →
      ∃ q' : V → Profile, (∀ v, IsSimpleProfile (q' v)) ∧
        (∀ v, (q' v).carrier ⊆ (q v).carrier) ∧
        (∀ v p, (∀ i, p ∉ (Z v i).window.closed) →
          (p ∈ (q' v).carrier ↔ p ∈ (q v).carrier)) ∧
        (∀ v i p, p ∈ TipInnerWindow (Z v i) →
          (p ∈ (q' v).carrier ↔ (I v i).level + h ≤ p (I v i).axis ∧
            (J v i).lo ≤ p (Trace.other (I v i).axis) ∧
            p (Trace.other (I v i).axis) ≤ (J v i).hi)) := by
  have hex v := finite_tip_trimming (q v) (hsimple v) (I v) (J v) (Z v) (hdisj v)
  choose d hd htrim using hex
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  refine ⟨δ, hδ, ?_⟩
  intro h hpos hbound
  have hresult v := htrim v h hpos (hbound.trans (hmin v))
  choose q' hq' using hresult
  exact ⟨q', fun v => (hq' v).1, fun v => (hq' v).2.1,
    fun v => (hq' v).2.2.1, fun v => (hq' v).2.2.2⟩

#print axioms finite_tip_trimming
#print axioms finite_family_tip_trimming

end Conj1.LetterA.Forest

end
