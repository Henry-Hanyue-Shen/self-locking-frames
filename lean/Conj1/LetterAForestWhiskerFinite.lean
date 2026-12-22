import Conj1.LetterAForestWhiskerProfiles
import Conj1.LetterAIntervalsAttachmentZones

/- -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem finite_whisker_envelope {A : Type*} [Fintype A]
    (q : Profile) (I : A → ObstacleInterval) (J : ∀ a, ContactInterval (I a))
    (Z : ∀ a, LeafTipZone q (I a) (J a))
    (hc : ∀ a, q.carrier ∩ (I a).carrier = (J a).carrier)
    (hII : ∀ a b, a ≠ b → Disjoint (I a).carrier (I b).carrier)
    (hWW : ∀ a b, a ≠ b → Disjoint (Z a).window.closed (Z b).window.closed)
    (hWI : ∀ a b, a ≠ b → Disjoint (Z a).window.closed (I b).carrier)
    {U : Set PlanePoint} (hU : IsOpen U) (hqU : q.carrier ⊆ U)
    (hIU : ∀ a, (I a).carrier ⊆ U) :
    ∃ (p : Profile) (h : PlanePoint ≃ₜ PlanePoint),
      h '' q.carrier = p.carrier ∧
      q.carrier ∪ (⋃ a, (I a).carrier) ⊆ p.carrier ∧ p.carrier ⊆ U := by
  classical
  have work (s : Finset A) :
      ∃ (p : Profile) (h : PlanePoint ≃ₜ PlanePoint),
        h '' q.carrier = p.carrier ∧ q.carrier ⊆ p.carrier ∧
        (∀ a ∈ s, (I a).carrier ⊆ p.carrier) ∧ p.carrier ⊆ U ∧
        (∀ a ∉ s, ∀ x ∈ (Z a).window.closed, x ∈ p.carrier ↔ x ∈ q.carrier) ∧
        (∀ a ∉ s, p.carrier ∩ (I a).carrier = (J a).carrier) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨q, Homeomorph.refl _, ?_, Set.Subset.rfl, ?_, hqU, ?_, ?_⟩
      · exact Set.image_id _
      · simp
      · intro a ha x hx
        rfl
      · intro a ha
        exact hc a
    | @insert a s ha ih =>
      obtain ⟨p, h, him, hqp, hsp, hpU, hw, hi⟩ := ih
      let za := (Z a).onWindow p (hw a ha)
      let B : Set PlanePoint := Uᶜ ∪ ⋃ b : {b : A // b ≠ a},
        ((Z b.val).window.closed ∪ (I b.val).carrier)
      have hB : IsClosed B := hU.isClosed_compl.union
        (isCompact_iUnion (fun b : {b : A // b ≠ a} => (Leaf.rect_compact (Z b.val).window).union
          (closedBox_compact (I b.val).box))).isClosed
      have hcore : Disjoint za.core.closed B := by
        apply Set.disjoint_left.mpr
        intro x hx hxb
        rcases hxb with hu | hb
        · exact hu (hpU (za.core_subset hx))
        · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hb
          have hxa := (Z a).onWindow_core_subset p (hw a ha) hx
          rcases hb with hb | hb
          · exact Set.disjoint_left.mp (hWW a b.val (Ne.symm b.property)) hxa hb
          · exact Set.disjoint_left.mp (hWI a b.val (Ne.symm b.property)) hxa hb
      have hIB : Disjoint (I a).carrier B := by
        apply Set.disjoint_left.mpr
        intro x hx hxb
        rcases hxb with hu | hb
        · exact hu (hIU a hx)
        · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hb
          rcases hb with hb | hb
          · exact Set.disjoint_left.mp (hWI b.val a b.property) hb hx
          · exact Set.disjoint_left.mp (hII a b.val (Ne.symm b.property)) hx hb
      obtain ⟨δ, hδ, hext⟩ := za.exists_whisker_profile (hi a ha) B hB hcore hIB
      obtain ⟨p', g, hgp, hp', hfix, hsB⟩ := hext δ hδ le_rfl
      have hpp' : p.carrier ⊆ p'.carrier := by rw [hp']; exact Set.subset_union_left
      refine ⟨p', h.trans g, ?_, hqp.trans hpp', ?_, ?_, ?_, ?_⟩
      · change (fun x => g (h x)) '' q.carrier = p'.carrier
        rw [← Set.image_image, him, hgp]
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · rw [hp']
          exact Set.Subset.trans ((I b).subset_enlargement δ hδ)
            Set.subset_union_right
        · exact (hsp b hb).trans hpp'
      · rw [hp']
        intro x hx
        rcases hx with hx | hx
        · exact hpU hx
        · by_contra hxu
          exact Set.disjoint_left.mp hsB hx (Or.inl hxu)
      · intro b hb x hx
        have hba : b ≠ a := fun he => hb (Finset.mem_insert.mpr (Or.inl he))
        have hbs : b ∉ s := fun hm => hb (Finset.mem_insert.mpr (Or.inr hm))
        have hxB : x ∈ B := Or.inr (Set.mem_iUnion.mpr ⟨⟨b, hba⟩, Or.inl hx⟩)
        rw [hp']
        change (x ∈ p.carrier ∨ x ∈ ((I a).box.enlarge δ hδ).closed) ↔ x ∈ q.carrier
        have hn : x ∉ ((I a).box.enlarge δ hδ).closed :=
          fun hh => Set.disjoint_left.mp hsB hh hxB
        simp only [hn, or_false]
        exact hw b hbs x hx
      · intro b hb
        have hba : b ≠ a := fun he => hb (Finset.mem_insert.mpr (Or.inl he))
        have hbs : b ∉ s := fun hm => hb (Finset.mem_insert.mpr (Or.inr hm))
        rw [hp']
        ext x
        have hn : x ∈ (I b).carrier → x ∉ ((I a).box.enlarge δ hδ).closed := by
          intro hxb hxa
          exact Set.disjoint_left.mp hsB hxa
            (Or.inr (Set.mem_iUnion.mpr ⟨⟨b, hba⟩, Or.inr hxb⟩))
        have he := Set.ext_iff.mp (hi b hbs) x
        simp only [Set.mem_inter_iff, Set.mem_union] at he ⊢
        constructor
        · rintro ⟨hp | hs, hxb⟩
          · exact he.mp ⟨hp, hxb⟩
          · exact False.elim (hn hxb hs)
        · intro hj
          obtain ⟨hp, hxb⟩ := he.mpr hj
          exact ⟨Or.inl hp, hxb⟩
  obtain ⟨p, h, him, hqp, hIp, hpU, _⟩ := work Finset.univ
  refine ⟨p, h, him, ?_, hpU⟩
  intro x hx
  rcases hx with hx | hx
  · exact hqp hx
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact hIp a (Finset.mem_univ a) ha

#print axioms finite_whisker_envelope

/-- The separated windows needed by the iteration are constructed from the
actual finite disjoint obstacle family. No window-separation hypothesis is
required in this public neighborhood theorem. -/
theorem exists_whisker_envelope {A : Type*} [Fintype A]
    (q : Profile) (I : A → ObstacleInterval) (J : ∀ a, ContactInterval (I a))
    (Z : ∀ a, LeafTipZone q (I a) (J a))
    (hc : ∀ a, q.carrier ∩ (I a).carrier = (J a).carrier)
    (hII : ∀ a b, a ≠ b → Disjoint (I a).carrier (I b).carrier)
    {U : Set PlanePoint} (hU : IsOpen U) (hqU : q.carrier ⊆ U)
    (hIU : ∀ a, (I a).carrier ⊆ U) :
    ∃ (p : Profile) (h : PlanePoint ≃ₜ PlanePoint),
      h '' q.carrier = p.carrier ∧
      q.carrier ∪ (⋃ a, (I a).carrier) ⊆ p.carrier ∧ p.carrier ⊆ U := by
  obtain ⟨δ, hδ, hwin⟩ := finite_leaf_tip_windows I J id Function.injective_id
    (fun _ => q) Z hII (fun _ => Set.univ) (fun _ => isOpen_univ)
    (fun _ => Set.subset_univ _)
  obtain ⟨_, hWW, hWI⟩ := hwin δ hδ le_rfl
  exact finite_whisker_envelope q I J (fun a => (Z a).shrink δ hδ) hc hII hWW hWI
    hU hqU hIU

#print axioms exists_whisker_envelope

end Conj1.LetterA.Forest

end
