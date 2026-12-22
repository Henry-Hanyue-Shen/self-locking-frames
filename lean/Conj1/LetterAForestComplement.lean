import Conj1.LetterAForestNeighbourhoods

/-! Complement path-connectivity of a literal finite disk forest with
controlled interval whiskers, including all unassigned obstacle intervals. -/

noncomputable section

namespace Conj1.LetterA.Forest

def ownedCarrier {L K : Type*} (q : L → Profile) (I : K → ObstacleInterval)
    (owner : K → Option L) (a : L) : Set PlanePoint :=
  (q a).carrier ∪ ⋃ k : {k : K // owner k = some a}, (I k.val).carrier

theorem mem_ownedCarrier {L K : Type*} (q : L → Profile) (I : K → ObstacleInterval)
    (owner : K → Option L) (a : L) (x : PlanePoint) :
    x ∈ ownedCarrier q I owner a ↔
      x ∈ (q a).carrier ∨ ∃ k, owner k = some a ∧ x ∈ (I k).carrier := by
  simp only [ownedCarrier, Set.mem_union, Set.mem_iUnion, Subtype.exists, exists_prop]

theorem ownedCarrier_compact {L K : Type*} [Fintype K]
    (q : L → Profile) (I : K → ObstacleInterval) (owner : K → Option L) (a : L) :
    IsCompact (ownedCarrier q I owner a) := by
  classical
  exact (BlockTwoNormalCycle.profileSet_compact (q a).rectangles).union
    (isCompact_iUnion (fun k : {k : K // owner k = some a} => closedBox_compact (I k.val).box))

theorem ownedCarrier_disjoint {L K : Type*}
    (q : L → Profile) (I : K → ObstacleInterval) (owner : K → Option L)
    (hqq : ∀ a b, a ≠ b → Disjoint (q a).carrier (q b).carrier)
    (hII : ∀ i k, i ≠ k → Disjoint (I i).carrier (I k).carrier)
    (hqI : ∀ a k, owner k ≠ some a → Disjoint (q a).carrier (I k).carrier)
    (a b : L) (hab : a ≠ b) : Disjoint (ownedCarrier q I owner a) (ownedCarrier q I owner b) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [mem_ownedCarrier] at hx hy
  rcases hx with hx | ⟨i, hi, hx⟩ <;> rcases hy with hy | ⟨k, hk, hy⟩
  · exact Set.disjoint_left.mp (hqq a b hab) hx hy
  · exact Set.disjoint_left.mp (hqI a k (by rw [hk]; exact fun he => hab (Option.some.inj he).symm)) hx hy
  · exact Set.disjoint_left.mp (hqI b i (by rw [hi]; exact fun he => hab (Option.some.inj he))) hy hx
  · have hik : i ≠ k := by
      intro he
      subst k
      exact hab (Option.some.inj (hi.symm.trans hk))
    exact Set.disjoint_left.mp (hII i k hik) hx hy

theorem ownedCarrier_disjoint_unowned {L K : Type*}
    (q : L → Profile) (I : K → ObstacleInterval) (owner : K → Option L)
    (hII : ∀ i k, i ≠ k → Disjoint (I i).carrier (I k).carrier)
    (hqI : ∀ a k, owner k ≠ some a → Disjoint (q a).carrier (I k).carrier)
    (a : L) (k : K) (hk : owner k = none) :
    Disjoint (ownedCarrier q I owner a) (I k).carrier := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rw [mem_ownedCarrier] at hx
  rcases hx with hx | ⟨i, hi, hx⟩
  · exact Set.disjoint_left.mp (hqI a k (by rw [hk]; simp)) hx hy
  · have hik : i ≠ k := by
      intro he
      subst k
      rw [hk] at hi
      cases hi
    exact Set.disjoint_left.mp (hII i k hik) hx hy

def forestComponent {L K : Type*} (q : L → Profile) (I : K → ObstacleInterval)
    (owner : K → Option L) : (L ⊕ {k : K // owner k = none}) → Set PlanePoint
  | .inl a => ownedCarrier q I owner a
  | .inr k => (I k.val).carrier

theorem forestComponent_union {L K : Type*} (q : L → Profile) (I : K → ObstacleInterval)
    (owner : K → Option L) :
    (⋃ c, forestComponent q I owner c) = (⋃ a, (q a).carrier) ∪ (⋃ k, (I k).carrier) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a | k, hx⟩ := Set.mem_iUnion.mp hx
    · rcases (mem_ownedCarrier q I owner a x).mp hx with hx | ⟨k, hk, hx⟩
      · exact Or.inl (Set.mem_iUnion.mpr ⟨a, hx⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨k.val, hx⟩)
  · rintro (hx | hx)
    · obtain ⟨a, hx⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨Sum.inl a, Or.inl hx⟩
    · obtain ⟨k, hx⟩ := Set.mem_iUnion.mp hx
      cases hk : owner k with
      | none => exact Set.mem_iUnion.mpr ⟨Sum.inr ⟨k, hk⟩, hx⟩
      | some a =>
        exact Set.mem_iUnion.mpr ⟨Sum.inl a,
          (mem_ownedCarrier q I owner a x).mpr (Or.inr ⟨k, hk, hx⟩)⟩

/- -/
theorem controlledForest_complement_pathConnected {L K : Type*} [Fintype L] [Fintype K]
    (q : L → Profile) (e : L → PlanePoint ≃ₜ PlanePoint)
    (he : ∀ a, (q a).carrier = Detour.ambientBall (e a) 1)
    (I : K → ObstacleInterval) (J : ∀ k, ContactInterval (I k)) (owner : K → Option L)
    (hqq : ∀ a b, a ≠ b → Disjoint (q a).carrier (q b).carrier)
    (hII : ∀ i k, i ≠ k → Disjoint (I i).carrier (I k).carrier)
    (hqI : ∀ a k, owner k ≠ some a → Disjoint (q a).carrier (I k).carrier)
    (hc : ∀ a k, owner k = some a → (q a).carrier ∩ (I k).carrier = (J k).carrier)
    (Z : ∀ a k, owner k = some a → LeafTipZone (q a) (I k) (J k)) :
    IsPathConnected ((⋃ a, (q a).carrier) ∪ (⋃ k, (I k).carrier))ᶜ := by
  classical
  rw [← forestComponent_union q I owner]
  apply disjoint_envelopes_complement_pathConnected (forestComponent q I owner)
  · intro c
    cases c with
    | inl a => exact ownedCarrier_compact q I owner a
    | inr k => exact closedBox_compact (I k.val).box
  · intro c d hcd
    cases c with
    | inl a =>
      cases d with
      | inl b => exact ownedCarrier_disjoint q I owner hqq hII hqI a b (fun heq => hcd (heq ▸ rfl))
      | inr k => exact ownedCarrier_disjoint_unowned q I owner hII hqI a k.val k.property
    | inr k =>
      cases d with
      | inl a => exact (ownedCarrier_disjoint_unowned q I owner hII hqI a k.val k.property).symm
      | inr j => exact hII k.val j.val (fun heq => hcd (congrArg Sum.inr (Subtype.ext heq)))
  · intro c
    cases c with
    | inl a =>
      exact whisker_envelopes (q a) (e a) (he a)
        (fun k : {k : K // owner k = some a} => I k.val)
        (fun k => J k.val) (fun k => Z a k.val k.property)
        (fun k => hc a k.val k.property)
        (fun i k hik => hII i.val k.val (fun heq => hik (Subtype.ext heq)))
    | inr k => exact closedBox_envelopes (I k.val).box

#print axioms controlledForest_complement_pathConnected

end Conj1.LetterA.Forest

end
