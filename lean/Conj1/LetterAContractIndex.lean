import Conj1.LetterAForestAttachment

/-! Actual finite index contraction. Only the absorbed index is deleted;
its ownership and label are transferred to the retained source. -/
noncomputable section
namespace Conj1.LetterA.Forest

variable {A : Type*}

def contractIndex (a b : A) (hab : a ≠ b) (i : A) : {c : A // c ≠ b} := by
  classical
  exact if h : i = b then ⟨a, hab⟩ else ⟨i, h⟩

theorem contractIndex_at_target (a b : A) (hab : a ≠ b) :
    contractIndex a b hab b = ⟨a, hab⟩ := by simp [contractIndex]

theorem contractIndex_at_other (a b : A) (hab : a ≠ b) (i : A) (hi : i ≠ b) :
    contractIndex a b hab i = ⟨i, hi⟩ := by simp [contractIndex, hi]

theorem contractIndex_eq_iff (a b : A) (hab : a ≠ b) (i : A) (c : {c : A // c ≠ b}) :
    contractIndex a b hab i = c ↔ i = c.val ∨ (i = b ∧ c.val = a) := by
  classical
  by_cases hi : i = b
  · subst i
    rw [contractIndex_at_target]
    constructor
    · intro h; exact Or.inr ⟨rfl, (congrArg Subtype.val h).symm⟩
    · rintro (hc | ⟨_, hc⟩)
      · exact (c.property hc.symm).elim
      · exact Subtype.ext hc.symm
  · rw [contractIndex_at_other a b hab i hi]
    constructor
    · intro h; exact Or.inl (congrArg Subtype.val h)
    · rintro (h | ⟨h, _⟩)
      · exact Subtype.ext h
      · exact (hi h).elim

theorem contractIndex_injective_off (a b : A) (hab : a ≠ b) :
    Set.InjOn (contractIndex a b hab) {i : A | i ≠ b} := by
  intro i hi j hj he
  rw [contractIndex_at_other a b hab i hi, contractIndex_at_other a b hab j hj] at he
  exact congrArg Subtype.val he

theorem contractIndex_surjective (a b : A) (hab : a ≠ b) :
    Function.Surjective (contractIndex a b hab) := by
  intro c
  exact ⟨c.val, contractIndex_at_other a b hab c.val c.property⟩

theorem contractIndex_label {L : Type*} (a b : A) (hab : a ≠ b)
    (label : A → L) (heq : label a = label b) (i : A) :
    label (contractIndex a b hab i).val = label i := by
  classical
  by_cases hi : i = b
  · subst i
    rw [contractIndex_at_target]
    exact heq
  · rw [contractIndex_at_other a b hab i hi]

theorem contractOwner_eq_iff {K : Type*} (a b : A) (hab : a ≠ b)
    (owner : K → Option A) (k : K) (c : {c : A // c ≠ b}) :
    (owner k).map (contractIndex a b hab) = some c ↔
      owner k = some c.val ∨ (c.val = a ∧ owner k = some b) := by
  cases ho : owner k with
  | none => simp
  | some i =>
    simp only [Option.map_some, Option.some.injEq]
    rw [contractIndex_eq_iff]
    constructor
    · rintro (h | ⟨hi, hc⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hc, hi⟩
    · rintro (h | ⟨hc, hi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hi, hc⟩

alias contractedOwner_eq_iff := contractOwner_eq_iff

theorem contractOwner_none_iff {K : Type*} (a b : A) (hab : a ≠ b)
    (owner : K → Option A) (k : K) :
    (owner k).map (contractIndex a b hab) = none ↔ owner k = none := by
  cases owner k <;> simp

theorem contractOwner_label {K L : Type*} (a b : A) (hab : a ≠ b)
    (owner : K → Option A) (label : A → L) (heq : label a = label b) (k : K) :
    ((owner k).map (contractIndex a b hab)).map (fun c => label c.val) = (owner k).map label := by
  cases ho : owner k with
  | none => rfl
  | some i =>
    simp only [Option.map_some]
    exact congrArg some (contractIndex_label a b hab label heq i)
theorem contract_card [Fintype A] [DecidableEq A] (b : A) :
    Fintype.card {c : A // c ≠ b} = Fintype.card A - 1 := by
  classical
  have hh : Fintype.card {c : A // c ≠ b} = (Finset.univ.erase b).card := by
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using
      Fintype.card_coe (Finset.univ.erase b)
  rw [hh, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]

theorem contract_card_lt [Fintype A] [DecidableEq A] (b : A) :
    Fintype.card {c : A // c ≠ b} < Fintype.card A := by
  rw [contract_card]
  exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨b⟩) (by decide)

#print axioms contractIndex_eq_iff
#print axioms contractOwner_eq_iff
#print axioms contract_card
end Conj1.LetterA.Forest
end


