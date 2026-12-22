import Mathlib
import Conj1.GateWord

/- -/

namespace Conj1
namespace GlueGateLayout

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def missingLabels (l : List V) : List V :=
  (Finset.univ \ l.toFinset).toList

@[simp] theorem mem_missingLabels (l : List V) (v : V) :
    v ∈ missingLabels l ↔ v ∉ l := by
  simp [missingLabels]

theorem missingLabels_nodup (l : List V) : (missingLabels l).Nodup :=
  Finset.nodup_toList _

def completePrefix (l : List V) : List V := l ++ missingLabels l

theorem mem_completePrefix (l : List V) (v : V) : v ∈ completePrefix l := by
  by_cases hv : v ∈ l
  · exact List.mem_append_left _ hv
  · exact List.mem_append_right _ ((mem_missingLabels l v).mpr hv)

theorem completePrefix_nodup (l : List V) (hl : l.Nodup) : (completePrefix l).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨hl, missingLabels_nodup l, ?_⟩
  intro a ha b hb hab
  subst b
  exact (mem_missingLabels l a).mp hb ha

theorem completePrefix_toFinset (l : List V) :
    (completePrefix l).toFinset = Finset.univ := by
  ext v
  simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
  exact mem_completePrefix l v

theorem completePrefix_length (l : List V) (hl : l.Nodup) :
    (completePrefix l).length = Fintype.card V := by
  calc
    (completePrefix l).length = (completePrefix l).toFinset.card :=
      (List.toFinset_card_of_nodup (completePrefix_nodup l hl)).symm
    _ = Fintype.card V := by rw [completePrefix_toFinset]; exact Finset.card_univ

theorem completePrefix_idxOf (l : List V) {v : V} (hv : v ∈ l) :
    (completePrefix l).idxOf v = l.idxOf v := by
  rw [completePrefix, List.idxOf_append, if_pos hv]

def completeMembershipEquiv (l : List V) : V ≃ {v : V // v ∈ completePrefix l} where
  toFun v := ⟨v, mem_completePrefix l v⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

def completePrefixEquiv (l : List V) (hl : l.Nodup) : V ≃ Fin (Fintype.card V) :=
  ((completeMembershipEquiv l).trans
    (List.Nodup.getEquiv (completePrefix l) (completePrefix_nodup l hl)).symm).trans
      (finCongr (completePrefix_length l hl))

theorem completePrefixEquiv_val (l : List V) (hl : l.Nodup) (v : V) :
    (completePrefixEquiv l hl v).val = (completePrefix l).idxOf v := by
  change ((finCongr (completePrefix_length l hl))
    ((List.Nodup.getEquiv (completePrefix l) (completePrefix_nodup l hl)).symm
      (completeMembershipEquiv l v))).val = _
  rw [finCongr_apply_coe]
  rfl

theorem completePrefixEquiv_val_of_mem (l : List V) (hl : l.Nodup) (v : V) (hv : v ∈ l) :
    (completePrefixEquiv l hl v).val = l.idxOf v := by
  rw [completePrefixEquiv_val, completePrefix_idxOf l hv]

theorem completePrefixEquiv_prefix_lt (l : List V) (hl : l.Nodup) (v : V) (hv : v ∈ l) :
    (completePrefixEquiv l hl v).val < l.length := by
  rw [completePrefixEquiv_val_of_mem l hl v hv]
  exact List.idxOf_lt_length_of_mem hv

section InjectiveMap

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

theorem idxOf_map_of_injective [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]
    (f : A → B) (hf : Function.Injective f)
    (l : List A) (a : A) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    by_cases hb : b = a
    · subst b
      simp
    · have hfb : f b ≠ f a := fun h => hb (hf h)
      simp only [List.map_cons, List.idxOf_cons, cond_eq_ite, beq_iff_eq]
      rw [if_neg hfb, if_neg hb, ih]

theorem nodup_map_of_injective (f : A → B) (hf : Function.Injective f)
    (l : List A) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    apply List.nodup_cons.mpr
    refine ⟨?_, ih hl⟩
    intro hm
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    exact ha ((hf hba) ▸ hb)

theorem idxOf_subtype_val {p : A → Prop} (l : List {a // p a}) (a : {a // p a}) :
    (l.map Subtype.val).idxOf a.val = l.idxOf a :=
  idxOf_map_of_injective Subtype.val Subtype.val_injective l a

theorem completePrefixEquiv_map_val [Fintype B] [BEq A] [LawfulBEq A] (f : A → B)
    (hf : Function.Injective f) (l : List A) (hl : l.Nodup) (a : A) (ha : a ∈ l) :
    (completePrefixEquiv (l.map f) (nodup_map_of_injective f hf l hl) (f a)).val =
      l.idxOf a := by
  rw [completePrefixEquiv_val_of_mem _ _ _ (List.mem_map.mpr ⟨a, ha, rfl⟩)]
  exact idxOf_map_of_injective f hf l a

theorem completePrefixEquiv_subtype_val {p : V → Prop}
    (l : List {v // p v}) (hl : l.Nodup) (v : {v // p v}) (hv : v ∈ l) :
    (completePrefixEquiv (l.map Subtype.val)
      (nodup_map_of_injective Subtype.val Subtype.val_injective l hl) v.val).val =
        l.idxOf v :=
  completePrefixEquiv_map_val Subtype.val Subtype.val_injective l hl v hv

end InjectiveMap

section FreshAnchors

variable {A : Type*}

theorem nonAlternating_of_nodup {l : List A} (hl : l.Nodup) : NonAlternating l := by
  intro a b hab hs
  have hnd : [a, b, a, b].Nodup := hs.nodup hl
  have ha : a ∉ [b, a, b] := (List.nodup_cons.mp hnd).1
  exact ha (by simp)

/-- Each new label occurs once and is absent from the old boundary word.
No geometric object is created: these are additional abstract core anchors. -/
theorem freshPrefix_nonAlternating (fresh word : List A) (hf : fresh.Nodup)
    (hw : NonAlternating word) (hd : ∀ a ∈ fresh, a ∉ word) :
    NonAlternating (fresh ++ word) :=
  (nonAlternating_of_nodup hf).append_disjoint hw hd

theorem freshPrefix_cyclicNonAlternating (fresh word : List A) (hf : fresh.Nodup)
    (hw : CyclicNonAlternating word) (hd : ∀ a ∈ fresh, a ∉ word) :
    CyclicNonAlternating (fresh ++ word) :=
  cyclicNonAlternating_iff.mpr
    (freshPrefix_nonAlternating fresh word hf (cyclicNonAlternating_iff.mp hw) hd)

theorem missingLabels_prefix_nonAlternating (word : List V) (hw : NonAlternating word) :
    NonAlternating (missingLabels word ++ word) :=
  freshPrefix_nonAlternating _ _ (missingLabels_nodup word) hw
    (fun a ha => (mem_missingLabels word a).mp ha)

theorem missingLabels_prefix_cyclicNonAlternating (word : List V)
    (hw : CyclicNonAlternating word) :
    CyclicNonAlternating (missingLabels word ++ word) :=
  freshPrefix_cyclicNonAlternating _ _ (missingLabels_nodup word) hw
    (fun a ha => (mem_missingLabels word a).mp ha)

theorem mem_missingLabels_prefix (word : List V) (v : V) :
    v ∈ missingLabels word ++ word := by
  by_cases hv : v ∈ word
  · exact List.mem_append_right _ hv
  · exact List.mem_append_left _ ((mem_missingLabels word v).mpr hv)

end FreshAnchors

#print axioms completePrefixEquiv
#print axioms completePrefixEquiv_val_of_mem
#print axioms completePrefixEquiv_map_val
#print axioms completePrefixEquiv_subtype_val
#print axioms freshPrefix_nonAlternating
#print axioms missingLabels_prefix_cyclicNonAlternating

end
end GlueGateLayout
end Conj1
