import Mathlib
import Conj1.GlueGateLayoutEnumeration

/- -/

namespace Conj1
namespace GlueGateLayout
namespace OccurrenceOrder

noncomputable section

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

def tagged (ys : List A) (slots : A → List B) : List (A × B) :=
  ys.flatMap (fun y => (slots y).map (fun x => (y, x)))

@[simp] theorem mem_tagged (ys : List A) (slots : A → List B) (y : A) (x : B) :
    (y, x) ∈ tagged ys slots ↔ y ∈ ys ∧ x ∈ slots y := by
  simp [tagged]

theorem tagged_nodup (ys : List A) (slots : A → List B) (hy : ys.Nodup)
    (hs : ∀ y ∈ ys, (slots y).Nodup) : (tagged ys slots).Nodup := by
  induction ys with
  | nil => simp [tagged]
  | cons y ys ih =>
    obtain ⟨hyn, hys⟩ := List.nodup_cons.mp hy
    change ((slots y).map (fun x => (y,x)) ++ tagged ys slots).Nodup
    apply List.nodup_append.mpr
    refine ⟨nodup_map_of_injective (fun x => (y,x))
      (fun _ _ h => (Prod.mk.inj h).2) _ (hs y (by simp)),
      ih hys (fun z hz => hs z (by simp [hz])), ?_⟩
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    subst b
    exact hyn ((mem_tagged ys slots y x).mp hb).1

variable [BEq A] [LawfulBEq A] [BEq B] [LawfulBEq B]

theorem idxOf_cons_ne (a b : A) (ys : List A) (h : a ≠ b) :
    (a :: ys).idxOf b = ys.idxOf b + 1 := by
  simp only [List.idxOf_cons, cond_eq_ite, beq_iff_eq, if_neg h]

theorem tagged_idxOf_lt_iff (ys : List A) (slots : A → List B)
    (hys : ys.Nodup) (y z : A) (x w : B)
    (hy : y ∈ ys) (hz : z ∈ ys) (hx : x ∈ slots y) (hw : w ∈ slots z) :
    (tagged ys slots).idxOf (y,x) < (tagged ys slots).idxOf (z,w) ↔
      ys.idxOf y < ys.idxOf z ∨
        (y = z ∧ (slots y).idxOf x < (slots z).idxOf w) := by
  induction ys with
  | nil => simp at hy
  | cons a ys ih =>
    obtain ⟨han, hnd⟩ := List.nodup_cons.mp hys
    have hm (b : A) (v : B) :
        (b,v) ∈ (slots a).map (fun q => (a,q)) ↔ a = b ∧ v ∈ slots a := by
      simp [eq_comm, and_comm]
    change ((_ ++ tagged ys slots).idxOf (y,x) <
      (_ ++ tagged ys slots).idxOf (z,w)) ↔ _
    by_cases hay : a = y
    · subst y
      have hax : (a,x) ∈ (slots a).map (fun q => (a,q)) :=
        (hm a x).mpr ⟨rfl,hx⟩
      by_cases haz : a = z
      · subst z
        rw [List.idxOf_append, if_pos hax, List.idxOf_append,
          if_pos ((hm a w).mpr ⟨rfl,hw⟩)]
        rw [idxOf_map_of_injective (fun q => (a,q))
          (fun _ _ h => (Prod.mk.inj h).2),
          idxOf_map_of_injective (fun q => (a,q))
          (fun _ _ h => (Prod.mk.inj h).2)]
        simp
      · have hzw : (z,w) ∉ (slots a).map (fun q => (a,q)) :=
          fun h => haz ((hm z w).mp h).1
        rw [List.idxOf_append, if_pos hax, List.idxOf_append, if_neg hzw]
        have hlt := List.idxOf_lt_length_of_mem hax
        rw [idxOf_cons_ne a z ys haz]
        simp only [List.idxOf_cons_self]
        omega
    · have hy' : y ∈ ys := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
      have hyx : (y,x) ∉ (slots a).map (fun q => (a,q)) :=
        fun h => hay ((hm y x).mp h).1
      by_cases haz : a = z
      · subst z
        have haw : (a,w) ∈ (slots a).map (fun q => (a,q)) :=
          (hm a w).mpr ⟨rfl,hw⟩
        rw [List.idxOf_append, if_neg hyx, List.idxOf_append, if_pos haw]
        have hlt := List.idxOf_lt_length_of_mem haw
        rw [idxOf_cons_ne a y ys hay]
        simp only [List.idxOf_cons_self]
        have hya : y ≠ a := Ne.symm hay
        simp only [hya, false_and, or_false]
        omega
      · have hz' : z ∈ ys := (List.mem_cons.mp hz).resolve_left (Ne.symm haz)
        have hzw : (z,w) ∉ (slots a).map (fun q => (a,q)) :=
          fun h => haz ((hm z w).mp h).1
        rw [List.idxOf_append, if_neg hyx, List.idxOf_append, if_neg hzw,
          idxOf_cons_ne a y ys hay, idxOf_cons_ne a z ys haz]
        simpa only [Nat.add_lt_add_iff_left, Nat.add_lt_add_iff_right] using
          ih hnd hy' hz'

theorem idxOf_reverse_sum (ys : List A) (hys : ys.Nodup) (y : A) (hy : y ∈ ys) :
    ys.reverse.idxOf y + ys.idxOf y + 1 = ys.length := by
  induction ys with
  | nil => simp at hy
  | cons a ys ih =>
    obtain ⟨han, hnd⟩ := List.nodup_cons.mp hys
    by_cases ha : a = y
    · subst y
      have hna : a ∉ ys.reverse := by simpa using han
      simp [List.reverse_cons, List.idxOf_append, hna]
    · have hy' : y ∈ ys := (List.mem_cons.mp hy).resolve_left (Ne.symm ha)
      have hyr : y ∈ ys.reverse := List.mem_reverse.mpr hy'
      rw [List.reverse_cons, List.idxOf_append, if_pos hyr, idxOf_cons_ne a y ys ha]
      have hi := ih hnd hy'
      simp only [List.length_cons]
      omega

theorem idxOf_reverse_lt_iff (ys : List A) (hys : ys.Nodup)
    (a b : A) (ha : a ∈ ys) (hb : b ∈ ys) :
    ys.reverse.idxOf a < ys.reverse.idxOf b ↔ ys.idxOf b < ys.idxOf a := by
  have h1 := idxOf_reverse_sum ys hys a ha
  have h2 := idxOf_reverse_sum ys hys b hb
  omega

#print axioms tagged_nodup
#print axioms tagged_idxOf_lt_iff
#print axioms idxOf_reverse_lt_iff

end
end OccurrenceOrder
end GlueGateLayout
end Conj1
