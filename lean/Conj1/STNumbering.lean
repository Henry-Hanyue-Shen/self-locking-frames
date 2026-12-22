import Mathlib
import Conj1.Graph

/-!
# Prescribed-edge st-numberings

Grow an ordered vertex list from the prescribed edge by inserting open ears.
Deletion connectivity supplies each ear directly, including its containment
in the original vertex set. No ear-decomposition existence is assumed.
-/

namespace Conj1
namespace STNumberingAux

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem walk_firstHit (G : SimpleGraph V) (S : Finset V)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hy : y ∈ S) :
    ∃ z ∈ S, ∃ q : G.Walk x z, q.IsPath ∧ q.support ⊆ p.support ∧
      ∀ w ∈ q.support, w ≠ z → w ∉ S := by
  classical
  by_cases hx : x ∈ S
  · refine ⟨x, hx, .nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
    · intro w hw
      have hwx : w = x := by simpa using hw
      subst w
      exact p.start_mem_support
    · intro w hw hne
      have hwx : w = x := by simpa using hw
      exact (hne hwx).elim
  · cases p with
    | nil => exact (hx hy).elim
    | @cons x u y h p =>
      obtain ⟨z, hz, q, hq, hsub, hint⟩ := walk_firstHit G S p hp.of_cons hy
      have hxnot : x ∉ q.support := by
        intro hxq
        exact ((SimpleGraph.Walk.cons_isPath_iff h p).mp hp).2 (hsub hxq)
      refine ⟨z, hz, .cons h q,
        (SimpleGraph.Walk.cons_isPath_iff h q).mpr ⟨hq, hxnot⟩, ?_, ?_⟩
      · intro w hw
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw ⊢
        exact hw.elim Or.inl (fun hw => Or.inr (hsub hw))
      · intro w hw hwz
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact hx
        · exact hint w hw hwz

private theorem walk_boundary (G : SimpleGraph V) (S : Finset V)
    {x y : V} (p : G.Walk x y) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ a ∈ S, ∃ b, b ∉ S ∧ G.Adj a b ∧ a ∈ p.support ∧ b ∈ p.support := by
  classical
  cases p with
  | nil => exact (hy hx).elim
  | @cons x u y h p =>
    by_cases hu : u ∈ S
    · obtain ⟨a, ha, b, hb, hab, hap, hbp⟩ := walk_boundary G S p hu hy
      exact ⟨a, ha, b, hb, hab, List.mem_cons_of_mem _ hap, List.mem_cons_of_mem _ hbp⟩
    · exact ⟨x, hx, u, hu, h, (SimpleGraph.Walk.cons h p).start_mem_support,
        List.mem_cons_of_mem _ p.start_mem_support⟩

/-- A proper old vertex set with at least two vertices admits a nontrivial open ear. -/
theorem exists_ear (G : SimpleGraph V) {B S : Finset V}
    (hB : IsTwoConnected G B) (hSB : S ⊂ B) (hS : 2 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ p : G.Walk a b, a ≠ b ∧ p.IsPath ∧
      2 ≤ p.length ∧ (∀ x ∈ p.support, x ∈ B) ∧
      (∀ x ∈ p.support, x ≠ a → x ≠ b → x ∉ S) := by
  classical
  have hsub : S ⊆ B := hSB.1
  have hout : ∃ z, z ∈ B ∧ z ∉ S := by
    by_contra hn
    push_neg at hn
    exact hSB.2 (fun {_} hz => hn _ hz)
  obtain ⟨z, hzB, hzS⟩ := hout
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨pB⟩ := hB.2.1 (⟨s, hsub hs⟩ : (B : Set V)) (⟨z, hzB⟩ : (B : Set V))
  let embedB := (SimpleGraph.Embedding.induce (G := G) (B : Set V)).toHom
  let qB : G.Walk s z := pB.map embedB
  have hqB : ∀ w ∈ qB.support, w ∈ B := by
    intro w hw
    change w ∈ (pB.map embedB).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨w', _, rfl⟩ := List.mem_map.mp hw
    exact w'.property
  obtain ⟨a, ha, x, hxS, hax, _, hxp⟩ := walk_boundary G S qB hs hzS
  have hxB : x ∈ B := hqB x hxp
  have hxa : x ≠ a := by rintro rfl; exact hxS ha
  obtain ⟨w, hwS, hwa⟩ := Finset.exists_mem_ne (s := S) (by omega) a
  let x' : ((B.erase a : Finset V) : Set V) := ⟨x, Finset.mem_erase.mpr ⟨hxa, hxB⟩⟩
  let w' : ((B.erase a : Finset V) : Set V) := ⟨w, Finset.mem_erase.mpr ⟨hwa, hsub hwS⟩⟩
  obtain ⟨pA, hpA⟩ := ((hB.erase_connected G a) x' w').exists_isPath
  let embedA := (SimpleGraph.Embedding.induce (G := G) ((B.erase a : Finset V) : Set V)).toHom
  let qA : G.Walk x w := pA.map embedA
  have hqA : qA.IsPath := SimpleGraph.Walk.map_isPath_of_injective Subtype.val_injective hpA
  have hqAmem : ∀ v ∈ qA.support, v ∈ B.erase a := by
    intro v hv
    change v ∈ (pA.map embedA).support at hv
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨v', _, rfl⟩ := List.mem_map.mp hv
    exact v'.property
  obtain ⟨b, hbS, q, hq, hpre, hint⟩ := walk_firstHit G S qA hqA hwS
  have haavoid : a ∉ q.support := by
    intro haq
    exact (Finset.mem_erase.mp (hqAmem a (hpre haq))).1 rfl
  have hba : b ≠ a := (Finset.mem_erase.mp (hqAmem b (hpre q.end_mem_support))).1
  have hxb : x ≠ b := by rintro rfl; exact hxS hbS
  have hqpos : 0 < q.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
    (SimpleGraph.Walk.not_nil_of_ne hxb)
  refine ⟨a, ha, b, hbS, .cons hax q, hba.symm,
    (SimpleGraph.Walk.cons_isPath_iff hax q).mpr ⟨hq, haavoid⟩, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_cons]; omega
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hsub ha
    · exact (Finset.mem_erase.mp (hqAmem v (hpre hv))).2
  · intro v hv hva hvb
    rcases List.mem_cons.mp hv with he | hv
    · exact (hva he).elim
    · exact hint v hv hvb

private theorem pair_total {a b : V} {l : List V}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    [a,b].Sublist l ∨ [b,a].Sublist l := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    by_cases hax : a = x
    · subst x
      have hbTail : b ∈ l := (List.mem_cons.mp hb).resolve_left hne.symm
      exact Or.inl ((List.singleton_sublist.mpr hbTail).cons_cons a)
    · have haTail : a ∈ l := (List.mem_cons.mp ha).resolve_left hax
      by_cases hbx : b = x
      · subst x
        exact Or.inr ((List.singleton_sublist.mpr haTail).cons_cons b)
      · have hbTail : b ∈ l := (List.mem_cons.mp hb).resolve_left hbx
        exact (ih haTail hbTail).elim
          (fun h => Or.inl (h.cons x)) (fun h => Or.inr (h.cons x))

private theorem split_pair {a b : V} {l : List V} (h : [a,b].Sublist l) :
    ∃ pre post, l = pre ++ a :: post ∧ b ∈ post := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    cases h with
    | cons _ h =>
      obtain ⟨pre, post, he, hb⟩ := ih h
      exact ⟨x :: pre, post, by simp [he], hb⟩
    | cons_cons _ h =>
      exact ⟨[], l, rfl, List.singleton_sublist.mp h⟩

private theorem walk_before {G : SimpleGraph V} {a b v : V} (p : G.Walk a b)
    (hv : v ∈ p.support) (hne : v ≠ a) :
    ∃ u, G.Adj u v ∧ [u,v].Sublist p.support := by
  cases p with
  | nil => exact (hne (by simpa using hv)).elim
  | @cons a c b hac q =>
    rcases List.mem_cons.mp hv with he | hv
    · exact (hne he).elim
    · by_cases hvc : v = c
      · subst v
        exact ⟨a, hac, (List.singleton_sublist.mpr q.start_mem_support).cons_cons a⟩
      · obtain ⟨u, huv, hpair⟩ := walk_before q hv hvc
        exact ⟨u, huv, hpair.cons a⟩

private theorem walk_after {G : SimpleGraph V} {a b v : V} (p : G.Walk a b)
    (hv : v ∈ p.support) (hne : v ≠ b) :
    ∃ u, G.Adj v u ∧ [v,u].Sublist p.support := by
  obtain ⟨u, huv, hpair⟩ := walk_before p.reverse (by simpa using hv) hne
  exact ⟨u, huv.symm, by simpa using hpair.reverse⟩

private theorem support_end {G : SimpleGraph V} {a b : V} (p : G.Walk a b) :
    ∃ m, p.support = m ++ [b] := by
  induction p with
  | nil => exact ⟨[], rfl⟩
  | @cons a c b h p ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨a :: m, by simp [SimpleGraph.Walk.support_cons, hm]⟩

private theorem support_middle {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hne : a ≠ b) : ∃ m, p.support = a :: (m ++ [b]) := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q =>
    obtain ⟨m, hm⟩ := support_end q
    exact ⟨m, congrArg (List.cons _) hm⟩

private theorem nodup_splice {u m v : List V} (huv : (u ++ v).Nodup)
    (hm : m.Nodup) (hd : ∀ x ∈ m, x ∉ u ++ v) : (u ++ m ++ v).Nodup := by
  obtain ⟨hu, hv, huv⟩ := List.nodup_append.mp huv
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨hu, hm, ?_⟩, hv, ?_⟩
  · intro x hx y hy he
    subst y
    exact hd x hy (List.mem_append_left _ hx)
  · intro x hx y hy he
    rcases List.mem_append.mp hx with hx | hx
    · exact huv x hx y hy he
    · subst y
      exact hd x hx (List.mem_append_right _ hy)

/-- Partial order data, without assuming first/last positions or a complete numbering. -/
structure PartialST (G : SimpleGraph V) (B : Finset V) (s t : V) (l : List V) : Prop where
  nodup : l.Nodup
  subset : ∀ v ∈ l, v ∈ B
  source_mem : s ∈ l
  sink_mem : t ∈ l
  earlier : ∀ v ∈ l, v ≠ s → ∃ u, G.Adj u v ∧ [u,v].Sublist l
  later : ∀ v ∈ l, v ≠ t → ∃ u, G.Adj v u ∧ [v,u].Sublist l

private theorem PartialST.insert_ear {G : SimpleGraph V} {B : Finset V}
    {s t a b : V} {l : List V} (hl : PartialST G B s t l)
    (hab : [a,b].Sublist l) (p : G.Walk a b) (hne : a ≠ b)
    (hp : p.IsPath) (hlen : 2 ≤ p.length) (hB : ∀ x ∈ p.support, x ∈ B)
    (hnew : ∀ x ∈ p.support, x ≠ a → x ≠ b → x ∉ l) :
    ∃ l', PartialST G B s t l' ∧ l.length < l'.length := by
  obtain ⟨pre, post, he, hb⟩ := split_pair hab
  obtain ⟨m, hm⟩ := support_middle p hne
  let u := pre ++ [a]
  have hlEq : l = u ++ post := by simpa [u, List.append_assoc] using he
  have hmSub : m.Sublist p.support := by
    rw [hm]
    exact (List.sublist_append_left m [b]).cons a
  have hmn : m.Nodup := hp.support_nodup.sublist hmSub
  have hmold : ∀ x ∈ m, x ∉ l := by
    intro x hx
    have hnd := hp.support_nodup
    rw [hm, List.nodup_cons, List.nodup_append] at hnd
    have hxa : x ≠ a := by
      intro heq
      subst x
      exact hnd.1 (List.mem_append_left _ hx)
    have hxb : x ≠ b := by
      exact hnd.2.2.2 x hx b (by simp)
    exact hnew x (hmSub.subset hx) hxa hxb
  let l' := u ++ m ++ post
  have hold : l.Sublist l' := by
    rw [hlEq]
    simpa [l'] using ((List.Sublist.refl u).append (List.nil_sublist m)).append
      (List.Sublist.refl post)
  have hear : p.support.Sublist l' := by
    rw [hm]
    have ha : [a].Sublist u := List.singleton_sublist.mpr (by simp [u])
    have hb' : [b].Sublist post := List.singleton_sublist.mpr hb
    simpa [l', List.append_assoc] using (ha.append (List.Sublist.refl m)).append hb'
  have hmem : ∀ x ∈ l', x ∈ l ∨ x ∈ m := by
    intro x hx
    simp only [l', List.mem_append] at hx
    rw [hlEq]
    rcases hx with (hx | hx) | hx
    · exact Or.inl (List.mem_append_left _ hx)
    · exact Or.inr hx
    · exact Or.inl (List.mem_append_right _ hx)
  have haold : a ∈ l := hab.subset (by simp)
  have hbold : b ∈ l := hab.subset (by simp)
  refine ⟨l', ?_, ?_⟩
  · refine ⟨nodup_splice (by simpa only [← hlEq] using hl.nodup) hmn
      (by simpa only [← hlEq] using hmold), ?_, hold.subset hl.source_mem,
      hold.subset hl.sink_mem, ?_, ?_⟩
    · intro x hx
      exact (hmem x hx).elim (hl.subset x) (fun hx => hB x (hmSub.subset hx))
    · intro x hx hxs
      rcases hmem x hx with hx | hx
      · obtain ⟨y, hy, ho⟩ := hl.earlier x hx hxs
        exact ⟨y, hy, ho.trans hold⟩
      · have hxa : x ≠ a := by
          intro heq
          exact hmold x hx (heq.symm ▸ haold)
        obtain ⟨y, hy, ho⟩ := walk_before p (hmSub.subset hx) hxa
        exact ⟨y, hy, ho.trans hear⟩
    · intro x hx hxt
      rcases hmem x hx with hx | hx
      · obtain ⟨y, hy, ho⟩ := hl.later x hx hxt
        exact ⟨y, hy, ho.trans hold⟩
      · have hxb : x ≠ b := by
          intro heq
          exact hmold x hx (heq.symm ▸ hbold)
        obtain ⟨y, hy, ho⟩ := walk_after p (hmSub.subset hx) hxb
        exact ⟨y, hy, ho.trans hear⟩
  · have hcount := congrArg List.length hm
    simp only [SimpleGraph.Walk.length_support, List.length_cons,
      List.length_append, List.length_nil] at hcount
    simp only [l', hlEq, List.length_append]
    omega

private theorem PartialST.length_le {G : SimpleGraph V} {B : Finset V}
    {s t : V} {l : List V} (hl : PartialST G B s t l) : l.length ≤ B.card := by
  rw [← List.toFinset_card_of_nodup hl.nodup]
  exact Finset.card_le_card (fun _ hx => hl.subset _ (List.mem_toFinset.mp hx))

private theorem PartialST.grow {G : SimpleGraph V} {B : Finset V}
    {s t : V} (hB : IsTwoConnected G B) (hst : s ≠ t)
    {l : List V} (hl : PartialST G B s t l)
    (hmiss : ¬ ∀ x ∈ B, x ∈ l) :
    ∃ l', PartialST G B s t l' ∧ l.length < l'.length := by
  have hsub : l.toFinset ⊂ B := by
    refine ⟨fun x hx => hl.subset x (List.mem_toFinset.mp hx), ?_⟩
    intro hback
    exact hmiss (fun x hx => List.mem_toFinset.mp (hback hx))
  have hcard : 2 ≤ l.toFinset.card := by
    have htwo := Finset.one_lt_card.mpr
      ⟨s, List.mem_toFinset.mpr hl.source_mem, t, List.mem_toFinset.mpr hl.sink_mem, hst⟩
    omega
  obtain ⟨a, ha, b, hb, p, hab, hp, hlen, hpB, hnew⟩ := exists_ear G hB hsub hcard
  have ha' : a ∈ l := List.mem_toFinset.mp ha
  have hb' : b ∈ l := List.mem_toFinset.mp hb
  rcases pair_total ha' hb' hab with ho | ho
  · exact hl.insert_ear ho p hab hp hlen hpB (by simpa using hnew)
  · apply hl.insert_ear ho p.reverse hab.symm hp.reverse (by simpa using hlen)
    · simpa using hpB
    · intro x hx hxb hxa hxl
      exact hnew x (by simpa using hx) hxa hxb (List.mem_toFinset.mpr hxl)

/-- Complete a partial st-list by well-founded induction on missing vertices. -/
theorem PartialST.complete {G : SimpleGraph V} {B : Finset V} {s t : V}
    (hB : IsTwoConnected G B) (hst : s ≠ t) {l : List V}
    (hl : PartialST G B s t l) :
    ∃ l', PartialST G B s t l' ∧ ∀ x ∈ B, x ∈ l' := by
  classical
  have aux : ∀ n : ℕ, ∀ l : List V, B.card - l.length = n →
      PartialST G B s t l → ∃ l', PartialST G B s t l' ∧ ∀ x ∈ B, x ∈ l' := by
    intro n
    refine Nat.strong_induction_on n ?_
    intro n ih l hn hl
    by_cases hc : ∀ x ∈ B, x ∈ l
    · exact ⟨l, hl, hc⟩
    · obtain ⟨l', hl', hlen⟩ := hl.grow hB hst hc
      have hbnd := hl'.length_le
      exact ih (B.card - l'.length) (by omega) l' rfl hl'
  exact aux _ l rfl hl

private theorem idxOf_lt_of_pair_sublist {L : List V} (hnd : L.Nodup)
    {a b : V} (hab : [a,b].Sublist L) : L.idxOf a < L.idxOf b := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hab
  let i : Fin ([a,b] : List V).length := ⟨0, by simp⟩
  let j : Fin ([a,b] : List V).length := ⟨1, by simp⟩
  have ha : L.get (f i) = a := by simpa [i] using (hf i).symm
  have hb : L.get (f j) = b := by simpa [j] using (hf j).symm
  have hij : (f i).val < (f j).val := f.strictMono (by change (0 : ℕ) < 1; omega)
  calc
    L.idxOf a = L.idxOf (L.get (f i)) := congrArg L.idxOf ha.symm
    _ = (f i).val := List.get_idxOf hnd (f i)
    _ < (f j).val := hij
    _ = L.idxOf (L.get (f j)) := (List.get_idxOf hnd (f j)).symm
    _ = L.idxOf b := congrArg L.idxOf hb

/-- A complete partial st-list yields the exact Graph.STNumbering structure. -/
theorem PartialST.toNumbering {G : SimpleGraph V} {B : Finset V} {K H : V}
    {L : List V} (hL : PartialST G B K H L) (hc : ∀ v ∈ B, v ∈ L)
    (hKH : G.Adj K H) : Nonempty (STNumbering G B K H) := by
  classical
  have hKB : K ∈ B := hL.subset K hL.source_mem
  have hHB : H ∈ B := hL.subset H hL.sink_mem
  have hset : L.toFinset = B := by
    ext v
    simp only [List.mem_toFinset]
    exact ⟨hL.subset v, hc v⟩
  have hlen : L.length = B.card := by
    calc
      L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL.nodup).symm
      _ = B.card := congrArg Finset.card hset
  let eMem : {v : V // v ∈ B} ≃ {v : V // v ∈ L} :=
    { toFun := fun v => ⟨v.val, hc v.val v.property⟩
      invFun := fun v => ⟨v.val, hL.subset v.val v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let number : {v : V // v ∈ B} ≃ Fin B.card :=
    (eMem.trans (List.Nodup.getEquiv L hL.nodup).symm).trans (finCongr hlen)
  have hnumber (v : {v : V // v ∈ B}) : (number v).val = L.idxOf v.val := by
    change ((finCongr hlen) ((List.Nodup.getEquiv L hL.nodup).symm (eMem v))).val = _
    rw [finCongr_apply_coe]
    rfl
  have earlier' : ∀ v : {v : V // v ∈ B}, v.val ≠ K →
      ∃ u : {v : V // v ∈ B}, G.Adj u.val v.val ∧ number u < number v := by
    intro v hv
    obtain ⟨u, huv, hpair⟩ := hL.earlier v.val (hc v.val v.property) hv
    have huB : u ∈ B := hL.subset u (hpair.subset (by simp))
    refine ⟨⟨u, huB⟩, huv, ?_⟩
    change (number ⟨u, huB⟩).val < (number v).val
    rw [hnumber, hnumber]
    exact idxOf_lt_of_pair_sublist hL.nodup hpair
  have later' : ∀ v : {v : V // v ∈ B}, v.val ≠ H →
      ∃ u : {v : V // v ∈ B}, G.Adj v.val u.val ∧ number v < number u := by
    intro v hv
    obtain ⟨u, hvu, hpair⟩ := hL.later v.val (hc v.val v.property) hv
    have huB : u ∈ B := hL.subset u (hpair.subset (by simp))
    refine ⟨⟨u, huB⟩, hvu, ?_⟩
    change (number v).val < (number ⟨u, huB⟩).val
    rw [hnumber, hnumber]
    exact idxOf_lt_of_pair_sublist hL.nodup hpair
  have hpos : 0 < B.card := Finset.card_pos.mpr ⟨K, hKB⟩
  let z : {v : V // v ∈ B} := number.symm ⟨0, hpos⟩
  have hz : (number z).val = 0 := by simp [z]
  have hzK : z.val = K := by
    by_contra hne
    obtain ⟨u, _, hu⟩ := earlier' z hne
    have hu' : (number u).val < (number z).val := hu
    omega
  have hzEq : z = ⟨K, hKB⟩ := Subtype.ext hzK
  have hfirst : (number ⟨K, hKB⟩).val = 0 := by simpa only [hzEq] using hz
  let w : {v : V // v ∈ B} := number.symm ⟨B.card - 1, by omega⟩
  have hw : (number w).val = B.card - 1 := by simp [w]
  have hwH : w.val = H := by
    by_contra hne
    obtain ⟨u, _, hu⟩ := later' w hne
    have hu' : (number w).val < (number u).val := hu
    have hubound : (number u).val < B.card := (number u).isLt
    omega
  have hwEq : w = ⟨H, hHB⟩ := Subtype.ext hwH
  have hlast : (number ⟨H, hHB⟩).val + 1 = B.card := by rw [← hwEq, hw]; omega
  exact ⟨⟨hKB, hHB, hKH.ne, number, hfirst, hlast, earlier', later'⟩⟩

end STNumberingAux

/-- Every deletion-connected vertex set admits an st-numbering for any prescribed edge.
This is the exact requested interface and includes two-vertex bridge blocks. -/
theorem exists_stNumbering {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {B : Finset V} (hB : IsTwoConnected G B)
    {K H : V} (hK : K ∈ B) (hH : H ∈ B) (hKH : G.Adj K H) :
    Nonempty (STNumbering G B K H) := by
  have hstart : STNumberingAux.PartialST G B K H [K,H] := by
    refine ⟨by simp [hKH.ne], ?_, by simp, by simp, ?_, ?_⟩
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hK
      · exact hH
    · intro v hv hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨K, hKH, List.Sublist.refl _⟩
    · intro v hv hne
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨H, hKH, List.Sublist.refl _⟩
      · exact (hne rfl).elim
  obtain ⟨l, hl, hc⟩ := hstart.complete hB hKH.ne
  exact hl.toNumbering hc hKH

theorem IsBlock.exists_stNumbering {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {B : Finset V} (hB : IsBlock G B)
    {K H : V} (hK : K ∈ B) (hH : H ∈ B) (hKH : G.Adj K H) :
    Nonempty (STNumbering G B K H) := Conj1.exists_stNumbering G hB.1 hK hH hKH

end Conj1

#print axioms Conj1.STNumberingAux.exists_ear
#print axioms Conj1.exists_stNumbering
#print axioms Conj1.IsBlock.exists_stNumbering
