import Mathlib
import Conj1.Graph

/-!
# Non-alternating gate words

Sources: round5/NONALTERNATING_KEY_HOST_FOREST.md §§1--3,
ROOT_SELECTION_AND_HOST_STARS.md §§3--4, FINAL_THEOREM.md §4.

`NonAlternating` forbids the four-letter subsequence A,B,A,B, A ≠ B.
Subsequences, not contiguous substrings, are essential here.
-/

namespace Conj1

universe u v

variable {α β : Type*}

/-- No four increasingly ordered positions carry distinct alternating labels. -/
def NonAlternating (w : List α) : Prop :=
  ∀ a b, a ≠ b → ¬ [a, b, a, b].Sublist w

namespace GateWord

/-- Split a subsequence at a concatenation, recording the cut in the subsequence. -/
theorem sublist_append_cut {p u v : List α} (h : p.Sublist (u ++ v)) :
    ∃ n, n ≤ p.length ∧ (p.take n).Sublist u ∧ (p.drop n).Sublist v := by
  obtain ⟨s, t, rfl, hs, ht⟩ := List.sublist_append_iff.mp h
  exact ⟨s.length, by simp, by simpa using hs, by simpa using ht⟩

/-- The five possible cuts of a four-letter alternating subsequence. -/
theorem abab_append {a b : α} {u v : List α}
    (h : [a, b, a, b].Sublist (u ++ v)) :
    [a, b, a, b].Sublist u ∨
    ([a, b, a].Sublist u ∧ b ∈ v) ∨
    ([a, b].Sublist u ∧ [a, b].Sublist v) ∨
    (a ∈ u ∧ [b, a, b].Sublist v) ∨
    [a, b, a, b].Sublist v := by
  obtain ⟨n, hn, hu, hv⟩ := sublist_append_cut h
  have hn' : n ≤ 4 := by simpa using hn
  interval_cases n <;> simp_all

theorem pair_mem {a b : α} {w : List α} (h : [a, b].Sublist w) :
    a ∈ w ∧ b ∈ w := by
  exact ⟨h.subset (by simp), h.subset (by simp)⟩

theorem triple_mem {a b : α} {w : List α} (h : [a, b, a].Sublist w) :
    a ∈ w ∧ b ∈ w := by
  exact ⟨h.subset (by simp), h.subset (by simp)⟩

end GateWord

namespace NonAlternating

@[simp] theorem nil : NonAlternating ([] : List α) := by
  intro a b hab h
  simpa using h

theorem sublist {u v : List α} (hv : NonAlternating v) (h : u.Sublist v) :
    NonAlternating u := by
  intro a b hab hp
  exact hv a b hab (hp.trans h)

theorem reverse {w : List α} (h : NonAlternating w) : NonAlternating w.reverse := by
  intro a b hab hp
  have hp' : [b, a, b, a].Sublist w := by simpa using hp.reverse
  exact h b a (Ne.symm hab) hp'

/-- A different cut of the same circular word has the same no-ABAB property. -/
theorem swap_append {u v : List α} (h : NonAlternating (u ++ v)) :
    NonAlternating (v ++ u) := by
  intro a b hab hp
  rcases GateWord.abab_append hp with h₀ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | h₄
  · exact h a b hab (List.sublist_append_of_sublist_right h₀)
  · have hb : [b].Sublist u := List.singleton_sublist.mpr h₂
    exact h b a (Ne.symm hab) (by simpa using hb.append h₁)
  · exact h a b hab (by simpa using h₂.append h₁)
  · have ha : [a].Sublist v := List.singleton_sublist.mpr h₁
    exact h b a (Ne.symm hab) (by simpa using h₂.append ha)
  · exact h a b hab (List.sublist_append_of_sublist_left h₄)

/-- Words on disjoint alphabets can be concatenated. -/
theorem append_disjoint {u v : List α} (hu : NonAlternating u)
    (hv : NonAlternating v) (hd : ∀ a, a ∈ u → a ∉ v) :
    NonAlternating (u ++ v) := by
  intro a b hab hp
  rcases GateWord.abab_append hp with h₀ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | h₄
  · exact hu a b hab h₀
  · exact hd b (GateWord.triple_mem h₁).2 h₂
  · exact hd a (GateWord.pair_mem h₁).1 (GateWord.pair_mem h₂).1
  · exact hd a h₁ (GateWord.triple_mem h₂).2
  · exact hv a b hab h₄

@[simp] theorem replicate (n : ℕ) (a : α) : NonAlternating (List.replicate n a) := by
  intro x y hxy h
  have hx : x = a := (List.mem_replicate.mp (h.subset (by simp))).2
  have hy : y = a := (List.mem_replicate.mp (h.subset (by simp))).2
  exact hxy (hx.trans hy.symm)

@[simp] theorem singleton (a : α) : NonAlternating [a] := by
  simpa using replicate 1 a

/-- Insert an independent word at any cut.  The proof changes the circular cut twice. -/
theorem splice {u v z : List α} (h : NonAlternating (u ++ v))
    (hz : NonAlternating z) (hd : ∀ a, a ∈ u ++ v → a ∉ z) :
    NonAlternating (u ++ z ++ v) := by
  have h₁ := h.swap_append.append_disjoint hz (by
    intro a ha
    apply hd a
    simpa [List.mem_append, or_comm] using ha)
  have h₂ : NonAlternating (v ++ (u ++ z)) := by
    simpa [List.append_assoc] using h₁
  exact h₂.swap_append

end NonAlternating

/-- Circular non-alternation, for every choice of a cut of the boundary word. -/
def CyclicNonAlternating (w : List α) : Prop :=
  ∀ u v, w = u ++ v → NonAlternating (v ++ u)

theorem cyclicNonAlternating_iff {w : List α} :
    CyclicNonAlternating w ↔ NonAlternating w := by
  constructor
  · intro h
    simpa using h [] w rfl
  · intro h u v huv
    subst w
    exact h.swap_append

namespace GateWord

/- -/
def capWord (order : List α) (multiplicity : α → ℕ) : List α :=
  order.flatMap (fun a => List.replicate (multiplicity a) a) ++ order.reverse

theorem mem_capWord {order : List α} {multiplicity : α → ℕ} {a : α}
    (h : a ∈ capWord order multiplicity) : a ∈ order := by
  simp only [capWord, List.mem_append, List.mem_flatMap, List.mem_reverse] at h
  rcases h with ⟨b, hb, hab⟩ | h
  · exact (List.mem_replicate.mp hab).2 ▸ hb
  · exact h

/-- The cap regrouping lemma, with arbitrary finite numbers of hosts per root.
Zero multiplicity also covers ordinary Y labels, which have only a right anchor. -/
theorem capWord_nonAlternating (order : List α) (multiplicity : α → ℕ)
    (ho : order.Nodup) : NonAlternating (capWord order multiplicity) := by
  induction order with
  | nil => simpa [capWord] using (NonAlternating.nil (α := α))
  | cons a order ih =>
    obtain ⟨ha, ho⟩ := List.nodup_cons.mp ho
    have hr : NonAlternating (List.replicate (multiplicity a) a ++ [a]) := by
      simpa [List.replicate_add] using NonAlternating.replicate (multiplicity a + 1) a
    have hs := hr.splice (ih ho) (by
      intro b hb hbw
      have hba : b = a := by
        simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hb
        aesop
      subst b
      exact ha (mem_capWord hbw))
    simpa [capWord, List.flatMap_cons, List.reverse_cons, List.append_assoc] using hs

/-- Missing top gates or right anchors can be deleted, including all zero-gate labels. -/
theorem capWord_sublist_cyclic {order w : List α} {multiplicity : α → ℕ}
    (ho : order.Nodup) (hw : w.Sublist (capWord order multiplicity)) :
    CyclicNonAlternating w :=
  cyclicNonAlternating_iff.mpr ((capWord_nonAlternating order multiplicity ho).sublist hw)

/- -/
def groupedHosts [DecidableEq α] (order : List α) (owner : β → α) (hosts : List β) : List β :=
  order.flatMap (fun r => hosts.filter (fun z => decide (owner z = r)))

theorem count_groupedHosts [DecidableEq α] [DecidableEq β]
    (order : List α) (owner : β → α) (hosts : List β) (z : β) :
    (groupedHosts order owner hosts).count z = order.count (owner z) * hosts.count z := by
  induction order with
  | nil => simp [groupedHosts]
  | cons r rs ih =>
    simp only [groupedHosts, List.flatMap_cons, List.count_append]
    change (hosts.filter (fun z => decide (owner z = r))).count z +
      (groupedHosts rs owner hosts).count z = (r :: rs).count (owner z) * hosts.count z
    rw [ih]
    by_cases hr : owner z = r
    · simp [hr, List.count_filter, Nat.add_mul, Nat.add_comm]
    · have hz : z ∉ hosts.filter (fun z => decide (owner z = r)) := by simp [hr]
      simp [List.count_eq_zero.mpr hz, List.count_cons, hr, Ne.symm hr]

/-- Grouping loses and duplicates no host.  Ownership is a function, so a cap
cannot be independently assigned to two different roots. -/
theorem groupedHosts_perm [DecidableEq α] [DecidableEq β]
    (order : List α) (owner : β → α) (hosts : List β)
    (ho : order.Nodup) (hc : ∀ z ∈ hosts, owner z ∈ order) :
    (groupedHosts order owner hosts).Perm hosts := by
  apply List.perm_iff_count.mpr
  intro z
  rw [count_groupedHosts]
  by_cases hz : z ∈ hosts
  · rw [List.count_eq_one_of_mem ho (hc z hz), one_mul]
  · simp [List.count_eq_zero.mpr hz]

theorem groupedHosts_labels [DecidableEq α]
    (order : List α) (owner : β → α) (hosts : List β) :
    (groupedHosts order owner hosts).map owner =
      order.flatMap (fun r => List.replicate
        (hosts.filter (fun z => decide (owner z = r))).length r) := by
  have hf : ∀ r, (hosts.filter (fun z => decide (owner z = r))).map owner =
      List.replicate (hosts.filter (fun z => decide (owner z = r))).length r := by
    intro r
    have he : ∀ b ∈ (hosts.filter (fun z => decide (owner z = r))).map owner, b = r := by
      intro b hb
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hb
      exact of_decide_eq_true (List.mem_filter.mp hz).2
    simpa using List.eq_replicate_length.mpr he
  induction order with
  | nil => simp [groupedHosts]
  | cons r rs ih =>
    simp only [groupedHosts, List.flatMap_cons, List.map_append]
    rw [hf r]
    exact congrArg (List.append _) ih

/-- The physical cap permutation and the non-alternating Y word use the SAME
already fixed macro-band order.  No constraint on a removal schedule occurs. -/
theorem cap_regrouping [DecidableEq α] [DecidableEq β]
    (order : List α) (owner : β → α) (hosts : List β)
    (ho : order.Nodup) (hc : ∀ z ∈ hosts, owner z ∈ order) :
    ∃ sortedHosts : List β, sortedHosts.Perm hosts ∧
      CyclicNonAlternating (sortedHosts.map owner ++ order.reverse) := by
  refine ⟨groupedHosts order owner hosts, groupedHosts_perm order owner hosts ho hc, ?_⟩
  rw [groupedHosts_labels]
  exact cyclicNonAlternating_iff.mpr (capWord_nonAlternating order _ ho)

/-!
The following mutually inductive data are an ordered rooted presentation of a
bipartite forest.  A `leaf r` is a label vertex.  `band t y cs` attaches one new
band vertex y to the root of t and to the roots of the disjoint child trees cs.
The root of t is retained, so repeated applications attach all its child bands.
No ordering conclusion is stored in this data.
-/

mutual
  inductive MacroTree (α : Type u) (β : Type v) where
    | leaf (r : α)
    | band (trunk : MacroTree α β) (y : β) (children : MacroForest α β)
  inductive MacroForest (α : Type u) (β : Type v) where
    | nil
    | cons (tree : MacroTree α β) (rest : MacroForest α β)
end

def MacroTree.root : MacroTree α β → α
  | .leaf r => r
  | .band t _ _ => t.root

mutual
  def MacroTree.vertices : MacroTree α β → List α
    | .leaf r => [r]
    | .band t _ cs => t.vertices ++ cs.vertices
  def MacroForest.vertices : MacroForest α β → List α
    | .nil => []
    | .cons t ts => t.vertices ++ ts.vertices
end

def MacroForest.roots : MacroForest α β → List α
  | .nil => []
  | .cons t ts => t.root :: ts.roots

mutual
  def MacroTree.word : MacroTree α β → List α
    | .leaf _ => []
    | .band t _ cs => t.word ++ cs.word ++ cs.roots.reverse ++ [t.root]
  def MacroForest.word : MacroForest α β → List α
    | .nil => []
    | .cons t ts => t.word ++ ts.word
end

mutual
  /-- Actual continuous macro-bands, with child subtrees first and reversed root slots last. -/
  def MacroTree.bands : MacroTree α β → List (β × List α)
    | .leaf _ => []
    | .band t y cs => t.bands ++ cs.bands ++ [(y, cs.roots.reverse ++ [t.root])]
  def MacroForest.bands : MacroForest α β → List (β × List α)
    | .nil => []
    | .cons t ts => t.bands ++ ts.bands
end

theorem MacroTree.root_mem (t : MacroTree α β) : t.root ∈ t.vertices := by
  cases t with
  | leaf r => simp [MacroTree.root, MacroTree.vertices]
  | band t y cs =>
    exact List.mem_append_left _ (MacroTree.root_mem t)

theorem MacroForest.roots_mem (ts : MacroForest α β) {a : α}
    (h : a ∈ ts.roots) : a ∈ ts.vertices := by
  cases ts with
  | nil => simp [MacroForest.roots] at h
  | cons t ts =>
    simp only [MacroForest.roots, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_append_left _ t.root_mem
    · exact List.mem_append_right _ (MacroForest.roots_mem ts h)

mutual
  theorem MacroTree.word_mem (t : MacroTree α β) {a : α}
      (h : a ∈ t.word) : a ∈ t.vertices := by
    cases t with
    | leaf r => simp [MacroTree.word] at h
    | band t y cs =>
      simp only [MacroTree.word, List.mem_append, List.mem_reverse, List.mem_singleton] at h
      rcases h with ((h | h) | h) | h
      · exact List.mem_append_left _ (MacroTree.word_mem t h)
      · exact List.mem_append_right _ (MacroForest.word_mem cs h)
      · exact List.mem_append_right _ (cs.roots_mem h)
      · exact h ▸ List.mem_append_left _ t.root_mem
  theorem MacroForest.word_mem (ts : MacroForest α β) {a : α}
      (h : a ∈ ts.word) : a ∈ ts.vertices := by
    cases ts with
    | nil => simp [MacroForest.word] at h
    | cons t ts =>
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (MacroTree.word_mem t h)
      · exact List.mem_append_right _ (MacroForest.word_mem ts h)
end

mutual
  theorem MacroTree.flatten_bands (t : MacroTree α β) :
      t.bands.flatMap Prod.snd = t.word := by
    cases t with
    | leaf r => rfl
    | band t y cs =>
      simp [MacroTree.bands, MacroTree.word, MacroTree.flatten_bands t,
        MacroForest.flatten_bands cs, List.append_assoc]
  theorem MacroForest.flatten_bands (ts : MacroForest α β) :
      ts.bands.flatMap Prod.snd = ts.word := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp [MacroForest.bands, MacroForest.word, MacroTree.flatten_bands t,
        MacroForest.flatten_bands ts]
end

mutual
  /-- Strengthened R-subtree invariant: arbitrarily many extra final root slots are safe. -/
  theorem MacroTree.nonAlternating_tail (t : MacroTree α β) (h : t.vertices.Nodup)
      (n : ℕ) : NonAlternating (t.word ++ List.replicate n t.root) := by
    cases t with
    | leaf r => simpa [MacroTree.word, MacroTree.root] using NonAlternating.replicate n r
    | band t y cs =>
      obtain ⟨ht, hc, hd⟩ := List.nodup_append.mp h
      have htr := MacroTree.nonAlternating_tail t ht (n + 1)
      have hcs := MacroForest.nonAlternating_closed cs hc
      have hs := htr.splice hcs (by
        intro a ha hb
        have ha' : a ∈ t.vertices := by
          rcases List.mem_append.mp ha with ha | ha
          · exact t.word_mem ha
          · exact (List.mem_replicate.mp ha).2 ▸ t.root_mem
        have hb' : a ∈ cs.vertices := by
          rcases List.mem_append.mp hb with hb | hb
          · exact cs.word_mem hb
          · exact cs.roots_mem (List.mem_reverse.mp hb)
        exact hd a ha' a hb' rfl)
      simpa [MacroTree.word, MacroTree.root, List.replicate_succ, List.append_assoc] using hs
  /-- The reversed closing slots produce nested, not alternating, child labels. -/
  theorem MacroForest.nonAlternating_closed (ts : MacroForest α β)
      (h : ts.vertices.Nodup) : NonAlternating (ts.word ++ ts.roots.reverse) := by
    cases ts with
    | nil => simpa [MacroForest.word, MacroForest.roots] using (NonAlternating.nil (α := α))
    | cons t ts =>
      obtain ⟨ht, hs, hd⟩ := List.nodup_append.mp h
      have htr : NonAlternating (t.word ++ [t.root]) := by
        simpa using MacroTree.nonAlternating_tail t ht 1
      have hrest := MacroForest.nonAlternating_closed ts hs
      have hnew := htr.splice hrest (by
        intro a ha hb
        have ha' : a ∈ t.vertices := by
          rcases List.mem_append.mp ha with ha | ha
          · exact t.word_mem ha
          · exact (List.mem_singleton.mp ha) ▸ t.root_mem
        have hb' : a ∈ ts.vertices := by
          rcases List.mem_append.mp hb with hb | hb
          · exact ts.word_mem hb
          · exact ts.roots_mem (List.mem_reverse.mp hb)
        exact hd a ha' a hb' rfl)
      simpa [MacroForest.word, MacroForest.roots, List.reverse_cons, List.append_assoc] using hnew
end

/-- Explicit recursive macro-band arrangement: each band is kept contiguous. -/
theorem MacroTree.bands_nonAlternating (t : MacroTree α β) (h : t.vertices.Nodup) :
    NonAlternating (t.bands.flatMap Prod.snd) := by
  rw [t.flatten_bands]
  simpa using t.nonAlternating_tail h 0

/-- Concatenate the nontrivial components; empty bands are appended by `MacroForest.layout`. -/
theorem MacroForest.bands_nonAlternating (ts : MacroForest α β) (h : ts.vertices.Nodup) :
    NonAlternating (ts.bands.flatMap Prod.snd) := by
  rw [ts.flatten_bands]
  exact (ts.nonAlternating_closed h).sublist (List.sublist_append_left _ _)

mutual
  /-- Band vertices of the rooted presentation, counted once per constructor. -/
  def MacroTree.bandIds : MacroTree α β → List β
    | .leaf _ => []
    | .band t y cs => t.bandIds ++ cs.bandIds ++ [y]
  def MacroForest.bandIds : MacroForest α β → List β
    | .nil => []
    | .cons t ts => t.bandIds ++ ts.bandIds
end

mutual
  /-- Incidence in the original rooted tree, independently of slot ordering. -/
  def MacroTree.Incident : MacroTree α β → α → β → Prop
    | .leaf _, _, _ => False
    | .band t y cs, a, b =>
      t.Incident a b ∨ cs.Incident a b ∨ (b = y ∧ (a = t.root ∨ a ∈ cs.roots))
  def MacroForest.Incident : MacroForest α β → α → β → Prop
    | .nil, _, _ => False
    | .cons t ts, a, b => t.Incident a b ∨ ts.Incident a b
end

mutual
  theorem MacroTree.map_fst_bands (t : MacroTree α β) :
      t.bands.map Prod.fst = t.bandIds := by
    cases t with
    | leaf r => rfl
    | band t y cs =>
      simp [MacroTree.bands, MacroTree.bandIds, MacroTree.map_fst_bands t,
        MacroForest.map_fst_bands cs]
  theorem MacroForest.map_fst_bands (ts : MacroForest α β) :
      ts.bands.map Prod.fst = ts.bandIds := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp [MacroForest.bands, MacroForest.bandIds, MacroTree.map_fst_bands t,
        MacroForest.map_fst_bands ts]
end

mutual
  theorem MacroTree.incident_iff (t : MacroTree α β) (a : α) (b : β) :
      t.Incident a b ↔ ∃ slots, (b, slots) ∈ t.bands ∧ a ∈ slots := by
    cases t with
    | leaf r => simp [MacroTree.Incident, MacroTree.bands]
    | band t y cs =>
      simp only [MacroTree.Incident, MacroTree.bands, List.mem_append, List.mem_singleton]
      rw [MacroTree.incident_iff t, MacroForest.incident_iff cs]
      simp only [List.mem_append, List.mem_reverse, List.mem_singleton, Prod.mk.injEq]
      aesop
  theorem MacroForest.incident_iff (ts : MacroForest α β) (a : α) (b : β) :
      ts.Incident a b ↔ ∃ slots, (b, slots) ∈ ts.bands ∧ a ∈ slots := by
    cases ts with
    | nil => simp [MacroForest.Incident, MacroForest.bands]
    | cons t ts =>
      simp only [MacroForest.Incident, MacroForest.bands, List.mem_append]
      rw [MacroTree.incident_iff t, MacroForest.incident_iff ts]
      aesop
end

theorem MacroForest.roots_sublist (ts : MacroForest α β) :
    ts.roots.Sublist ts.vertices := by
  cases ts with
  | nil => exact List.Sublist.refl _
  | cons t ts =>
    have ht : [t.root].Sublist t.vertices := List.singleton_sublist.mpr t.root_mem
    exact ht.append (MacroForest.roots_sublist ts)

mutual
  theorem MacroTree.slots_nodup (t : MacroTree α β) (h : t.vertices.Nodup)
      {b : β} {slots : List α} (hm : (b, slots) ∈ t.bands) : slots.Nodup := by
    cases t with
    | leaf r => simp [MacroTree.bands] at hm
    | band t y cs =>
      obtain ⟨ht, hc, hd⟩ := List.nodup_append.mp h
      simp only [MacroTree.bands, List.mem_append, List.mem_singleton] at hm
      rcases hm with (hm | hm) | hm
      · exact MacroTree.slots_nodup t ht hm
      · exact MacroForest.slots_nodup cs hc hm
      · have heq := (Prod.mk.inj hm).2
        rw [heq]
        have hrn : cs.roots.reverse.Nodup := by simpa using cs.roots_sublist.nodup hc
        refine List.nodup_append.mpr ⟨hrn, by simp, ?_⟩
        intro a ha r hr
        have hr' : r = t.root := List.mem_singleton.mp hr
        subst r
        intro har
        exact hd t.root t.root_mem a (cs.roots_mem (List.mem_reverse.mp ha)) har.symm
  theorem MacroForest.slots_nodup (ts : MacroForest α β) (h : ts.vertices.Nodup)
      {b : β} {slots : List α} (hm : (b, slots) ∈ ts.bands) : slots.Nodup := by
    cases ts with
    | nil => simp [MacroForest.bands] at hm
    | cons t ts =>
      obtain ⟨ht, hs, _⟩ := List.nodup_append.mp h
      rcases List.mem_append.mp hm with hm | hm
      · exact MacroTree.slots_nodup t ht hm
      · exact MacroForest.slots_nodup ts hs hm
end

/-- Append all isolated band vertices as honest empty, contiguous bands. -/
def MacroForest.layout (ts : MacroForest α β) (isolated : List β) : List (β × List α) :=
  ts.bands ++ isolated.map (fun b => (b, []))

theorem MacroForest.layout_word (ts : MacroForest α β) (isolated : List β) :
    (ts.layout isolated).flatMap Prod.snd = ts.word := by
  simp [MacroForest.layout, ts.flatten_bands]

theorem MacroForest.layout_names (ts : MacroForest α β) (isolated : List β) :
    (ts.layout isolated).map Prod.fst = ts.bandIds ++ isolated := by
  simp [MacroForest.layout, ts.map_fst_bands, List.map_map, Function.comp_def]

/-- A graph-theoretic rooted presentation.  No word-order property is assumed. -/
structure ForestPresentation (E : α → β → Prop) where
  forest : MacroForest α β
  isolated : List β
  vertices_nodup : forest.vertices.Nodup
  names_nodup : (forest.bandIds ++ isolated).Nodup
  names_complete : ∀ b, b ∈ forest.bandIds ++ isolated
  incident : ∀ a b, forest.Incident a b ↔ E a b

/-- The exact output required by the finite bipartite forest macro-band lemma. -/
structure MacroLayout (E : α → β → Prop) where
  bands : List (β × List α)
  names_nodup : (bands.map Prod.fst).Nodup
  names_complete : ∀ b, b ∈ bands.map Prod.fst
  slots_nodup : ∀ b slots, (b, slots) ∈ bands → slots.Nodup
  incidence : ∀ a b, E a b ↔ ∃ slots, (b, slots) ∈ bands ∧ a ∈ slots
  nonAlternating : NonAlternating (bands.flatMap Prod.snd)

/-- A complete layout from the rooted graph presentation, including isolated bands. -/
def ForestPresentation.toLayout {E : α → β → Prop} (p : ForestPresentation E) :
    MacroLayout E where
  bands := p.forest.layout p.isolated
  names_nodup := by rw [p.forest.layout_names]; exact p.names_nodup
  names_complete := by rw [p.forest.layout_names]; exact p.names_complete
  slots_nodup := by
    intro b slots h
    rcases List.mem_append.mp h with h | h
    · exact p.forest.slots_nodup p.vertices_nodup h
    · obtain ⟨c, _, heq⟩ := List.mem_map.mp h
      have hs : slots = [] := (Prod.mk.inj heq).2.symm
      simp [hs]
  incidence := by
    intro a b
    rw [← p.incident a b, p.forest.incident_iff]
    simp [MacroForest.layout, List.mem_append, List.mem_map]
    aesop
  nonAlternating := by
    rw [p.forest.layout_word]
    simpa [p.forest.flatten_bands] using p.forest.bands_nonAlternating p.vertices_nodup

/- The graph-to-presentation step is proved by deleting and reinserting leaf edges.
The word-producing algorithm above remains the source's recursive postorder algorithm. -/

private theorem perm_new_head_append_right {δ : Type*} {x : δ} {u' u : List δ}
    (h : u'.Perm (x :: u)) (v : List δ) :
    (u' ++ v).Perm (x :: (u ++ v)) := by
  simpa only [List.cons_append] using h.append (List.Perm.refl v)

private theorem perm_new_head_append_left {δ : Type*} {x : δ} {v' v : List δ}
    (u : List δ) (h : v'.Perm (x :: v)) :
    (u ++ v').Perm (x :: (u ++ v)) :=
  ((List.Perm.refl u).append h).trans List.perm_middle

mutual
  theorem MacroTree.exists_insertBand (t : MacroTree α β) {a : α}
      (ha : a ∈ t.vertices) (b : β) :
      ∃ t' : MacroTree α β, t'.root = t.root ∧ t'.vertices = t.vertices ∧
        t'.bandIds.Perm (b :: t.bandIds) ∧
        ∀ x y, t'.Incident x y ↔ t.Incident x y ∨ (x = a ∧ y = b) := by
    cases t with
    | leaf r =>
      simp only [MacroTree.vertices, List.mem_singleton] at ha
      subst a
      refine ⟨.band (.leaf r) b .nil, rfl, rfl, List.Perm.refl _, ?_⟩
      intro x y
      simp [MacroTree.Incident, MacroForest.Incident, MacroTree.root, MacroForest.roots, and_comm]
    | band t y cs =>
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨t', hr, hv, hb, hi⟩ := MacroTree.exists_insertBand t ha b
        refine ⟨.band t' y cs, hr, ?_, ?_, ?_⟩
        · simp only [MacroTree.vertices, hv]
        · exact perm_new_head_append_right (perm_new_head_append_right hb cs.bandIds) [y]
        · intro x z; simp only [MacroTree.Incident, hi, hr]; tauto
      · obtain ⟨cs', hr, hv, hb, hi⟩ := MacroForest.exists_insertBand cs ha b
        refine ⟨.band t y cs', rfl, ?_, ?_, ?_⟩
        · simp only [MacroTree.vertices, hv]
        · exact perm_new_head_append_right (perm_new_head_append_left t.bandIds hb) [y]
        · intro x z; simp only [MacroTree.Incident, hi, hr]; tauto
  theorem MacroForest.exists_insertBand (ts : MacroForest α β) {a : α}
      (ha : a ∈ ts.vertices) (b : β) :
      ∃ ts' : MacroForest α β, ts'.roots = ts.roots ∧ ts'.vertices = ts.vertices ∧
        ts'.bandIds.Perm (b :: ts.bandIds) ∧
        ∀ x y, ts'.Incident x y ↔ ts.Incident x y ∨ (x = a ∧ y = b) := by
    cases ts with
    | nil => simp [MacroForest.vertices] at ha
    | cons t ts =>
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨t', hr, hv, hb, hi⟩ := MacroTree.exists_insertBand t ha b
        refine ⟨.cons t' ts, ?_, ?_, ?_, ?_⟩
        · simp only [MacroForest.roots, hr]
        · simp only [MacroForest.vertices, hv]
        · exact perm_new_head_append_right hb ts.bandIds
        · intro x y; simp only [MacroForest.Incident, hi]; tauto
      · obtain ⟨ts', hr, hv, hb, hi⟩ := MacroForest.exists_insertBand ts ha b
        refine ⟨.cons t ts', ?_, ?_, ?_, ?_⟩
        · simp only [MacroForest.roots, hr]
        · simp only [MacroForest.vertices, hv]
        · exact perm_new_head_append_left t.bandIds hb
        · intro x y; simp only [MacroForest.Incident, hi]; tauto
end

mutual
  theorem MacroTree.exists_insertLabel (t : MacroTree α β) {b : β}
      (hb : b ∈ t.bandIds) (a : α) :
      ∃ t' : MacroTree α β, t'.root = t.root ∧ t'.bandIds = t.bandIds ∧
        t'.vertices.Perm (a :: t.vertices) ∧
        ∀ x y, t'.Incident x y ↔ t.Incident x y ∨ (x = a ∧ y = b) := by
    cases t with
    | leaf r => simp [MacroTree.bandIds] at hb
    | band t y cs =>
      simp only [MacroTree.bandIds, List.mem_append, List.mem_singleton] at hb
      rcases hb with (hb | hb) | hb
      · obtain ⟨t', hr, hid, hv, hi⟩ := MacroTree.exists_insertLabel t hb a
        refine ⟨.band t' y cs, hr, ?_, ?_, ?_⟩
        · simp only [MacroTree.bandIds, hid]
        · exact perm_new_head_append_right hv cs.vertices
        · intro x z; simp only [MacroTree.Incident, hi, hr]; tauto
      · obtain ⟨cs', hr, hid, hv, hi⟩ := MacroForest.exists_insertLabel cs hb a
        refine ⟨.band t y cs', rfl, ?_, ?_, ?_⟩
        · simp only [MacroTree.bandIds, hid]
        · exact perm_new_head_append_left t.vertices hv
        · intro x z; simp only [MacroTree.Incident, hi, hr]; tauto
      · subst y
        refine ⟨.band t b (.cons (.leaf a) cs), rfl, rfl, ?_, ?_⟩
        · change (t.vertices ++ (a :: cs.vertices)).Perm (a :: (t.vertices ++ cs.vertices))
          exact List.perm_middle
        · intro x z
          simp only [MacroTree.Incident, MacroForest.Incident, MacroTree.root,
            MacroForest.roots, List.mem_cons]
          tauto
  theorem MacroForest.exists_insertLabel (ts : MacroForest α β) {b : β}
      (hb : b ∈ ts.bandIds) (a : α) :
      ∃ ts' : MacroForest α β, ts'.roots = ts.roots ∧ ts'.bandIds = ts.bandIds ∧
        ts'.vertices.Perm (a :: ts.vertices) ∧
        ∀ x y, ts'.Incident x y ↔ ts.Incident x y ∨ (x = a ∧ y = b) := by
    cases ts with
    | nil => simp [MacroForest.bandIds] at hb
    | cons t ts =>
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨t', hr, hid, hv, hi⟩ := MacroTree.exists_insertLabel t hb a
        refine ⟨.cons t' ts, ?_, ?_, ?_, ?_⟩
        · simp only [MacroForest.roots, hr]
        · simp only [MacroForest.bandIds, hid]
        · exact perm_new_head_append_right hv ts.vertices
        · intro x y; simp only [MacroForest.Incident, hi]; tauto
      · obtain ⟨ts', hr, hid, hv, hi⟩ := MacroForest.exists_insertLabel ts hb a
        refine ⟨.cons t ts', ?_, ?_, ?_, ?_⟩
        · simp only [MacroForest.roots, hr]
        · simp only [MacroForest.bandIds, hid]
        · exact perm_new_head_append_left t.vertices hv
        · intro x y; simp only [MacroForest.Incident, hi]; tauto
end

/-- Exact support invariant used in leaf-edge induction; isolated vertices are omitted here. -/
structure ValidCore (E : α → β → Prop) (f : MacroForest α β) : Prop where
  vertices_nodup : f.vertices.Nodup
  names_nodup : f.bandIds.Nodup
  vertices_exact : ∀ a, a ∈ f.vertices ↔ ∃ b, E a b
  names_exact : ∀ b, b ∈ f.bandIds ↔ ∃ a, E a b
  incident : ∀ a b, f.Incident a b ↔ E a b

private theorem ValidCore.insert_spec {E : α → β → Prop} {f g : MacroForest α β}
    (p : ValidCore E f) (a : α) (b : β)
    (hvn : g.vertices.Nodup) (hbn : g.bandIds.Nodup)
    (hv : ∀ x, x ∈ g.vertices ↔ x ∈ f.vertices ∨ x = a)
    (hb : ∀ y, y ∈ g.bandIds ↔ y ∈ f.bandIds ∨ y = b)
    (hi : ∀ x y, g.Incident x y ↔ f.Incident x y ∨ (x = a ∧ y = b)) :
    ValidCore (fun x y => E x y ∨ (x = a ∧ y = b)) g := by
  refine ⟨hvn, hbn, ?_, ?_, ?_⟩
  · intro x; rw [hv x, p.vertices_exact x]; aesop
  · intro y; rw [hb y, p.names_exact y]; aesop
  · intro x y; rw [hi x y, p.incident x y]

/-- Reinsert an edge with at least one genuinely new endpoint. -/
theorem ValidCore.add_leaf_edge {E : α → β → Prop} {f : MacroForest α β}
    (p : ValidCore E f) (a : α) (b : β)
    (hfresh : a ∉ f.vertices ∨ b ∉ f.bandIds) :
    ∃ g, ValidCore (fun x y => E x y ∨ (x = a ∧ y = b)) g := by
  classical
  by_cases ha : a ∈ f.vertices
  · have hb : b ∉ f.bandIds := hfresh.resolve_left (not_not.mpr ha)
    obtain ⟨g, _, hv, hid, hi⟩ := f.exists_insertBand ha b
    refine ⟨g, p.insert_spec a b (by simpa [hv] using p.vertices_nodup)
      (hid.nodup_iff.mpr (List.nodup_cons.mpr ⟨hb, p.names_nodup⟩)) ?_ ?_ hi⟩
    · intro x; rw [hv]; constructor
      · exact Or.inl
      · rintro (hx | rfl); exact hx; exact ha
    · intro y; simpa [List.mem_cons, or_comm] using (hid.mem_iff (a := y))
  · by_cases hb : b ∈ f.bandIds
    · obtain ⟨g, _, hid, hv, hi⟩ := f.exists_insertLabel hb a
      refine ⟨g, p.insert_spec a b
        (hv.nodup_iff.mpr (List.nodup_cons.mpr ⟨ha, p.vertices_nodup⟩))
        (by simpa [hid] using p.names_nodup) ?_ ?_ hi⟩
      · intro x; simpa [List.mem_cons, or_comm] using (hv.mem_iff (a := x))
      · intro y; rw [hid]; constructor
        · exact Or.inl
        · rintro (hy | rfl); exact hy; exact hb
    · let g : MacroForest α β := .cons (.band (.leaf a) b .nil) f
      refine ⟨g, p.insert_spec a b ?_ ?_ ?_ ?_ ?_⟩
      · simpa [g, MacroForest.vertices, MacroTree.vertices] using
          List.nodup_cons.mpr ⟨ha, p.vertices_nodup⟩
      · simpa [g, MacroForest.bandIds, MacroTree.bandIds] using
          List.nodup_cons.mpr ⟨hb, p.names_nodup⟩
      · intro x; simp [g, MacroForest.vertices, MacroTree.vertices, or_comm]
      · intro y; simp [g, MacroForest.bandIds, MacroTree.bandIds, or_comm]
      · intro x y
        simp [g, MacroForest.Incident, MacroTree.Incident, MacroTree.root,
          MacroForest.roots, and_comm, or_comm]

/-- The ordinary simple bipartite incidence graph of a relation. -/
def incidenceGraph (E : α → β → Prop) : SimpleGraph (α ⊕ β) where
  Adj u v := match u, v with
    | .inl a, .inr b => E a b
    | .inr b, .inl a => E a b
    | _, _ => False
  symm := by intro u v; cases u <;> cases v <;> simp
  loopless := ⟨fun u => by cases u <;> simp⟩

/-- A finite forest with an edge has a vertex with exactly one neighbor. -/
theorem finite_forest_has_leaf {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (he : ∃ u v, G.Adj u v) : ∃ u, ∃! v, G.Adj u v := by
  classical
  obtain ⟨u, v, huv⟩ := he
  let C := G.connectedComponentMk u
  have hu : u ∈ C.supp := by simp [C]
  have hv : v ∈ C.supp := C.mem_supp_of_adj_mem_supp hu huv
  letI : Fintype C := Fintype.ofFinite C
  letI : Nontrivial C := ⟨⟨⟨u, hu⟩, ⟨v, hv⟩,
    fun h => huv.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨x, hx⟩ := (hG.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  obtain ⟨y, hxy, hy⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
  refine ⟨x.val, y.val, hxy, ?_⟩
  intro z hxz
  have hz : z ∈ C.supp := C.mem_supp_of_adj_mem_supp x.property hxz
  exact congrArg Subtype.val (hy ⟨z, hz⟩ hxz)

theorem incidence_forest_leaf [Fintype α] [Fintype β] (E : α → β → Prop)
    (hG : (incidenceGraph E).IsAcyclic) (he : ∃ a b, E a b) :
    ∃ a b, E a b ∧ ((∀ b', E a b' → b' = b) ∨ (∀ a', E a' b → a' = a)) := by
  obtain ⟨a₀, b₀, hab⟩ := he
  obtain ⟨u, v, huv, hu⟩ := finite_forest_has_leaf (incidenceGraph E) hG
    ⟨.inl a₀, .inr b₀, hab⟩
  cases u with
  | inl a =>
    cases v with
    | inl a' => exact huv.elim
    | inr b =>
      refine ⟨a, b, huv, Or.inl ?_⟩
      intro b' hb'
      exact Sum.inr.inj (hu (.inr b') hb')
  | inr b =>
    cases v with
    | inr b' => exact huv.elim
    | inl a =>
      refine ⟨a, b, huv, Or.inr ?_⟩
      intro a' ha'
      exact Sum.inl.inj (hu (.inl a') ha')

/-- Extract the rooted presentation by strong induction on the finite edge set. -/
theorem exists_validCore [Fintype α] [Fintype β] (edges : Finset (α × β))
    (hG : (incidenceGraph (fun a b => (a, b) ∈ edges)).IsAcyclic) :
    ∃ f : MacroForest α β, ValidCore (fun a b => (a, b) ∈ edges) f := by
  classical
  revert hG
  refine Finset.strongInductionOn edges ?_
  intro edges ih hG
  by_cases hempty : edges = ∅
  · subst edges
    refine ⟨.nil, ?_⟩
    constructor <;> simp [MacroForest.vertices, MacroForest.bandIds, MacroForest.Incident]
  · obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨a, b, hab, hleaf⟩ := incidence_forest_leaf (fun a b => (a, b) ∈ edges)
      hG ⟨a₀, b₀, hab₀⟩
    let es := edges.erase (a, b)
    have hsmall : es ⊂ edges := Finset.erase_ssubset hab
    have hsub : incidenceGraph (fun x y => (x, y) ∈ es) ≤
        incidenceGraph (fun x y => (x, y) ∈ edges) := by
      intro u v h
      cases u <;> cases v
      · exact h
      · exact Finset.mem_of_mem_erase h
      · exact Finset.mem_of_mem_erase h
      · exact h
    obtain ⟨f, p⟩ := ih es hsmall (hG.anti hsub)
    have hfresh : a ∉ f.vertices ∨ b ∉ f.bandIds := by
      rcases hleaf with hrow | hcol
      · left
        intro ha
        obtain ⟨b', hb'⟩ := (p.vertices_exact a).mp ha
        have heq := hrow b' (Finset.mem_of_mem_erase hb')
        subst b'
        exact (Finset.mem_erase.mp hb').1 rfl
      · right
        intro hb
        obtain ⟨a', ha'⟩ := (p.names_exact b).mp hb
        have heq := hcol a' (Finset.mem_of_mem_erase ha')
        subst a'
        exact (Finset.mem_erase.mp ha').1 rfl
    obtain ⟨g, hg⟩ := p.add_leaf_edge a b hfresh
    have heq : (fun x y => (x, y) ∈ es ∨ (x = a ∧ y = b)) =
        (fun x y => (x, y) ∈ edges) := by
      funext x y
      apply propext
      simp only [es, Finset.mem_erase]
      constructor
      · rintro (⟨_, h⟩ | ⟨rfl, rfl⟩); exact h; exact hab
      · intro h
        by_cases he : x = a ∧ y = b
        · exact Or.inr he
        · exact Or.inl ⟨fun heq => he (Prod.mk.inj heq), h⟩
    exact ⟨g, heq ▸ hg⟩

/-- Every finite bipartite forest has a valid rooted presentation.
No non-alternation conclusion or equivalent layout hypothesis is assumed. -/
theorem forestPresentation_exists [Fintype α] [Fintype β] (E : α → β → Prop)
    (hG : (incidenceGraph E).IsAcyclic) : Nonempty (ForestPresentation E) := by
  classical
  let edges : Finset (α × β) := Finset.univ.filter (fun ab => E ab.1 ab.2)
  have heq : (fun a b => (a, b) ∈ edges) = E := by funext a b; simp [edges]
  obtain ⟨f, p⟩ := exists_validCore edges (by simpa only [heq] using hG)
  have pE : ValidCore E f := heq ▸ p
  let isolated := (Finset.univ.filter (fun b => b ∉ f.bandIds)).toList
  have hiso : ∀ b, b ∈ isolated ↔ b ∉ f.bandIds := by intro b; simp [isolated]
  refine ⟨⟨f, isolated, pE.vertices_nodup, ?_, ?_, pE.incident⟩⟩
  · refine List.nodup_append.mpr ⟨pE.names_nodup, Finset.nodup_toList _, ?_⟩
    intro a ha b hb hab
    subst b
    exact (hiso a).mp hb ha
  · intro b
    by_cases hb : b ∈ f.bandIds
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ ((hiso b).mpr hb)

/-- The full finite bipartite forest macro-band theorem, including isolated vertices. -/
theorem macroBandWord [Fintype α] [Fintype β] (E : α → β → Prop)
    (hG : (incidenceGraph E).IsAcyclic) : Nonempty (MacroLayout E) := by
  obtain ⟨p⟩ := forestPresentation_exists E hG
  exact ⟨p.toLayout⟩

/-- Both gate words use one fixed macro-band order; cap order is chosen afterwards. -/
theorem simultaneous_gate_words [Fintype α] [Fintype β] [DecidableEq β]
    {Z : Type*} [DecidableEq Z] (E : α → β → Prop)
    (hG : (incidenceGraph E).IsAcyclic) (owner : Z → β) (hosts : List Z) :
    ∃ layout : MacroLayout E, ∃ sortedHosts : List Z, sortedHosts.Perm hosts ∧
      CyclicNonAlternating (layout.bands.flatMap Prod.snd) ∧
      CyclicNonAlternating (sortedHosts.map owner ++ (layout.bands.map Prod.fst).reverse) := by
  obtain ⟨layout⟩ := macroBandWord E hG
  obtain ⟨hs, hp, hw⟩ := cap_regrouping (layout.bands.map Prod.fst) owner hosts
    layout.names_nodup (fun z _ => layout.names_complete (owner z))
  exact ⟨layout, hs, hp, cyclicNonAlternating_iff.mpr layout.nonAlternating, hw⟩

section ForestFromBlocks

variable {V ι : Type*}

/-- A simple bipartite cycle has two distinct vertices on either designated side. -/
theorem cycle_two_roots (G : SimpleGraph V) (R : Set V)
    (hbi : ∀ ⦃a b⦄, G.Adj a b →
      (a ∈ R ∧ b ∉ R) ∨ (a ∉ R ∧ b ∈ R))
    {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    ∃ a ∈ p.support, ∃ b ∈ p.support, a ∈ R ∧ b ∈ R ∧ a ≠ b := by
  have hlen := hp.three_le_length
  by_cases hv : v ∈ R
  · have h01 := hbi (p.adj_getVert_succ (i := 0) (by omega))
    have h12 := hbi (p.adj_getVert_succ (i := 1) (by omega))
    simp only [SimpleGraph.Walk.getVert_zero] at h01
    have htwo : p.getVert 2 ∈ R := by tauto
    refine ⟨v, p.start_mem_support, p.getVert 2, p.getVert_mem_support 2, hv, htwo, ?_⟩
    intro heq
    have heq' : p.getVert 0 = p.getVert 2 := by simpa using heq
    have hi := hp.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) heq'
    omega
  · have hs : p.snd ∈ R := by
      have := hbi (p.adj_snd hp.not_nil)
      tauto
    have ht : p.penultimate ∈ R := by
      have := hbi (p.adj_penultimate hp.not_nil)
      tauto
    exact ⟨p.snd, p.getVert_mem_support 1,
      p.penultimate, p.getVert_mem_support (p.length - 1), hs, ht, hp.snd_ne_penultimate⟩

/-- Keep all R–X edges, including bridges, of the ambient graph. -/
def rootCrossGraph (G : SimpleGraph V) (R X : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ((a ∈ R ∧ b ∈ X) ∨ (a ∈ X ∧ b ∈ R))
  symm := by intro a b h; exact ⟨h.1.symm, by tauto⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- All R–X edges form a forest.  The only upstream block API is cycle containment;
the root premise is at-most-one, hence follows from the source's exact-one selection. -/
theorem rootCrossGraph_isAcyclic (G : SimpleGraph V) (R X : Set V)
    (blocks : ι → Set V) (hdis : Disjoint R X)
    (hcover : ∀ ⦃v⦄ (p : G.Walk v v), p.IsCycle →
      ∃ B, ∀ a ∈ p.support, a ∈ blocks B)
    (hroot : ∀ B a, a ∈ blocks B → a ∈ R →
      ∀ b, b ∈ blocks B → b ∈ R → a = b) :
    (rootCrossGraph G R X).IsAcyclic := by
  intro v p hp
  let f : rootCrossGraph G R X →g G := ⟨id, fun h => h.1⟩
  have hmap : (p.map f).IsCycle :=
    (SimpleGraph.Walk.map_isCycle_iff_of_injective (f := f) Function.injective_id).mpr hp
  obtain ⟨B, hB⟩ := hcover (p.map f) hmap
  have hd : ∀ a, a ∈ R → a ∉ X := Set.disjoint_left.mp hdis
  have hbi : ∀ ⦃a b⦄, (rootCrossGraph G R X).Adj a b →
      (a ∈ R ∧ b ∉ R) ∨ (a ∉ R ∧ b ∈ R) := by
    intro a b h
    rcases h.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨ha, fun hbr => hd b hbr hb⟩
    · exact Or.inr ⟨fun har => hd a har ha, hb⟩
  obtain ⟨a, ha, b, hb, har, hbr, hne⟩ := cycle_two_roots _ R hbi p hp
  have haB : a ∈ blocks B := by
    apply hB a
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨a, ha, rfl⟩
  have hbB : b ∈ blocks B := by
    apply hB b
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  exact hne (hroot B a haB har b hbB hbr)

/-- Specialization to the actual maximal blocks defined in `Conj1.Graph`.
Only cycle blocks are constrained, so arbitrary bridges are included. -/
theorem rx_forest [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S R X : Set V) (hRS : R ⊆ S) (hRX : Disjoint R X)
    (hroot : ∀ B : Finset V, IsBlock G B → 3 ≤ B.card →
      ∃! r, r ∈ B ∧ r ∈ S) : (rootCrossGraph G R X).IsAcyclic := by
  let BI := {B : Finset V // IsBlock G B ∧ 3 ≤ B.card}
  apply rootCrossGraph_isAcyclic G R X (fun B : BI => (B.val : Set V)) hRX
  · intro v p hp
    obtain ⟨B, hB, hcard, hsub⟩ := cycle_support_subset_block G p hp
    exact ⟨⟨B, hB, hcard⟩, hsub⟩
  · intro B a ha har b hb hbr
    obtain ⟨r, _, hu⟩ := hroot B.val B.property.1 B.property.2
    exact (hu a ⟨ha, hRS har⟩).trans (hu b ⟨hb, hRS hbr⟩).symm

end ForestFromBlocks

/- Explicit index interface for the forbidden-subsequence definition. -/

theorem pair_get_sublist (w : List α) {i j : ℕ} (hij : i < j) (hj : j < w.length) :
    [w[i]'(by omega), w[j]].Sublist w := by
  induction w generalizing i j with
  | nil => simp at hj
  | cons a w ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        have hm : w[j]'(by simpa using hj) ∈ w := List.getElem_mem _
        simpa using (List.singleton_sublist.mpr hm).cons_cons a
      | succ i =>
        simpa using (ih (i := i) (j := j) (by omega) (by simpa using hj)).cons a

theorem triple_get_sublist (w : List α) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) (hk : k < w.length) :
    [w[i]'(by omega), w[j]'(by omega), w[k]].Sublist w := by
  induction w generalizing i j k with
  | nil => simp at hk
  | cons a w ih =>
    cases j <;> cases k <;> try omega
    rename_i j k
    cases i with
    | zero =>
      simpa using (pair_get_sublist w (i := j) (j := k) (by omega)
        (by simpa using hk)).cons_cons a
    | succ i =>
      simpa using (ih (i := i) (j := j) (k := k) (by omega) (by omega)
        (by simpa using hk)).cons a

theorem four_get_sublist (w : List α) {i j k l : ℕ}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l < w.length) :
    [w[i]'(by omega), w[j]'(by omega), w[k]'(by omega), w[l]].Sublist w := by
  induction w generalizing i j k l with
  | nil => simp at hl
  | cons a w ih =>
    cases j <;> cases k <;> cases l <;> try omega
    rename_i j k l
    cases i with
    | zero =>
      simpa using (triple_get_sublist w (i := j) (j := k) (k := l)
        (by omega) (by omega) (by simpa using hl)).cons_cons a
    | succ i =>
      simpa using (ih (i := i) (j := j) (k := k) (l := l)
        (by omega) (by omega) (by omega) (by simpa using hl)).cons a

end GateWord

/-- The concrete no-i<j<k<l form of non-alternation, for bounded list indices. -/
theorem NonAlternating.indices {w : List α} (h : NonAlternating w)
    {i j k l : Fin w.length} (hij : i < j) (hjk : j < k) (hkl : k < l)
    (hik : w[i.val] = w[k.val]) (hjl : w[j.val] = w[l.val]) :
    w[i.val] = w[j.val] := by
  by_contra hne
  have hs := GateWord.four_get_sublist w hij hjk hkl l.isLt
  exact h _ _ hne (by simpa only [← hik, ← hjl] using hs)

#print axioms GateWord.rx_forest
#print axioms GateWord.ForestPresentation.toLayout
#print axioms GateWord.cap_regrouping
#print axioms GateWord.macroBandWord
#print axioms GateWord.simultaneous_gate_words
#print axioms cyclicNonAlternating_iff

end Conj1
