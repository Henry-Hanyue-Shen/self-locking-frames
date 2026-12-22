import Conj1.LetterARectilinear

/-! Loop removal for finite rectilinear routes, by minimizing their length. -/

namespace Conj1.LetterA.Rectilinear

theorem segment_subsegment {x y p q : PlanePoint}
    (hp : p ∈ segment x y) (hq : q ∈ segment x y) :
    segment p q ⊆ segment x y := by
  intro z hz j
  exact ⟨(le_min (hp j).1 (hq j).1).trans (hz j).1,
    (hz j).2.trans (max_le (hp j).2 (hq j).2)⟩

theorem aligned_subsegment {x y p q : PlanePoint} (ha : Aligned x y)
    (hp : p ∈ segment x y) (hq : q ∈ segment x y) : Aligned p q := by
  rcases ha with ha | ha
  · left
    have hp0 := hp 0
    have hq0 := hq 0
    simp only [ha, min_self, max_self] at hp0 hq0
    exact (le_antisymm hp0.2 hp0.1).trans (le_antisymm hq0.2 hq0.1).symm
  · right
    have hp1 := hp 1
    have hq1 := hq 1
    simp only [ha, min_self, max_self] at hp1 hq1
    exact (le_antisymm hp1.2 hp1.1).trans (le_antisymm hq1.2 hq1.1).symm

theorem Step.subsegment {U : Set PlanePoint} {x y p q : PlanePoint}
    (h : Step U x y) (hp : p ∈ segment x y) (hq : q ∈ segment x y) : Step U p q :=
  ⟨aligned_subsegment h.aligned hp hq, (segment_subsegment hp hq).trans h.contained⟩

theorem Chain.append {U : Set PlanePoint} {x y z : PlanePoint} {ps qs : List PlanePoint}
    (hxy : Chain U x ps y) (hyz : Chain U y qs z) : Chain U x (ps ++ qs) z := by
  induction hxy with
  | nil hx => exact hyz
  | cons hxy hrest ih => exact .cons hxy (ih hyz)

theorem Chain.end_mem {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : Chain U x ps y) : y ∈ U := by
  induction h with
  | nil hx => exact hx
  | cons hxy hrest ih => exact ih

/-- Minimality concerns the actual number of closed axis segments. -/
def MinimalChain (U : Set PlanePoint) (x : PlanePoint) (ps : List PlanePoint)
    (y : PlanePoint) : Prop :=
  Chain U x ps y ∧ ∀ qs : List PlanePoint, Chain U x qs y → ps.length ≤ qs.length

theorem exists_minimal_chain {U : Set PlanePoint} {x y : PlanePoint}
    (h : Reach U x y) : ∃ ps, MinimalChain U x ps y := by
  classical
  obtain ⟨ps, hp⟩ := h.exists_chain
  have hex : ∃ n : ℕ, ∃ qs : List PlanePoint, Chain U x qs y ∧ qs.length = n :=
    ⟨ps.length, ps, hp, rfl⟩
  obtain ⟨qs, hq, hlen⟩ := Nat.find_spec hex
  refine ⟨qs, hq, ?_⟩
  intro rs hr
  rw [hlen]
  exact Nat.find_min' hex ⟨rs, hr, rfl⟩

/-- If two nonconsecutive segments crossed, clipping at their common point
would remove the intervening portion and strictly reduce the segment count.
This applies to whole closed segments, including endpoint contacts. -/
theorem MinimalChain.nonconsecutive_disjoint {U : Set PlanePoint}
    {x y a b c d : PlanePoint} {pre middle post : List PlanePoint}
    (hmin : MinimalChain U x (pre ++ b :: (middle ++ d :: post)) y)
    (hpre : Chain U x pre a) (hab : Step U a b)
    (hmid : Chain U b middle c) (hcd : Step U c d)
    (hpost : Chain U d post y) (hmiddle : 0 < middle.length) :
    Disjoint (segment a b) (segment c d) := by
  apply Set.disjoint_left.mpr
  intro p hpab hpcd
  have hap : Step U a p := hab.subsegment (left_mem_segment _ _) hpab
  have hpd : Step U p d := hcd.subsegment hpcd (right_mem_segment _ _)
  have hshort : Chain U x (pre ++ p :: d :: post) y :=
    hpre.append (.cons hap (.cons hpd hpost))
  have hlen := hmin.2 _ hshort
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- Repeated listed vertices are excluded as well: the intervening walk
could be deleted, while keeping the two unchanged route portions. -/
theorem MinimalChain.no_closed_subchain {U : Set PlanePoint}
    {x y a : PlanePoint} {pre middle post : List PlanePoint}
    (hmin : MinimalChain U x (pre ++ middle ++ post) y)
    (hpre : Chain U x pre a) (hpost : Chain U a post y) : middle = [] := by
  have hlen := hmin.2 _ (hpre.append hpost)
  simp only [List.length_append] at hlen
  have hz : middle.length = 0 := by omega
  exact List.length_eq_zero_iff.mp hz

theorem between_split {a b c t : ℝ} (ht : min a c ≤ t ∧ t ≤ max a c) :
    (min a b ≤ t ∧ t ≤ max a b) ∨ (min b c ≤ t ∧ t ≤ max b c) := by
  rcases le_total a c with hac | hca
  · rw [min_eq_left hac, max_eq_right hac] at ht
    rcases le_total t b with htb | hbt
    · exact Or.inl ⟨(min_le_left _ _).trans ht.1, htb.trans (le_max_right _ _)⟩
    · exact Or.inr ⟨(min_le_left _ _).trans hbt, ht.2.trans (le_max_right _ _)⟩
  · rw [min_eq_right hca, max_eq_left hca] at ht
    rcases le_total t b with htb | hbt
    · exact Or.inr ⟨(min_le_right _ _).trans ht.1, htb.trans (le_max_left _ _)⟩
    · exact Or.inl ⟨(min_le_right _ _).trans hbt, ht.2.trans (le_max_left _ _)⟩

theorem segment_mem_fixed_zero {x y p : PlanePoint} (h : x 0 = y 0) :
    p ∈ segment x y ↔ p 0 = x 0 ∧ min (x 1) (y 1) ≤ p 1 ∧ p 1 ≤ max (x 1) (y 1) := by
  constructor
  · intro hp
    have hp0 := hp 0
    rw [← h, min_self, max_self] at hp0
    exact ⟨le_antisymm hp0.2 hp0.1, hp 1⟩
  · rintro ⟨hp0, hp1⟩ j
    fin_cases j
    · simp [hp0, h]
    · exact hp1

theorem segment_mem_fixed_one {x y p : PlanePoint} (h : x 1 = y 1) :
    p ∈ segment x y ↔ p 1 = x 1 ∧ min (x 0) (y 0) ≤ p 0 ∧ p 0 ≤ max (x 0) (y 0) := by
  constructor
  · intro hp
    have hp1 := hp 1
    rw [← h, min_self, max_self] at hp1
    exact ⟨le_antisymm hp1.2 hp1.1, hp 0⟩
  · rintro ⟨hp1, hp0⟩ j
    fin_cases j
    · exact hp0
    · simp [hp1, h]

theorem Step.merge_zero {U : Set PlanePoint} {a b c : PlanePoint}
    (hab : Step U a b) (hbc : Step U b c) (h0ab : a 0 = b 0) (h0bc : b 0 = c 0) :
    Step U a c := by
  refine ⟨Or.inl (h0ab.trans h0bc), ?_⟩
  intro p hp
  obtain ⟨hp0, hp1⟩ := (segment_mem_fixed_zero (h0ab.trans h0bc)).mp hp
  rcases between_split (b := b 1) hp1 with habp | hbcp
  · exact hab.contained ((segment_mem_fixed_zero h0ab).mpr ⟨hp0, habp⟩)
  · exact hbc.contained ((segment_mem_fixed_zero h0bc).mpr ⟨hp0.trans h0ab, hbcp⟩)

theorem Step.merge_one {U : Set PlanePoint} {a b c : PlanePoint}
    (hab : Step U a b) (hbc : Step U b c) (h1ab : a 1 = b 1) (h1bc : b 1 = c 1) :
    Step U a c := by
  refine ⟨Or.inr (h1ab.trans h1bc), ?_⟩
  intro p hp
  obtain ⟨hp1, hp0⟩ := (segment_mem_fixed_one (h1ab.trans h1bc)).mp hp
  rcases between_split (b := b 0) hp0 with habp | hbcp
  · exact hab.contained ((segment_mem_fixed_one h1ab).mpr ⟨hp1, habp⟩)
  · exact hbc.contained ((segment_mem_fixed_one h1bc).mpr ⟨hp1.trans h1ab, hbcp⟩)

theorem MinimalChain.adjacent_intersection {U : Set PlanePoint}
    {x y a b c : PlanePoint} {pre post : List PlanePoint}
    (hmin : MinimalChain U x (pre ++ b :: c :: post) y)
    (hpre : Chain U x pre a) (hab : Step U a b) (hbc : Step U b c)
    (hpost : Chain U c post y) : segment a b ∩ segment b c = {b} := by
  have hno_merge : ¬ Step U a c := by
    intro hac
    have hs : Chain U x (pre ++ c :: post) y := hpre.append (.cons hac hpost)
    have hn := hmin.2 _ hs
    simp only [List.length_append, List.length_cons] at hn
    omega
  ext p
  constructor
  · rintro ⟨hpab, hpbc⟩
    apply Set.mem_singleton_iff.mpr
    rcases hab.aligned with h0ab | h1ab <;> rcases hbc.aligned with h0bc | h1bc
    · exact False.elim (hno_merge (hab.merge_zero hbc h0ab h0bc))
    · have hp0 := ((segment_mem_fixed_zero h0ab).mp hpab).1
      have hp1 := ((segment_mem_fixed_one h1bc).mp hpbc).1
      funext j
      fin_cases j
      · exact hp0.trans h0ab
      · exact hp1
    · have hp1 := ((segment_mem_fixed_one h1ab).mp hpab).1
      have hp0 := ((segment_mem_fixed_zero h0bc).mp hpbc).1
      funext j
      fin_cases j
      · exact hp0
      · exact hp1.trans h1ab
    · exact False.elim (hno_merge (hab.merge_one hbc h1ab h1bc))
  · rintro rfl
    exact ⟨right_mem_segment _ _, left_mem_segment _ _⟩

theorem MinimalChain.segment_nondegenerate {U : Set PlanePoint}
    {x y a b : PlanePoint} {pre post : List PlanePoint}
    (hmin : MinimalChain U x (pre ++ b :: post) y)
    (hpre : Chain U x pre a) (hpost : Chain U b post y) : a ≠ b := by
  intro hab
  subst b
  have hn := hmin.2 _ (hpre.append hpost)
  simp only [List.length_append, List.length_cons] at hn
  omega

theorem Chain.split_append {U : Set PlanePoint} {x z : PlanePoint}
    {pre post : List PlanePoint} (h : Chain U x (pre ++ post) z) :
    ∃ y, Chain U x pre y ∧ Chain U y post z := by
  induction pre generalizing x with
  | nil =>
    have hx : x ∈ U := by
      cases h with
      | nil hx => exact hx
      | cons hxy hrest => exact hxy.contained (left_mem_segment _ _)
    exact ⟨x, .nil hx, h⟩
  | cons a pre ih =>
    cases h with
    | cons hxa hrest =>
      obtain ⟨y, hpre, hpost⟩ := ih hrest
      exact ⟨y, .cons hxa hpre, hpost⟩

/-- The finite route specification records geometric simplicity directly:
every segment is nondegenerate, adjacent segments share only their joint,
and nonadjacent closed segments are disjoint. All quantified decompositions
are decompositions of the one concrete destination list `ps`. -/
def SimpleChain (U : Set PlanePoint) (x : PlanePoint) (ps : List PlanePoint)
    (y : PlanePoint) : Prop :=
  Chain U x ps y ∧
  (∀ (pre post : List PlanePoint) (a b : PlanePoint), ps = pre ++ b :: post →
    Chain U x pre a → Chain U b post y → a ≠ b) ∧
  (∀ (pre post : List PlanePoint) (a b c : PlanePoint), ps = pre ++ b :: c :: post →
    Chain U x pre a → Step U a b → Step U b c → Chain U c post y →
      segment a b ∩ segment b c = {b}) ∧
  (∀ (pre middle post : List PlanePoint) (a b c d : PlanePoint),
    ps = pre ++ b :: (middle ++ d :: post) → Chain U x pre a → Step U a b →
    Chain U b middle c → Step U c d → Chain U d post y → 0 < middle.length →
      Disjoint (segment a b) (segment c d))

theorem MinimalChain.simple {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : MinimalChain U x ps y) : SimpleChain U x ps y := by
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro pre post a b he hpre hpost
    subst ps
    exact h.segment_nondegenerate hpre hpost
  · intro pre post a b c he hpre hab hbc hpost
    subst ps
    exact h.adjacent_intersection hpre hab hbc hpost
  · intro pre middle post a b c d he hpre hab hmid hcd hpost hlength
    subst ps
    exact h.nonconsecutive_disjoint hpre hab hmid hcd hpost hlength

theorem exists_simple_chain_of_isOpen_isPreconnected {U : Set PlanePoint}
    (hU : IsOpen U) (hc : IsPreconnected U) {x y : PlanePoint}
    (hx : x ∈ U) (hy : y ∈ U) : ∃ ps : List PlanePoint, SimpleChain U x ps y := by
  obtain ⟨ps, hp⟩ := exists_minimal_chain (reach_of_isOpen_isPreconnected hU hc hx hy)
  exact ⟨ps, hp.simple⟩

#print axioms exists_minimal_chain
#print axioms MinimalChain.nonconsecutive_disjoint
#print axioms MinimalChain.no_closed_subchain
#print axioms MinimalChain.adjacent_intersection
#print axioms exists_simple_chain_of_isOpen_isPreconnected

end Conj1.LetterA.Rectilinear
