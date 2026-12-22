import Conj1.LetterARectilinearGeneric

namespace Conj1.LetterA.Rectilinear

def GenericChain (C : Fin 2 → Finset ℝ) (U : Set PlanePoint)
    (x : PlanePoint) (ps : List PlanePoint) (y : PlanePoint) : Prop :=
  Chain U x ps y ∧ ∀ z ∈ x :: ps, Good C z

def GenericMinimalChain (C : Fin 2 → Finset ℝ) (U : Set PlanePoint)
    (x : PlanePoint) (ps : List PlanePoint) (y : PlanePoint) : Prop :=
  GenericChain C U x ps y ∧
    ∀ qs, GenericChain C U x qs y → ps.length ≤ qs.length

theorem Chain.end_mem_vertices {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : Chain U x ps y) : y ∈ x :: ps := by
  induction h with
  | nil hx => simp
  | cons hxy hrest ih => exact List.mem_cons_of_mem _ ih

theorem good_prefix_endpoint {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x a : PlanePoint} {pre post : List PlanePoint}
    (hg : ∀ z ∈ x :: (pre ++ post), Good C z) (hp : Chain U x pre a) : Good C a := by
  apply hg
  have ha := hp.end_mem_vertices
  simp only [List.mem_cons, List.mem_append] at ha ⊢
  tauto

theorem exists_generic_minimal_chain {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x y : PlanePoint} (h : GReach C U x y) : ∃ ps, GenericMinimalChain C U x ps y := by
  classical
  obtain ⟨ps, hp, hg⟩ := h.exists_chain
  have hex : ∃ n : ℕ, ∃ qs, GenericChain C U x qs y ∧ qs.length = n :=
    ⟨ps.length, ps, ⟨hp, hg⟩, rfl⟩
  obtain ⟨qs, hq, hlen⟩ := Nat.find_spec hex
  refine ⟨qs, hq, ?_⟩
  intro rs hr
  rw [hlen]
  exact Nat.find_min' hex ⟨rs, hr, rfl⟩

/-- A corner of the intersection of two coordinate boxes. All its coordinates
come from endpoints, which preserves avoidance of every critical value. -/
def intersectionCorner (a b c d : PlanePoint) : PlanePoint :=
  fun j => max (min (a j) (b j)) (min (c j) (d j))

theorem intersectionCorner_mem {a b c d p : PlanePoint}
    (hp : p ∈ segment a b) (hq : p ∈ segment c d) :
    intersectionCorner a b c d ∈ segment a b ∩ segment c d := by
  constructor <;> intro j
  · exact ⟨le_max_left _ _, max_le
      ((hp j).1.trans (hp j).2) ((hq j).1.trans (hp j).2)⟩
  · exact ⟨le_max_right _ _, max_le
      ((hp j).1.trans (hq j).2) ((hq j).1.trans (hq j).2)⟩

theorem Good.intersectionCorner {C : Fin 2 → Finset ℝ} {a b c d : PlanePoint}
    (ha : Good C a) (hb : Good C b) (hc : Good C c) (hd : Good C d) :
    Good C (intersectionCorner a b c d) := by
  intro j
  change max (min (a j) (b j)) (min (c j) (d j)) ∉ C j
  simp only [min_def, max_def]
  split_ifs <;> first | exact ha j | exact hb j | exact hc j | exact hd j

theorem GenericMinimalChain.segment_nondegenerate {C : Fin 2 → Finset ℝ}
    {U : Set PlanePoint} {x y a b : PlanePoint} {pre post : List PlanePoint}
    (hmin : GenericMinimalChain C U x (pre ++ b :: post) y)
    (hpre : Chain U x pre a) (hpost : Chain U b post y) : a ≠ b := by
  intro hab
  subst b
  have hg : ∀ z ∈ x :: (pre ++ post), Good C z := by
    intro z hz
    apply hmin.1.2 z
    simp only [List.mem_cons, List.mem_append] at hz ⊢
    tauto
  have hn := hmin.2 _ ⟨hpre.append hpost, hg⟩
  simp only [List.length_append, List.length_cons] at hn
  omega

theorem GenericMinimalChain.adjacent_intersection {C : Fin 2 → Finset ℝ}
    {U : Set PlanePoint} {x y a b c : PlanePoint} {pre post : List PlanePoint}
    (hmin : GenericMinimalChain C U x (pre ++ b :: c :: post) y)
    (hpre : Chain U x pre a) (hab : Step U a b) (hbc : Step U b c)
    (hpost : Chain U c post y) : segment a b ∩ segment b c = {b} := by
  have hno_merge : ¬ Step U a c := by
    intro hac
    have hs : Chain U x (pre ++ c :: post) y := hpre.append (.cons hac hpost)
    have hg : ∀ z ∈ x :: (pre ++ c :: post), Good C z := by
      intro z hz
      apply hmin.1.2 z
      simp only [List.mem_cons, List.mem_append] at hz ⊢
      tauto
    have hn := hmin.2 _ ⟨hs, hg⟩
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

theorem GenericMinimalChain.nonconsecutive_disjoint {C : Fin 2 → Finset ℝ}
    {U : Set PlanePoint} {x y a b c d : PlanePoint} {pre middle post : List PlanePoint}
    (hmin : GenericMinimalChain C U x (pre ++ b :: (middle ++ d :: post)) y)
    (hpre : Chain U x pre a) (hab : Step U a b)
    (hmid : Chain U b middle c) (hcd : Step U c d)
    (hpost : Chain U d post y) (hmiddle : 0 < middle.length) :
    Disjoint (segment a b) (segment c d) := by
  apply Set.disjoint_left.mpr
  intro q hqab hqcd
  let p := intersectionCorner a b c d
  obtain ⟨hpab, hpcd⟩ := intersectionCorner_mem hqab hqcd
  have ha : Good C a := good_prefix_endpoint hmin.1.2 hpre
  have hb : Good C b := hmin.1.2 b (by simp)
  have hd : Good C d := hmin.1.2 d (by simp)
  have hc : Good C c := by
    apply good_prefix_endpoint (post := d :: post) (U := U) (x := b) _ hmid
    intro z hz
    apply hmin.1.2 z
    simp only [List.mem_cons, List.mem_append] at hz ⊢
    tauto
  have hgp : Good C p := ha.intersectionCorner hb hc hd
  have hap : Step U a p := hab.subsegment (left_mem_segment _ _) hpab
  have hpd : Step U p d := hcd.subsegment hpcd (right_mem_segment _ _)
  have hshort : Chain U x (pre ++ p :: d :: post) y :=
    hpre.append (.cons hap (.cons hpd hpost))
  have hgood : ∀ z ∈ x :: (pre ++ p :: d :: post), Good C z := by
    intro z hz
    simp only [List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | hz | rfl | rfl | hz
    · exact hmin.1.2 _ (by simp)
    · exact hmin.1.2 _ (by simp [hz])
    · exact hgp
    · exact hd
    · exact hmin.1.2 _ (by simp [hz])
  have hn := hmin.2 _ ⟨hshort, hgood⟩
  simp only [List.length_append, List.length_cons] at hn
  omega

theorem GenericMinimalChain.simple {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x y : PlanePoint} {ps : List PlanePoint} (h : GenericMinimalChain C U x ps y) :
    SimpleChain U x ps y := by
  refine ⟨h.1.1, ?_, ?_, ?_⟩
  · intro pre post a b he hpre hpost
    subst ps
    exact h.segment_nondegenerate hpre hpost
  · intro pre post a b c he hpre hab hbc hpost
    subst ps
    exact h.adjacent_intersection hpre hab hbc hpost
  · intro pre middle post a b c d he hpre hab hmid hcd hpost hlength
    subst ps
    exact h.nonconsecutive_disjoint hpre hab hmid hcd hpost hlength

/-- Simple finite rectilinear routes whose corners and constant segment
coordinates avoid all supplied critical coordinate values. -/
theorem exists_generic_simple_chain_of_isOpen_isPreconnected
    {C : Fin 2 → Finset ℝ} {U : Set PlanePoint} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y : PlanePoint} (hx : x ∈ U) (hy : y ∈ U) (hgx : Good C x) (hgy : Good C y) :
    ∃ ps, SimpleChain U x ps y ∧ ∀ z ∈ x :: ps, Good C z := by
  obtain ⟨ps, hp⟩ := exists_generic_minimal_chain
    (greach_of_isOpen_isPreconnected hU hc hx hy hgx hgy)
  exact ⟨ps, hp.simple, hp.1.2⟩

#print axioms exists_generic_simple_chain_of_isOpen_isPreconnected

end Conj1.LetterA.Rectilinear
