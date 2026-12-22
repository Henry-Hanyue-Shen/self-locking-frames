import Conj1.LetterARectilinearGenericSimple
import Conj1.LetterARectilinearTubes

namespace Conj1.LetterA.Rectilinear

def chainTrace (x : PlanePoint) : List PlanePoint → Set PlanePoint
  | [] => {x}
  | a :: ps => segment x a ∪ chainTrace a ps

def tubeCarrier (ε : ℝ) (hε : 0 < ε) (x : PlanePoint) : List PlanePoint → Set PlanePoint
  | [] => (Trace.tubeRect x x ε hε).closed
  | a :: ps => (Trace.tubeRect x a ε hε).closed ∪ tubeCarrier ε hε a ps

theorem chainTrace_compact (x : PlanePoint) (ps : List PlanePoint) :
    IsCompact (chainTrace x ps) := by
  induction ps generalizing x with
  | nil => exact isCompact_singleton
  | cons a ps ih => exact (segment_compact x a).union (ih a)

theorem tubeCarrier_compact (ε : ℝ) (hε : 0 < ε) (x : PlanePoint) (ps : List PlanePoint) :
    IsCompact (tubeCarrier ε hε x ps) := by
  induction ps generalizing x with
  | nil => exact Leaf.rect_compact _
  | cons a ps ih => exact (Leaf.rect_compact _).union (ih a)

theorem tubeCarrier_near_trace (ε : ℝ) (hε : 0 < ε) (x : PlanePoint) (ps : List PlanePoint)
    {p : PlanePoint} (hp : p ∈ tubeCarrier ε hε x ps) :
    ∃ q ∈ chainTrace x ps, dist q p ≤ ε := by
  induction ps generalizing x with
  | nil =>
    obtain ⟨q, hq, hdist⟩ := tube_near_segment x x ε hε hp
    have hqx : q = x := by
      funext j
      have hj := hq j
      simp only [min_self, max_self] at hj
      exact le_antisymm hj.2 hj.1
    subst q
    exact ⟨x, by simp [chainTrace], hdist⟩
  | cons a ps ih =>
    rcases hp with hp | hp
    · obtain ⟨q, hq, hdist⟩ := tube_near_segment x a ε hε hp
      exact ⟨q, Or.inl hq, hdist⟩
    · obtain ⟨q, hq, hdist⟩ := ih a hp
      exact ⟨q, Or.inr hq, hdist⟩

theorem disjoint_tube_trace_of_disjoint {a b x : PlanePoint} {ps : List PlanePoint}
    (hd : Disjoint (segment a b) (chainTrace x ps)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (Trace.tubeRect a b ε hε).closed (tubeCarrier ε hε x ps) := by
  obtain ⟨r, hr, hg⟩ := Metric.exists_pos_forall_lt_edist (segment_compact a b)
    (chainTrace_compact x ps).isClosed hd
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(r : ℝ) / 3, by positivity, ?_⟩
  intro ε hε hbound
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨u, hu, hup⟩ := tube_near_segment a b ε hε hp
  obtain ⟨v, hv, hvp⟩ := tubeCarrier_near_trace ε hε x ps hq
  have hrlt := hg u hu v hv
  rw [edist_nndist, ENNReal.coe_lt_coe] at hrlt
  have hdist : (r : ℝ) < dist u v := by
    rw [← coe_nndist]
    exact_mod_cast hrlt
  have htri := dist_triangle u p v
  rw [dist_comm p v] at htri
  linarith

theorem Chain.trace_subset {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : Chain U x ps y) : chainTrace x ps ⊆ U := by
  induction h with
  | nil hx => simpa [chainTrace] using hx
  | cons hxa hrest ih => exact Set.union_subset hxa.contained ih

theorem Chain.trace_mem_decomposition {U : Set PlanePoint} {x y p : PlanePoint}
    {ps : List PlanePoint} (h : Chain U x ps y) (hp : p ∈ chainTrace x ps) :
    p = x ∨ ∃ (pre post : List PlanePoint) (a b : PlanePoint),
      ps = pre ++ b :: post ∧ Chain U x pre a ∧ Step U a b ∧ Chain U b post y ∧
        p ∈ segment a b := by
  induction h with
  | nil hx => exact Or.inl (by simpa [chainTrace] using hp)
  | @cons x a y ps hxa hrest ih =>
    rcases hp with hp | hp
    · exact Or.inr ⟨[], ps, x, a, rfl,
        .nil (hxa.contained (left_mem_segment _ _)), hxa, hrest, hp⟩
    · rcases ih hp with hpa | ⟨pre, post, b, c, he, hpref, hbc, hpost, hpmem⟩
      · subst p
        exact Or.inr ⟨[], ps, x, a, rfl,
          .nil (hxa.contained (left_mem_segment _ _)), hxa, hrest, right_mem_segment _ _⟩
      · exact Or.inr ⟨a :: pre, post, b, c, by simp [he], .cons hxa hpref,
          hbc, hpost, hpmem⟩

theorem GenericMinimalChain.tail {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x a y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x (a :: ps) y) : GenericMinimalChain C U a ps y := by
  obtain ⟨hchain, hgood⟩ := h.1
  cases hchain with
  | cons hxa hrest =>
    refine ⟨⟨hrest, fun z hz => hgood z (List.mem_cons_of_mem _ hz)⟩, ?_⟩
    intro qs hq
    have hg : ∀ z ∈ x :: a :: qs, Good C z := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hgood _ (by simp)
      · exact hq.2 z hz
    have hn := h.2 _ ⟨.cons hxa hq.1, hg⟩
    simpa using hn

theorem GenericMinimalChain.head_turn {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x a b y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x (a :: b :: ps) y)
    (hxa : Step U x a) (hab : Step U a b) (hrest : Chain U b ps y) :
    (x 0 = a 0 ∧ a 1 = b 1) ∨ (x 1 = a 1 ∧ a 0 = b 0) := by
  have hno : ¬ Step U x b := by
    intro hxb
    have hg : ∀ z ∈ x :: b :: ps, Good C z := by
      intro z hz
      apply h.1.2 z
      simp only [List.mem_cons] at hz ⊢
      tauto
    have hn := h.2 _ ⟨.cons hxb hrest, hg⟩
    simp only [List.length_cons] at hn
    omega
  rcases hxa.aligned with hx0 | hx1 <;> rcases hab.aligned with ha0 | ha1
  · exact False.elim (hno (hxa.merge_zero hab hx0 ha0))
  · exact Or.inl ⟨hx0, ha1⟩
  · exact Or.inr ⟨hx1, ha0⟩
  · exact False.elim (hno (hxa.merge_one hab hx1 ha1))

theorem GenericMinimalChain.head_disjoint_tail {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x a b y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x (a :: b :: ps) y)
    (hxa : Step U x a) (hab : Step U a b) (hrest : Chain U b ps y) :
    Disjoint (segment x a) (chainTrace b ps) := by
  have hxU := hxa.contained (left_mem_segment _ _)
  have hi := h.adjacent_intersection (pre := []) (.nil hxU) hxa hab hrest
  have habne : a ≠ b := h.segment_nondegenerate (pre := [a])
    (.cons hxa (.nil (hxa.contained (right_mem_segment _ _)))) hrest
  apply Set.disjoint_left.mpr
  intro p hp hpt
  rcases hrest.trace_mem_decomposition hpt with heqp |
      ⟨pre, post, c, d, he, hpref, hcd, hpost, hpmem⟩
  · subst p
    have hbmem : b ∈ segment x a ∩ segment a b := ⟨hp, right_mem_segment _ _⟩
    rw [hi] at hbmem
    exact habne (Set.mem_singleton_iff.mp hbmem).symm
  · have hm : Chain U a (b :: pre) c := .cons hab hpref
    have hh : GenericMinimalChain C U x ([] ++ a :: ((b :: pre) ++ d :: post)) y := by
      simpa [he] using h
    exact Set.disjoint_left.mp
      (hh.nonconsecutive_disjoint (.nil hxU) hxa hm hcd hpost (by simp)) hp hpmem

#print axioms GenericMinimalChain.head_disjoint_tail
#print axioms disjoint_tube_trace_of_disjoint

end Conj1.LetterA.Rectilinear
