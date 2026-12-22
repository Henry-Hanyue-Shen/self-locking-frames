import Conj1.LetterARectilinearTubePath

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem endpoint_square_subset_tube (x y : PlanePoint) (ε : ℝ) (hε : 0 < ε) :
    (Trace.tubeRect y y ε hε).closed ⊆ (Trace.tubeRect x y ε hε).closed := by
  intro p hp j
  have hj := hp j
  simp only [Trace.tubeRect, min_self, max_self] at hj
  change min (x j) (y j) - ε ≤ p j ∧ p j ≤ max (x j) (y j) + ε
  constructor <;> linarith [min_le_right (x j) (y j), le_max_right (x j) (y j), hj.1, hj.2]

theorem turn_exists_axis {x a b : PlanePoint}
    (ht : (x 0 = a 0 ∧ a 1 = b 1) ∨ (x 1 = a 1 ∧ a 0 = b 0)) :
    ∃ j : Fin 2, x j = a j ∧ ∀ k : Fin 2, k ≠ j → a k = b k := by
  rcases ht with ht | ht
  · refine ⟨0, ht.1, ?_⟩
    intro k hk
    fin_cases k
    · exact False.elim (hk rfl)
    · exact ht.2
  · refine ⟨1, ht.1, ?_⟩
    intro k hk
    fin_cases k
    · exact ht.2
    · exact False.elim (hk rfl)

/-- Add a perpendicular tube at the exposed end of an existing tube. Its
square overlap is obtained from the actual endpoint coordinate formulas. -/
theorem tube_turn_disk (x a b : PlanePoint) (E : Set PlanePoint) (ε : ℝ) (hε : 0 < ε)
    (ht : (x 0 = a 0 ∧ a 1 = b 1) ∨ (x 1 = a 1 ∧ a 0 = b 0))
    (hE : IsClosed E) (hsep : Disjoint (Trace.tubeRect x a ε hε).closed E)
    (hdisk : Nonempty (↥((Trace.tubeRect a b ε hε).closed ∪ E) ≃ₜ unitSquare)) :
    Nonempty (↥((Trace.tubeRect x a ε hε).closed ∪
      ((Trace.tubeRect a b ε hε).closed ∪ E)) ≃ₜ unitSquare) := by
  obtain ⟨j, hxj, hab⟩ := turn_exists_axis ht
  let r := Trace.tubeRect a b ε hε
  let s := Trace.tubeRect x a ε hε
  let l := a j - ε
  let u := a j + ε
  have hlu : l < u := by dsimp [l, u]; linarith
  have hl : r.lo j ≤ l := sub_le_sub_right (min_le_left _ _) _
  have hu : u ≤ r.hi j := by
    change a j + ε ≤ max (a j) (b j) + ε
    linarith [le_max_left (a j) (b j)]
  have hsl : l ≤ s.lo j := by simp [l, s, Trace.tubeRect, hxj]
  have hsu : s.hi j ≤ u := by simp [u, s, Trace.tubeRect, hxj]
  have hcollar : (Leaf.intervalReplace r j l u hlu).closed ⊆ s.closed := by
    intro p hp k
    obtain ⟨hpj, hpo⟩ := (Leaf.mem_intervalReplace _ _ _ _ _ _).mp hp
    have hpa : a k - ε ≤ p k ∧ p k ≤ a k + ε := by
      by_cases hk : k = j
      · subst k
        exact hpj
      · have hpk := hpo k hk
        simpa [r, Trace.tubeRect, ← hab k hk] using hpk
    change min (x k) (a k) - ε ≤ p k ∧ p k ≤ max (x k) (a k) + ε
    constructor <;> linarith [hpa.1, hpa.2, min_le_right (x k) (a k), le_max_right (x k) (a k)]
  have hCE : Disjoint (Leaf.intervalReplace r j l u hlu).closed E :=
    hsep.mono_left hcollar
  have hd := end_extension_disk r s E j l u hl hlu hu hsl hsu a
    (tube_end_interior a b ε hε).1 (tube_end_interior x a ε hε).2
    hE hCE hsep hdisk
  change Nonempty (↥(s.closed ∪ (r.closed ∪ E)) ≃ₜ unitSquare)
  rw [Set.union_comm s.closed (r.closed ∪ E)]
  exact hd

/-- An actual generic minimal route has a disk-shaped rectangular tube at
every sufficiently small common width. The quantifier over all smaller
positive widths permits simultaneous choices with obstacle/trace clearances. -/
theorem GenericMinimalChain.exists_tube_disk {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x y : PlanePoint} {ps : List PlanePoint} (h : GenericMinimalChain C U x ps y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Nonempty (↥(tubeCarrier ε hε x ps) ≃ₜ unitSquare) := by
  induction ps generalizing x with
  | nil =>
    refine ⟨1, by norm_num, ?_⟩
    intro ε hε hbound
    exact ⟨rectangleHomeomorphUnitSquare (Trace.tubeRect x x ε hε)⟩
  | cons a ps ih =>
    cases ps with
    | nil =>
      refine ⟨1, by norm_num, ?_⟩
      intro ε hε hbound
      have he : tubeCarrier ε hε x [a] = (Trace.tubeRect x a ε hε).closed := by
        exact Set.union_eq_left.mpr (endpoint_square_subset_tube x a ε hε)
      rw [he]
      exact ⟨rectangleHomeomorphUnitSquare _⟩
    | cons b ps =>
      have htail := h.tail
      obtain ⟨δ₁, hδ₁, hdisk⟩ := ih htail
      obtain ⟨hxa, hab, hrest⟩ :
          Step U x a ∧ Step U a b ∧ Chain U b ps y := by
        cases h.1.1 with
        | cons hxa hrest =>
          cases hrest with
          | cons hab hrest => exact ⟨hxa, hab, hrest⟩
      obtain ⟨δ₂, hδ₂, hdisj⟩ := disjoint_tube_trace_of_disjoint
        (h.head_disjoint_tail hxa hab hrest)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
      intro ε hε hbound
      have hd := hdisk ε hε (hbound.trans (min_le_left _ _))
      have hs := hdisj ε hε (hbound.trans (min_le_right _ _))
      exact tube_turn_disk x a b (tubeCarrier ε hε b ps) ε hε
        (h.head_turn hxa hab hrest) (tubeCarrier_compact ε hε b ps).isClosed hs hd

theorem tubeCarrier_start_interior (ε : ℝ) (hε : 0 < ε) (x : PlanePoint)
    (ps : List PlanePoint) : x ∈ interior (tubeCarrier ε hε x ps) := by
  cases ps with
  | nil => exact (tube_end_interior x x ε hε).1
  | cons a ps => exact interior_mono Set.subset_union_left (tube_end_interior x a ε hε).1

theorem Chain.tubeCarrier_end_interior {U : Set PlanePoint} {x y : PlanePoint}
    {ps : List PlanePoint} (h : Chain U x ps y) (ε : ℝ) (hε : 0 < ε) :
    y ∈ interior (tubeCarrier ε hε x ps) := by
  induction h with
  | nil hx => exact tubeCarrier_start_interior ε hε _ []
  | cons hxa hrest ih => exact interior_mono Set.subset_union_right ih

theorem exists_tube_profile (ε : ℝ) (hε : 0 < ε) (x : PlanePoint) (ps : List PlanePoint) :
    ∃ q : Profile, q.carrier = tubeCarrier ε hε x ps := by
  induction ps generalizing x with
  | nil => exact ⟨GlueGeom.rectangleProfile _, GlueGeom.rectangleProfile_carrier _⟩
  | cons a ps ih =>
    obtain ⟨q, hq⟩ := ih a
    let p := GlueGeom.rectangleProfile (Trace.tubeRect x a ε hε)
    have hp : p.carrier = (Trace.tubeRect x a ε hε).closed :=
      GlueGeom.rectangleProfile_carrier _
    have hov : (interior p.carrier ∩ interior q.carrier).Nonempty := by
      rw [hp, hq]
      exact ⟨a, (tube_end_interior x a ε hε).2, tubeCarrier_start_interior ε hε a ps⟩
    refine ⟨GlueGeom.mergeProfiles p q hov, ?_⟩
    rw [GlueGeom.mergeProfiles_carrier, hp, hq]
    rfl

theorem tubeCarrier_subset_open {U : Set PlanePoint} (hU : IsOpen U)
    {x : PlanePoint} {ps : List PlanePoint} (hs : chainTrace x ps ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      tubeCarrier ε hε x ps ⊆ U := by
  have hd : Disjoint (chainTrace x ps) Uᶜ := Set.disjoint_left.mpr (fun _ hp hn => hn (hs hp))
  obtain ⟨r, hr, hg⟩ := Metric.exists_pos_forall_lt_edist (chainTrace_compact x ps)
    hU.isClosed_compl hd
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(r : ℝ) / 2, by positivity, ?_⟩
  intro ε hε hbound p hp
  by_contra hn
  obtain ⟨q, hq, hqp⟩ := tubeCarrier_near_trace ε hε x ps hp
  have hrlt := hg q hq p hn
  rw [edist_nndist, ENNReal.coe_lt_coe] at hrlt
  have hdist : (r : ℝ) < dist q p := by
    rw [← coe_nndist]
    exact_mod_cast hrlt
  linarith

/-- A finite regular rectangle profile with connected interior, true disk
topology, exact tube carrier, and both route endpoints in relative interior.
Every sufficiently small width works simultaneously with the open obstacle
avoidance constraint. -/
theorem GenericMinimalChain.exists_tube_profile_in_larger_open
    {C : Fin 2 → Finset ℝ} {U W : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x ps y) (hW : IsOpen W) (hUW : U ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ q : Profile, q.carrier = tubeCarrier ε hε x ps ∧ IsSimpleProfile q ∧
        q.carrier ⊆ W ∧ x ∈ interior q.carrier ∧ y ∈ interior q.carrier := by
  obtain ⟨δ₁, hδ₁, hdisk⟩ := h.exists_tube_disk
  obtain ⟨δ₂, hδ₂, hinside⟩ := tubeCarrier_subset_open hW (h.1.1.trace_subset.trans hUW)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ε hε hbound
  obtain ⟨q, hq⟩ := exists_tube_profile ε hε x ps
  refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
  · unfold IsSimpleProfile
    rw [hq]
    exact hdisk ε hε (hbound.trans (min_le_left _ _))
  · rw [hq]
    exact hinside ε hε (hbound.trans (min_le_right _ _))
  · rw [hq]
    exact tubeCarrier_start_interior ε hε x ps
  · rw [hq]
    exact h.1.1.tubeCarrier_end_interior ε hε

theorem GenericMinimalChain.exists_tube_profile_in_open
    {C : Fin 2 → Finset ℝ} {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x ps y) (hU : IsOpen U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ q : Profile, q.carrier = tubeCarrier ε hε x ps ∧ IsSimpleProfile q ∧
        q.carrier ⊆ U ∧ x ∈ interior q.carrier ∧ y ∈ interior q.carrier :=
  h.exists_tube_profile_in_larger_open hU Set.Subset.rfl

#print axioms GenericMinimalChain.exists_tube_disk
#print axioms GenericMinimalChain.exists_tube_profile_in_open

end Conj1.LetterA.Rectilinear
