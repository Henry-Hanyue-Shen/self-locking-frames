import Conj1.LetterARectilinearTubeDisk
import Conj1.LetterAForestSideRays

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem tube_mono (x y : PlanePoint) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (h : ε ≤ η) :
    (Trace.tubeRect x y ε hε).closed ⊆ (Trace.tubeRect x y η hη).closed := by
  intro p hp j
  have hj := hp j
  change min (x j) (y j) - ε ≤ p j ∧ p j ≤ max (x j) (y j) + ε at hj
  change min (x j) (y j) - η ≤ p j ∧ p j ≤ max (x j) (y j) + η
  constructor <;> linarith [hj.1, hj.2]

theorem tube_strict_mono (x y : PlanePoint) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) (h : ε < η) :
    (Trace.tubeRect x y ε hε).closed ⊆ interior (Trace.tubeRect x y η hη).closed := by
  rw [GlueGeom.rect_interior_eq_pi]
  intro p hp j _
  have hj := hp j
  change min (x j) (y j) - ε ≤ p j ∧ p j ≤ max (x j) (y j) + ε at hj
  change min (x j) (y j) - η < p j ∧ p j < max (x j) (y j) + η
  constructor <;> linarith [hj.1, hj.2]

theorem tubeCarrier_mono (x : PlanePoint) (ps : List PlanePoint) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (h : ε ≤ η) :
    tubeCarrier ε hε x ps ⊆ tubeCarrier η hη x ps := by
  induction ps generalizing x with
  | nil => exact tube_mono x x hε hη h
  | cons a ps ih => exact Set.union_subset_union (tube_mono x a hε hη h) (ih a)

/-- A route turn is realized by an ambient homeomorphism supported in the
twice-width tube. The previous straight remainder is fixed by side rays. -/
theorem exists_tube_turn_homeomorph (x a b : PlanePoint) (E : Set PlanePoint)
    (ε : ℝ) (hε : 0 < ε)
    (ht : (x 0 = a 0 ∧ a 1 = b 1) ∨ (x 1 = a 1 ∧ a 0 = b 0))
    (hsep : Disjoint (Trace.tubeRect x a (2 * ε) (by linarith)).closed E) :
    ∃ H : PlanePoint ≃ₜ PlanePoint,
      H '' ((Trace.tubeRect a b ε hε).closed ∪ E) =
        (Trace.tubeRect x a ε hε).closed ∪ ((Trace.tubeRect a b ε hε).closed ∪ E) ∧
      ∀ p ∉ interior (Trace.tubeRect x a (2 * ε) (by linarith)).closed, H p = p := by
  obtain ⟨j, hxj, hab⟩ := turn_exists_axis ht
  let r := Trace.tubeRect a b ε hε
  let s := Trace.tubeRect x a ε hε
  let w := Trace.tubeRect x a (2 * ε) (by linarith)
  let l := a j - ε
  let u := a j + ε
  have hlu : l < u := by dsimp [l, u]; linarith
  let A := Leaf.intervalReplace r j l u hlu
  let F := endRemainder r j l u ∪ E
  have hl : r.lo j ≤ l := sub_le_sub_right (min_le_left _ _) _
  have hu : u ≤ r.hi j := by
    change a j + ε ≤ max (a j) (b j) + ε
    linarith [le_max_left (a j) (b j)]
  have hsl : l ≤ s.lo j := by simp [l, s, Trace.tubeRect, hxj]
  have hsu : s.hi j ≤ u := by simp [u, s, Trace.tubeRect, hxj]
  have hcollar : A.closed ⊆ s.closed := by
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
  have hs : a ∈ interior s.closed := (tube_end_interior x a ε hε).2
  have hA : a ∈ interior A.closed := end_collar_interior r s j l u hlu hsl hsu a
    (tube_end_interior a b ε hε).1 hs
  have hw : a ∈ interior w.closed := (tube_end_interior x a (2 * ε) (by linarith)).2
  have hsw : s.closed ⊆ interior w.closed := tube_strict_mono x a hε (by linarith) (by linarith)
  have hsub : A.closed ∪ s.closed ⊆ interior w.closed :=
    Set.union_subset (hcollar.trans hsw) hsw
  let H := Forest.supportedLeaf A s w a hA hs hw hsub
  have hfixed : ∀ p ∈ F, H p = p := by
    intro p hp
    rcases hp with hp | hp
    · have ho : ∀ k, k ≠ j → A.lo k ≤ p k ∧ p k ≤ A.hi k := by
        intro k hk
        simpa [A, Leaf.intervalReplace, hk] using hp.1 k
      rcases hp.2 with hpj | hpj
      · apply Forest.supportedLeaf_fixed_lower_strip A s w a hA hs hw hsub j
        · simpa [A, Leaf.intervalReplace] using hsl
        · simpa [A, Leaf.intervalReplace] using hpj
        · exact ho
      · apply Forest.supportedLeaf_fixed_upper_strip A s w a hA hs hw hsub j
        · simpa [A, Leaf.intervalReplace] using hsu
        · simpa [A, Leaf.intervalReplace] using hpj
        · exact ho
    · apply Forest.supportedLeaf_fixed_outside A s w a hA hs hw hsub
      intro hwmem
      exact Set.disjoint_left.mp hsep (interior_subset hwmem) hp
  have hsource : A.closed ∪ F = r.closed ∪ E := by
    rw [end_decomposition r j l u hl hlu hu]
    simp only [A, F, Set.union_assoc]
  have htarget : (A.closed ∪ s.closed) ∪ F = s.closed ∪ (r.closed ∪ E) := by
    rw [end_decomposition r j l u hl hlu hu]
    dsimp [A, F]
    ac_rfl
  have himage := Forest.supportedLeaf_image_union A s w a hA hs hw hsub F hfixed
  rw [hsource, htarget] at himage
  exact ⟨H, himage, Forest.supportedLeaf_fixed_outside A s w a hA hs hw hsub⟩

theorem exists_single_tube_homeomorph (x y : PlanePoint) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : PlanePoint ≃ₜ PlanePoint,
      H '' (Trace.tubeRect y y ε hε).closed = (Trace.tubeRect x y ε hε).closed ∧
      ∀ p ∉ interior (Trace.tubeRect x y (2 * ε) (by linarith)).closed, H p = p := by
  let r := Trace.tubeRect y y ε hε
  let s := Trace.tubeRect x y ε hε
  let w := Trace.tubeRect x y (2 * ε) (by linarith)
  have hr : y ∈ interior r.closed := (tube_end_interior y y ε hε).1
  have hs : y ∈ interior s.closed := (tube_end_interior x y ε hε).2
  have hw : y ∈ interior w.closed := (tube_end_interior x y (2 * ε) (by linarith)).2
  have hrs : r.closed ⊆ s.closed := endpoint_square_subset_tube x y ε hε
  have hsw : s.closed ⊆ interior w.closed := tube_strict_mono x y hε (by linarith) (by linarith)
  have hsub : r.closed ∪ s.closed ⊆ interior w.closed := Set.union_subset (hrs.trans hsw) hsw
  let H := Forest.supportedLeaf r s w y hr hs hw hsub
  refine ⟨H, ?_, Forest.supportedLeaf_fixed_outside r s w y hr hs hw hsub⟩
  have hi := Forest.supportedLeaf_image r s w y hr hs hw hsub
  rw [Set.union_eq_right.mpr hrs] at hi
  exact hi

/-- The entire thin route is an ambient image of a square, by an ambient
homeomorphism that fixes every point outside its open routing domain. -/
theorem GenericMinimalChain.exists_supported_tube_homeomorph_in_larger_open
    {C : Fin 2 → Finset ℝ} {U W : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x ps y) (hW : IsOpen W) (hUW : U ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' (Trace.tubeRect y y ε hε).closed = tubeCarrier ε hε x ps ∧
        ∀ p ∉ W, H p = p := by
  induction ps generalizing x with
  | nil =>
    have hxy : x = y := by cases h.1.1; rfl
    subst y
    refine ⟨1, by norm_num, ?_⟩
    intro ε hε hbound
    exact ⟨Homeomorph.refl _, by simp [tubeCarrier], fun _ _ => rfl⟩
  | cons a ps ih =>
    obtain ⟨hxa, hrest⟩ : Step U x a ∧ Chain U a ps y := by
      cases h.1.1 with
      | cons hxa hrest => exact ⟨hxa, hrest⟩
    obtain ⟨δU, hδU, hguard⟩ := tube_subset_open hW (hxa.contained.trans hUW)
    cases ps with
    | nil =>
      have hay : a = y := by cases hrest; rfl
      subst y
      refine ⟨δU / 2, by positivity, ?_⟩
      intro ε hε hbound
      have h2 : 2 * ε ≤ δU := by linarith
      obtain ⟨H, him, hfix⟩ := exists_single_tube_homeomorph x a ε hε
      have hcarrier : tubeCarrier ε hε x [a] = (Trace.tubeRect x a ε hε).closed :=
        Set.union_eq_left.mpr (endpoint_square_subset_tube x a ε hε)
      refine ⟨H, by rwa [hcarrier], ?_⟩
      intro p hp
      apply hfix p
      intro hw
      exact hp (hguard (2 * ε) (by linarith) h2 (interior_subset hw))
    | cons b ps =>
      obtain ⟨hab, hlast⟩ : Step U a b ∧ Chain U b ps y := by
        cases hrest with
        | cons hab hlast => exact ⟨hab, hlast⟩
      obtain ⟨δ₁, hδ₁, htail⟩ := ih h.tail
      obtain ⟨δ₂, hδ₂, hseparate⟩ := disjoint_tube_trace_of_disjoint
        (h.head_disjoint_tail hxa hab hlast)
      refine ⟨min δ₁ (min (δ₂ / 2) (δU / 2)), lt_min hδ₁ (lt_min (by positivity) (by positivity)), ?_⟩
      intro ε hε hbound
      have hε₁ : ε ≤ δ₁ := hbound.trans (min_le_left _ _)
      have hε₂ : 2 * ε ≤ δ₂ := by
        have hh := hbound.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      have hεU : 2 * ε ≤ δU := by
        have hh := hbound.trans ((min_le_right _ _).trans (min_le_right _ _))
        linarith
      obtain ⟨H₁, hi₁, hf₁⟩ := htail ε hε hε₁
      have hsep : Disjoint (Trace.tubeRect x a (2 * ε) (by linarith)).closed
          (tubeCarrier ε hε b ps) :=
        (hseparate (2 * ε) (by linarith) hε₂).mono_right
          (tubeCarrier_mono b ps hε (by linarith) (by linarith))
      obtain ⟨H₂, hi₂, hf₂⟩ := exists_tube_turn_homeomorph x a b (tubeCarrier ε hε b ps)
        ε hε (h.head_turn hxa hab hlast) hsep
      refine ⟨H₁.trans H₂, ?_, ?_⟩
      · have him : (H₁.trans H₂) '' (Trace.tubeRect y y ε hε).closed =
            H₂ '' (H₁ '' (Trace.tubeRect y y ε hε).closed) := by
          ext p
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨H₁ q, ⟨q, hq, rfl⟩, rfl⟩
          · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
            exact ⟨r, hr, rfl⟩
        rw [him, hi₁]
        exact hi₂
      · intro p hp
        change H₂ (H₁ p) = p
        rw [hf₁ p hp]
        apply hf₂ p
        intro hw
        exact hp (hguard (2 * ε) (by linarith) hεU (interior_subset hw))

theorem GenericMinimalChain.exists_supported_tube_homeomorph
    {C : Fin 2 → Finset ℝ} {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C U x ps y) (hU : IsOpen U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' (Trace.tubeRect y y ε hε).closed = tubeCarrier ε hε x ps ∧
        ∀ p ∉ U, H p = p :=
  h.exists_supported_tube_homeomorph_in_larger_open hU Set.Subset.rfl

#print axioms exists_tube_turn_homeomorph
#print axioms GenericMinimalChain.exists_supported_tube_homeomorph

end Conj1.LetterA.Rectilinear
