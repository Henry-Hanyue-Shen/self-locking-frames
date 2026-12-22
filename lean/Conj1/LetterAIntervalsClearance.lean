import Conj1.LetterAIntervals

/-! Finite scalar clearances for generic traces and controlled contact
subintervals.  All positive widths are obtained from the given finite input. -/

noncomputable section

namespace Conj1.LetterA.Trace

theorem intervals_disjoint_iff {l u a b : ℝ} (hlu : l ≤ u) (hab : a ≤ b) :
    Disjoint (Set.Icc l u) (Set.Icc a b) ↔ u < a ∨ b < l := by
  constructor
  · intro hd
    by_contra hn
    push Not at hn
    have hx : max l a ∈ Set.Icc l u := ⟨le_max_left _ _, max_le hlu hn.1⟩
    have hy : max l a ∈ Set.Icc a b := ⟨le_max_right _ _, max_le hn.2 hab⟩
    exact Set.disjoint_left.mp hd hx hy
  · rintro (h | h) <;> apply Set.disjoint_left.mpr <;>
      intro x hx hy <;> rcases hx with ⟨hx0, hx1⟩ <;>
      rcases hy with ⟨hy0, hy1⟩ <;> linarith

theorem interval_pair_widening {l u a b : ℝ} (hlu : l ≤ u) (hab : a ≤ b)
    (hd : Disjoint (Set.Icc l u) (Set.Icc a b)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      Disjoint (Set.Icc (l - ε) (u + ε)) (Set.Icc (a - ε) (b + ε)) := by
  rcases (intervals_disjoint_iff hlu hab).mp hd with h | h
  · refine ⟨(a - u) / 3, by linarith, ?_⟩
    intro ε hε he
    apply (intervals_disjoint_iff (by linarith) (by linarith)).mpr
    exact Or.inl (by linarith)
  · refine ⟨(l - b) / 3, by linarith, ?_⟩
    intro ε hε he
    apply (intervals_disjoint_iff (by linarith) (by linarith)).mpr
    exact Or.inr (by linarith)

theorem finite_interval_widening {I : Type*} [Fintype I]
    (lo hi : I → ℝ) (hordered : ∀ i, lo i ≤ hi i)
    (hdisj : ∀ i k, i ≠ k → Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo k) (hi k))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      ∀ i k, i ≠ k →
        Disjoint (Set.Icc (lo i - ε) (hi i + ε))
          (Set.Icc (lo k - ε) (hi k + ε)) := by
  classical
  let J := {p : I × I // p.1 ≠ p.2}
  have hex (p : J) : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
      Disjoint (Set.Icc (lo p.val.1 - ε) (hi p.val.1 + ε))
        (Set.Icc (lo p.val.2 - ε) (hi p.val.2 + ε)) :=
    interval_pair_widening (hordered _) (hordered _) (hdisj _ _ p.property)
  choose d hd hclear using hex
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  refine ⟨δ, hδ, ?_⟩
  intro ε hε he i k hik
  exact hclear ⟨(i, k), hik⟩ ε hε (he.trans (hmin ⟨(i, k), hik⟩))

theorem finite_site_neighbourhoods {I : Type*} [Fintype I]
    (site : I → ℝ) (hinj : Function.Injective site) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i k, i ≠ k →
      Disjoint (Set.Icc (site i - δ) (site i + δ))
        (Set.Icc (site k - δ) (site k + δ)) := by
  have hdisj : ∀ i k, i ≠ k → Disjoint (Set.Icc (site i) (site i))
      (Set.Icc (site k) (site k)) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro x hx hy
    apply hik
    apply hinj
    exact (le_antisymm hx.1 hx.2).trans (le_antisymm hy.1 hy.2).symm
  obtain ⟨δ, hδ, hclear⟩ := finite_interval_widening site site (fun _ => le_rfl) hdisj
  exact ⟨δ, hδ, hclear δ hδ.le le_rfl⟩

theorem component_subset_of_disjoint_closed_cover {I : Type*} [Finite I]
    (F : I → Set ℝ) (hclosed : ∀ i, IsClosed (F i))
    (hdisj : ∀ i k, i ≠ k → Disjoint (F i) (F k))
    {S : Set ℝ} (hcover : S ⊆ ⋃ i, F i)
    {x : ℝ} (hx : x ∈ S) {i : I} (hxi : x ∈ F i) :
    connectedComponentIn S x ⊆ F i := by
  classical
  let R : Set ℝ := ⋃ k : {k : I // k ≠ i}, F k.val
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun k => hclosed k.val)
  have hsep : Disjoint (F i) R := by
    apply Set.disjoint_left.mpr
    intro z hi hrest
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hrest
    exact Set.disjoint_left.mp (hdisj i k.val (Ne.symm k.property)) hi hk
  have hCR : connectedComponentIn S x ⊆ F i ∪ R := by
    intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover (connectedComponentIn_subset S x hz))
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hk)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hki⟩, hk⟩)
  intro y hy
  by_contra hyi
  have hyR : y ∈ R := (hCR hy).resolve_left hyi
  obtain ⟨z, _, hzi, hzR⟩ := isPreconnected_closed_iff.mp
    isPreconnected_connectedComponentIn (F i) R (hclosed i) hR hCR
      ⟨x, mem_connectedComponentIn hx, hxi⟩ ⟨y, hy, hyR⟩
  exact Set.disjoint_left.mp hsep hzi hzR

/-- Thin neighbourhoods of finitely many distinct crossings isolate every
designated site in its own actual connected trace component.  This quantifies
over arbitrary trace subsets, including traces with extra pieces and seams. -/
theorem finite_sites_isolated_under_thinning {I : Type*} [Fintype I]
    (site : I → ℝ) (hinj : Function.Injective site) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set ℝ,
      (∀ i, site i ∈ S) →
      S ⊆ ⋃ i, Set.Icc (site i - δ) (site i + δ) →
      Function.Injective (fun i => connectedComponentIn S (site i)) := by
  obtain ⟨δ, hδ, hdisj⟩ := finite_site_neighbourhoods site hinj
  refine ⟨δ, hδ, ?_⟩
  intro S hsite hcover i k heq
  dsimp only at heq
  by_contra hik
  have hk : site k ∈ connectedComponentIn S (site i) := by
    rw [heq]
    exact mem_connectedComponentIn (hsite k)
  have hki := component_subset_of_disjoint_closed_cover
    (fun i => Set.Icc (site i - δ) (site i + δ)) (fun _ => isClosed_Icc)
      hdisj hcover (hsite i) (show site i ∈ Set.Icc (site i - δ) (site i + δ)
        from ⟨by linarith, by linarith⟩) hk
  exact Set.disjoint_left.mp (hdisj i k hik) hki
    ⟨by linarith, by linarith⟩

/-- Fixed terminal intervals need not shrink.  Only a small common
widening is chosen, and every future trace contained in those widened guards
has at most one designated terminal site in each component. -/
theorem finite_guard_isolation {I : Type*} [Fintype I]
    (lo hi site : I → ℝ) (hordered : ∀ i, lo i ≤ hi i)
    (hdisj : ∀ i k, i ≠ k → Disjoint (Set.Icc (lo i) (hi i)) (Set.Icc (lo k) (hi k)))
    (hsite : ∀ i, site i ∈ Set.Icc (lo i) (hi i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set ℝ, (∀ i, site i ∈ S) →
      S ⊆ ⋃ i, Set.Icc (lo i - δ) (hi i + δ) →
      Function.Injective (fun i => connectedComponentIn S (site i)) := by
  obtain ⟨δ, hδ, hclear⟩ := finite_interval_widening lo hi hordered hdisj
  have hsep := hclear δ hδ.le le_rfl
  refine ⟨δ, hδ, ?_⟩
  intro S hSin hcover i k heq
  dsimp only at heq
  by_contra hik
  have hk : site k ∈ connectedComponentIn S (site i) := by
    rw [heq]
    exact mem_connectedComponentIn (hSin k)
  have hwide (a : I) : site a ∈ Set.Icc (lo a - δ) (hi a + δ) := by
    constructor <;> linarith [(hsite a).1, (hsite a).2]
  have hki := component_subset_of_disjoint_closed_cover
    (fun a => Set.Icc (lo a - δ) (hi a + δ)) (fun _ => isClosed_Icc)
      hsep hcover (hSin i) (hwide i) hk
  exact Set.disjoint_left.mp (hsep i k hik) hki (hwide k)

/-- A positive subinterval strictly inside a component can be chosen around
any site in its relative interior.  The endpoints are not moved later. -/
theorem exists_contact_subinterval {l u x : ℝ} (hx : l < x ∧ x < u) :
    ∃ a b : ℝ, l < a ∧ a < x ∧ x < b ∧ b < u := by
  refine ⟨(l + x) / 2, (x + u) / 2, ?_⟩
  constructor
  · linarith [hx.1]
  constructor
  · linarith [hx.1]
  constructor <;> linarith [hx.2]

#print axioms finite_interval_widening
#print axioms finite_site_neighbourhoods
#print axioms finite_sites_isolated_under_thinning
#print axioms finite_guard_isolation
#print axioms exists_contact_subinterval

end Conj1.LetterA.Trace
