import Conj1.LetterAIntervalsClearance

/-! Construct disjoint trace guards from fixed terminal intervals and any
finite set of route crossings.  Crossings inside a terminal are assigned to
that terminal.  Every remaining crossing gets a singleton guard; repeated
crossing values are automatically identified by the finite set. -/

noncomputable section

namespace Conj1.LetterA.Trace

def extraCrossings {A : Type*} [Fintype A] (lo hi : A → ℝ) (P : Finset ℝ) : Finset ℝ := by
  classical
  exact P.filter (fun r => ∀ a, r ∉ Set.Icc (lo a) (hi a))

abbrev GuardIndex {A : Type*} [Fintype A] (lo hi : A → ℝ) (P : Finset ℝ) :=
  A ⊕ ↥(extraCrossings lo hi P)

def guardLo {A : Type*} [Fintype A] (lo hi : A → ℝ) (P : Finset ℝ) :
    GuardIndex lo hi P → ℝ := Sum.elim lo Subtype.val

def guardHi {A : Type*} [Fintype A] (lo hi : A → ℝ) (P : Finset ℝ) :
    GuardIndex lo hi P → ℝ := Sum.elim hi Subtype.val

def guardSite {A : Type*} [Fintype A] (lo hi site : A → ℝ) (P : Finset ℝ) :
    GuardIndex lo hi P → ℝ := Sum.elim site Subtype.val

theorem extraCrossing_mem {A : Type*} [Fintype A] (lo hi : A → ℝ) (P : Finset ℝ)
    (r : ↥(extraCrossings lo hi P)) : r.val ∈ P ∧ ∀ a, r.val ∉ Set.Icc (lo a) (hi a) := by
  classical
  have hr : r.val ∈ P.filter (fun r => ∀ a, r ∉ Set.Icc (lo a) (hi a)) := r.property
  exact Finset.mem_filter.mp hr

theorem guards_ordered {A : Type*} [Fintype A] (lo hi : A → ℝ) (P : Finset ℝ)
    (hordered : ∀ a, lo a ≤ hi a) :
    ∀ g, guardLo lo hi P g ≤ guardHi lo hi P g := by
  intro g
  cases g with
  | inl a => exact hordered a
  | inr r => exact le_rfl

theorem guards_site_mem {A : Type*} [Fintype A] (lo hi site : A → ℝ) (P : Finset ℝ)
    (hsite : ∀ a, site a ∈ Set.Icc (lo a) (hi a)) :
    ∀ g, guardSite lo hi site P g ∈ Set.Icc (guardLo lo hi P g) (guardHi lo hi P g) := by
  intro g
  cases g with
  | inl a => exact hsite a
  | inr r => exact ⟨le_rfl, le_rfl⟩

theorem guards_disjoint {A : Type*} [Fintype A] (lo hi : A → ℝ) (P : Finset ℝ)
    (hdisj : ∀ a b, a ≠ b → Disjoint (Set.Icc (lo a) (hi a)) (Set.Icc (lo b) (hi b))) :
    ∀ g k : GuardIndex lo hi P, g ≠ k →
      Disjoint (Set.Icc (guardLo lo hi P g) (guardHi lo hi P g))
        (Set.Icc (guardLo lo hi P k) (guardHi lo hi P k)) := by
  intro g k hgk
  cases g with
  | inl a =>
    cases k with
    | inl b => exact hdisj a b (fun h => hgk (congrArg Sum.inl h))
    | inr r =>
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hxr : x = r.val := le_antisymm hy.2 hy.1
      subst x
      exact (extraCrossing_mem lo hi P r).2 a hx
  | inr r =>
    cases k with
    | inl a =>
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hxr : x = r.val := le_antisymm hx.2 hx.1
      subst x
      exact (extraCrossing_mem lo hi P r).2 a hy
    | inr z =>
      apply Set.disjoint_left.mpr
      intro x hx hy
      apply hgk
      apply congrArg Sum.inr
      apply Subtype.ext
      exact (le_antisymm hx.1 hx.2).trans (le_antisymm hy.2 hy.1)

theorem crossing_covered_by_guards {A : Type*} [Fintype A]
    (lo hi : A → ℝ) (P : Finset ℝ) {r : ℝ} (hr : r ∈ P) :
    ∃ g : GuardIndex lo hi P,
      r ∈ Set.Icc (guardLo lo hi P g) (guardHi lo hi P g) := by
  classical
  by_cases hm : ∃ a, r ∈ Set.Icc (lo a) (hi a)
  · obtain ⟨a, ha⟩ := hm
    exact ⟨Sum.inl a, ha⟩
  · have hnot : ∀ a, r ∉ Set.Icc (lo a) (hi a) := by simpa only [not_exists] using hm
    have he : r ∈ extraCrossings lo hi P := Finset.mem_filter.mpr ⟨hr, hnot⟩
    exact ⟨Sum.inr ⟨r, he⟩, le_rfl, le_rfl⟩

theorem terminal_covered_by_guards {A : Type*} [Fintype A]
    (lo hi : A → ℝ) (P : Finset ℝ) {T : Set ℝ}
    (hT : T ⊆ ⋃ a, Set.Icc (lo a) (hi a)) :
    T ⊆ ⋃ g : GuardIndex lo hi P, Set.Icc (guardLo lo hi P g) (guardHi lo hi P g) := by
  intro r hr
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hT hr)
  exact Set.mem_iUnion.mpr ⟨Sum.inl a, ha⟩

#print axioms guards_disjoint
#print axioms crossing_covered_by_guards

end Conj1.LetterA.Trace
