import Conj1.LetterATraceTubes
import Conj1.LetterAIntervalsGuards

/-! Fixed terminal traces can overlap their own local route strokes.  We
group those crossings in the terminal's guard interval before selecting the
common tube width.  Only crossings belonging to different guards must stay
apart. -/

noncomputable section

namespace Conj1.LetterA.Trace

theorem fixed_terminals_and_tubes_isolate {I A : Type*} [Fintype I] [Fintype A]
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j)
    (lo hi site : A → ℝ) (hordered : ∀ a, lo a ≤ hi a)
    (hdisj : ∀ a b, a ≠ b →
      Disjoint (Set.Icc (lo a) (hi a)) (Set.Icc (lo b) (hi b)))
    (hsite : ∀ a, site a ∈ Set.Icc (lo a) (hi a))
    (T : Set ℝ) (hterminal : T ⊆ ⋃ a, Set.Icc (lo a) (hi a))
    (hcross : ∀ i : Crossing x y j c, ∃ a,
      x i.val (other j) ∈ Set.Icc (lo a) (hi a))
    (hpresent : ∀ a, site a ∈ T ∨
      ∃ i : Crossing x y j c, site a = x i.val (other j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Function.Injective (fun a =>
        connectedComponentIn (trace j c (tubeUnion x y ε hε) ∪ T) (site a)) := by
  obtain ⟨d, hd, htrace⟩ := tube_trace_subset_crossings x y j c ha hg
  obtain ⟨e, he, hiso⟩ := finite_guard_isolation lo hi site hordered hdisj hsite
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro ε hε hbound
  apply hiso (trace j c (tubeUnion x y ε hε) ∪ T)
  · intro a
    rcases hp : hpresent a with ht | ⟨i, hi⟩
    · exact Or.inr ht
    · rw [hi]
      exact Or.inl (crossing_mem_tube_trace x y j c ha ε hε i)
  · intro t ht
    rcases ht with ht | ht
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
        (htrace ε hε (hbound.trans (min_le_left _ _)) ht)
      obtain ⟨a, ha⟩ := hcross i
      apply Set.mem_iUnion.mpr
      refine ⟨a, ?_⟩
      have hεe := hbound.trans (min_le_right d e)
      constructor <;> linarith [hi.1, hi.2, ha.1, ha.2]
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hterminal ht)
      apply Set.mem_iUnion.mpr
      refine ⟨a, ?_⟩
      constructor <;> linarith [ha.1, ha.2]

theorem trace_union (j : Fin 2) (c : ℝ) (S T : Set PlanePoint) :
    trace j c (S ∪ T) = trace j c S ∪ trace j c T := rfl

/-- The fixed material may itself be an arbitrary finite union of
terminal rectangles, so overlaps between a tube and its own terminal are
allowed.  The conclusion concerns the actual full planar union. -/
theorem rectangle_terminals_and_tubes_isolate {I A : Type*} [Fintype I] [Fintype A]
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j)
    (lo hi site : A → ℝ) (hordered : ∀ a, lo a ≤ hi a)
    (hdisj : ∀ a b, a ≠ b →
      Disjoint (Set.Icc (lo a) (hi a)) (Set.Icc (lo b) (hi b)))
    (hsite : ∀ a, site a ∈ Set.Icc (lo a) (hi a))
    (rs : List Rect)
    (hterminal : ∀ r ∈ rs, ∀ t, t ∈ trace j c r.closed →
      ∃ a, t ∈ Set.Icc (lo a) (hi a))
    (hcross : ∀ i : Crossing x y j c, ∃ a,
      x i.val (other j) ∈ Set.Icc (lo a) (hi a))
    (hpresent : ∀ a, site a ∈ trace j c (profileSet rs) ∨
      ∃ i : Crossing x y j c, site a = x i.val (other j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Function.Injective (fun a =>
        connectedComponentIn (trace j c (tubeUnion x y ε hε ∪ profileSet rs)) (site a)) := by
  have ht : trace j c (profileSet rs) ⊆ ⋃ a, Set.Icc (lo a) (hi a) := by
    rintro t ⟨r, hr, ht⟩
    exact Set.mem_iUnion.mpr (hterminal r hr t ht)
  simpa only [trace_union] using fixed_terminals_and_tubes_isolate x y j c ha hg
    lo hi site hordered hdisj hsite (trace j c (profileSet rs)) ht hcross hpresent

/-- Distinct route crossings are not needed to isolate the fixed terminal
sites.  All extra crossings get disjoint singleton guards automatically;
crossings inside a terminal's fixed interval stay with that terminal. -/
theorem fixed_terminal_sites_isolated {I A : Type*} [Fintype I] [Fintype A]
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j)
    (lo hi site : A → ℝ) (hordered : ∀ a, lo a ≤ hi a)
    (hdisj : ∀ a b, a ≠ b →
      Disjoint (Set.Icc (lo a) (hi a)) (Set.Icc (lo b) (hi b)))
    (hsite : ∀ a, site a ∈ Set.Icc (lo a) (hi a))
    (T : Set ℝ) (hterminal : T ⊆ ⋃ a, Set.Icc (lo a) (hi a))
    (hpresent : ∀ a, site a ∈ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Function.Injective (fun a =>
        connectedComponentIn (trace j c (tubeUnion x y ε hε) ∪ T) (site a)) := by
  classical
  let P : Finset ℝ := Finset.univ.image
    (fun i : Crossing x y j c => x i.val (other j))
  have hcross : ∀ i : Crossing x y j c, ∃ g : GuardIndex lo hi P,
      x i.val (other j) ∈ Set.Icc (guardLo lo hi P g) (guardHi lo hi P g) := by
    intro i
    exact crossing_covered_by_guards lo hi P (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hguardpresent : ∀ g : GuardIndex lo hi P, guardSite lo hi site P g ∈ T ∨
      ∃ i : Crossing x y j c, guardSite lo hi site P g = x i.val (other j) := by
    intro g
    cases g with
    | inl a => exact Or.inl (hpresent a)
    | inr r =>
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (extraCrossing_mem lo hi P r).1
      exact Or.inr ⟨i, hi.symm⟩
  obtain ⟨δ, hδ, hiso⟩ := fixed_terminals_and_tubes_isolate x y j c ha hg
    (guardLo lo hi P) (guardHi lo hi P) (guardSite lo hi site P)
    (guards_ordered lo hi P hordered) (guards_disjoint lo hi P hdisj)
    (guards_site_mem lo hi site P hsite) T
    (terminal_covered_by_guards lo hi P hterminal) hcross hguardpresent
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound a b heq
  have hab : (Sum.inl a : GuardIndex lo hi P) = Sum.inl b := hiso ε hε hbound heq
  exact Sum.inl.inj hab

#print axioms fixed_terminals_and_tubes_isolate
#print axioms rectangle_terminals_and_tubes_isolate
#print axioms fixed_terminal_sites_isolated

end Conj1.LetterA.Trace
