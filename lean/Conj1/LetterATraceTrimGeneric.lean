import Conj1.LetterATraceTrimProfile

/-! The clipping endpoint conditions are automatic after shrinking a leaf
window. Repeated rectangle endpoints are allowed. A further positive bound
works for every smaller shortening distance, not just a selected distance. -/

noncomputable section

namespace Conj1.LetterA.Trace

theorem exists_small_shift_avoids (a b : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → a + t ≠ b ∧ a - t ≠ b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · refine ⟨(b - a) / 2, by linarith, ?_⟩
    intro t ht hbound
    constructor <;> intro heq <;> linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro t ht hbound
    constructor <;> intro heq <;> linarith
  · refine ⟨(a - b) / 2, by linarith, ?_⟩
    intro t ht hbound
    constructor <;> intro heq <;> linarith

theorem finite_small_shifts_avoid {A : Type*} [Fintype A] (a b : A → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      ∀ i, a i + t ≠ b i ∧ a i - t ≠ b i := by
  choose d hd havoid using (fun i => exists_small_shift_avoids (a i) (b i))
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  exact ⟨δ, hδ, fun t ht hbound i => havoid i t ht (hbound.trans (hmin i))⟩

end Conj1.LetterA.Trace

namespace Conj1.LetterA.Forest.LeafTipZone

variable {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}

theorem exists_generic_window (Z : LeafTipZone q I J) :
    ∃ W : LeafTipZone q I J, W.window.closed ⊆ Z.window.closed ∧
      (∀ r ∈ q.rectangles, ∀ j, W.window.lo j ≠ r.lo j) ∧
      (∀ r ∈ q.rectangles, ∀ j, W.window.hi j ≠ r.hi j) := by
  let A := Fin q.rectangles.length × Fin 2
  let low : Fin 2 → ℝ := fun j => if j = I.axis then I.level else J.lo
  let high : Fin 2 → ℝ := fun j => if j = I.axis then I.level else J.hi
  obtain ⟨d, hd, hlow⟩ := Trace.finite_small_shifts_avoid
    (fun i : A => low i.2) (fun i => (q.rectangles.get i.1).lo i.2)
  obtain ⟨e, he, hhigh⟩ := Trace.finite_small_shifts_avoid
    (fun i : A => high i.2) (fun i => (q.rectangles.get i.1).hi i.2)
  let ε := min Z.depth (min Z.margin (min d e))
  have hε : 0 < ε := lt_min Z.depth_pos (lt_min Z.margin_pos (lt_min hd he))
  have hεd : ε ≤ Z.depth := min_le_left _ _
  have hεm : ε ≤ Z.margin := (min_le_right _ _).trans (min_le_left _ _)
  have hεlow : ε / 2 ≤ d := by
    have hεd' : ε ≤ d := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hεhigh : ε / 2 ≤ e := by
    have hεe' : ε ≤ e := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  refine ⟨Z.shrink ε hε, Z.shrink_window_subset ε hε, ?_, ?_⟩
  · intro r hr j
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    have hh := (hlow (ε / 2) (by positivity) hεlow (i, j)).2
    rw [hi] at hh
    by_cases hj : j = I.axis
    · simpa only [window, shrink, min_eq_right hεd, min_eq_right hεm, if_pos hj, low] using hh
    · simpa only [window, shrink, min_eq_right hεd, min_eq_right hεm, if_neg hj, low] using hh
  · intro r hr j
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    have hh := (hhigh (ε / 2) (by positivity) hεhigh (i, j)).1
    rw [hi] at hh
    by_cases hj : j = I.axis
    · simpa only [window, shrink, min_eq_right hεd, min_eq_right hεm, if_pos hj, high] using hh
    · simpa only [window, shrink, min_eq_right hεd, min_eq_right hεm, if_neg hj, high] using hh

theorem exists_uniform_trim_cut (Z : LeafTipZone q I J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
      h < Z.depth / 4 ∧ ∀ r ∈ q.rectangles, I.level + h ≠ r.hi I.axis := by
  obtain ⟨d, hd, hav⟩ := Trace.finite_small_shifts_avoid
    (fun _ : Fin q.rectangles.length => I.level)
    (fun i => (q.rectangles.get i).hi I.axis)
  refine ⟨min d (Z.depth / 8), lt_min hd (by linarith [Z.depth_pos]), ?_⟩
  intro h hh hbound
  constructor
  · have hb := hbound.trans (min_le_right _ _)
    linarith [Z.depth_pos]
  · intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hr
    simpa only [hi] using (hav h hh (hbound.trans (min_le_left _ _)) i).1

/-- Unconditional local shortening from an actual simple profile and its
literal leaf zone. The output profiles have explicit finite rectangle lists,
remain simple, only delete material, and agree with the old profile outside
the original protection window. -/
theorem exists_uniform_trimmed_profile (Z : LeafTipZone q I J)
    (hsimple : IsSimpleProfile q) :
    ∃ W : LeafTipZone q I J, W.window.closed ⊆ Z.window.closed ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ →
        ∃ q' : Profile, IsSimpleProfile q' ∧ q'.carrier ⊆ q.carrier ∧
          (∀ p ∉ interior Z.window.closed, p ∈ q'.carrier ↔ p ∈ q.carrier) ∧
          (∀ p : PlanePoint, |p I.axis - I.level| < W.depth / 2 →
            J.lo - W.margin / 2 < p (Trace.other I.axis) →
            p (Trace.other I.axis) < J.hi + W.margin / 2 →
            (p ∈ q'.carrier ↔ I.level + h ≤ p I.axis ∧
              J.lo ≤ p (Trace.other I.axis) ∧ p (Trace.other I.axis) ≤ J.hi)) := by
  obtain ⟨W, hW, hlo, hhi⟩ := Z.exists_generic_window
  obtain ⟨δ, hδ, hcut⟩ := W.exists_uniform_trim_cut
  refine ⟨W, hW, δ, hδ, ?_⟩
  intro h hh hbound
  obtain ⟨hdepth, hc⟩ := hcut h hh hbound
  let q' := W.trimmedProfile h hh.le hdepth hc hlo hhi
  have hq' : q'.carrier = W.trimCarrier h hdepth := W.trimmedProfile_carrier _ _ _ _ _ _
  refine ⟨q', W.trimmedProfile_simple hsimple _ _ _ _ _ _, ?_, ?_, ?_⟩
  · rw [hq']
    exact W.trimCarrier_subset h hh.le hdepth
  · intro p hp
    rw [hq']
    exact W.trimCarrier_unchanged_outside h hh.le hdepth
      (fun hwp => hp (interior_mono hW hwp))
  · intro p hn hl hu
    rw [hq']
    exact W.trimCarrier_local_picture h hh.le hdepth p hn hl hu

#print axioms exists_generic_window
#print axioms exists_uniform_trim_cut
#print axioms exists_uniform_trimmed_profile

end Conj1.LetterA.Forest.LeafTipZone

end
