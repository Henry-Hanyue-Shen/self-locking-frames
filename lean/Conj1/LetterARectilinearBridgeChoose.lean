import Conj1.LetterARectilinearBridgePort

/-! Actual free straight ports of protected rectangular end zones. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem exists_between_avoiding (F : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ t : ℝ, a < t ∧ t < b ∧ t ∉ F := by
  classical
  by_contra hn
  apply Set.Ioo_infinite hab
  apply F.finite_toSet.subset
  intro t ht
  by_contra hnot
  exact hn ⟨t, ht.1, ht.2, hnot⟩

theorem segment_corners_eq_rect (r : Rect) : segment r.lo r.hi = r.closed := by
  ext p
  constructor <;> intro hp j
  · simpa only [min_eq_left (r.positive j).le, max_eq_right (r.positive j).le] using hp j
  · simpa only [min_eq_left (r.positive j).le, max_eq_right (r.positive j).le] using hp j

theorem segment_subset_rect {r : Rect} {x y : PlanePoint} (hx : x ∈ r.closed)
    (hy : y ∈ r.closed) : segment x y ⊆ r.closed := by
  intro p hp j
  exact ⟨(le_min (hx j).1 (hy j).1).trans (hp j).1,
    (hp j).2.trans (max_le (hx j).2 (hy j).2)⟩

/-- A generic interior point of the rectangular zone admits a straight
positive-side departure to a generic point in the actual exterior. The whole
closed departure segment avoids the other closed material. -/
theorem choose_positive_port (C : Fin 2 → Finset ℝ) (r : Rect) (O : Set PlanePoint)
    (hO : IsClosed O) (hsep : Disjoint r.closed O) (x : PlanePoint)
    (hx : x ∈ interior r.closed) (hgx : Good C x) (j : Fin 2) :
    ∃ p : PlanePoint, PositivePort r x p j ∧ Good C p ∧
      p ∈ (r.closed ∪ O)ᶜ ∧ segment x p ⊆ Oᶜ := by
  have hrc : segment r.lo r.hi ⊆ Oᶜ := by
    rw [segment_corners_eq_rect]
    exact fun z hz hzO => Set.disjoint_left.mp hsep hz hzO
  obtain ⟨δ, hδ, hsafe⟩ := tube_subset_open hO.isOpen_compl hrc
  obtain ⟨t, htlo, hthi, htg⟩ := exists_between_avoiding (C j)
    (show r.hi j < r.hi j + δ by linarith)
  let p : PlanePoint := Function.update x j t
  have hpj : p j = t := by simp [p]
  have hpk (k : Fin 2) (hk : k ≠ j) : p k = x k := by simp [p, hk]
  have hport : PositivePort r x p j :=
    ⟨hx, by simpa [hpj] using htlo, fun k hk => (hpk k hk).symm⟩
  have hg : Good C p := by
    intro k
    by_cases hk : k = j
    · subst k
      simpa [p] using htg
    · simpa [hpk k hk] using hgx k
  let R := Trace.tubeRect r.lo r.hi δ hδ
  have hxR : x ∈ R.closed := by
    apply tube_contains_segment r.lo r.hi δ hδ
    rw [segment_corners_eq_rect]
    exact interior_subset hx
  have hpR : p ∈ R.closed := by
    intro k
    change min (r.lo k) (r.hi k) - δ ≤ p k ∧ p k ≤ max (r.lo k) (r.hi k) + δ
    rw [min_eq_left (r.positive k).le, max_eq_right (r.positive k).le]
    by_cases hk : k = j
    · subst k
      rw [hpj]
      constructor <;> linarith [r.positive j]
    · rw [hpk k hk]
      have hxx := (interior_subset hx) k
      constructor <;> linarith [hxx.1, hxx.2]
  have hdep : segment x p ⊆ Oᶜ :=
    (segment_subset_rect hxR hpR).trans (hsafe δ hδ le_rfl)
  refine ⟨p, hport, hg, ?_, hdep⟩
  rintro (hpr | hpO)
  · exact (not_le_of_gt hport.outside) (hpr j).2
  · exact hdep (right_mem_segment x p) hpO

/-- The available generic starting point is itself constructed inside any
nonempty open subset of the protected zone, so it can be confined to a stem
or an unused exposed collar. -/
theorem choose_positive_port_in_open (C : Fin 2 → Finset ℝ) (r : Rect)
    (O A : Set PlanePoint) (hO : IsClosed O) (hsep : Disjoint r.closed O)
    (hA : IsOpen A) (hAnon : A.Nonempty) (hAr : A ⊆ interior r.closed) (j : Fin 2) :
    ∃ x ∈ A, ∃ p : PlanePoint, Good C x ∧ PositivePort r x p j ∧ Good C p ∧
      p ∈ (r.closed ∪ O)ᶜ ∧ segment x p ⊆ Oᶜ := by
  obtain ⟨x, hx, hgx⟩ := exists_good_in_open C hA hAnon
  obtain ⟨p, hp, hgp, he, hs⟩ := choose_positive_port C r O hO hsep x (hAr hx) hgx j
  exact ⟨x, hx, p, hgx, hp, hgp, he, hs⟩

#print axioms choose_positive_port
#print axioms choose_positive_port_in_open

end Conj1.LetterA.Rectilinear
