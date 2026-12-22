import Conj1.LetterAStar
import Conj1.LetterACollar

/-!
# Letter A: constructing an entire finite strip-collar family

The minimal strip has exactly the tooth's interval in one coordinate and
the core's interval in the other. Strict disjointness of those minimal
strips from all other teeth permits a sufficiently small individual widening.
No fixed global margin is imposed. The resulting collars supply the actual
local maps and all fields of `LeafFamily`.
-/

noncomputable section

namespace Conj1.LetterA.Leaf

theorem rect_disjoint_iff_gap (r s : Rect) :
    Disjoint r.closed s.closed ↔ ∃ j, r.hi j < s.lo j ∨ s.hi j < r.lo j := by
  constructor
  · intro hd
    by_contra hn
    simp only [not_exists, not_or, not_lt] at hn
    let p : PlanePoint := fun j => max (r.lo j) (s.lo j)
    have hr : p ∈ r.closed := by
      intro j
      exact ⟨le_max_left _ _, max_le (r.positive j).le (hn j).1⟩
    have hs : p ∈ s.closed := by
      intro j
      exact ⟨le_max_right _ _, max_le (hn j).2 (s.positive j).le⟩
    exact Set.disjoint_left.mp hd hr hs
  · rintro ⟨j, hg | hg⟩
    · apply Set.disjoint_left.mpr
      intro p hp hq
      linarith [(hp j).2, (hq j).1]
    · apply Set.disjoint_left.mpr
      intro p hp hq
      linarith [(hp j).1, (hq j).2]

/-- A positive widening allowance for one obstacle rectangle. The allowance
is stable under taking a smaller positive widening. -/
theorem exists_strip_clearance (r q : Rect) (j : Fin 2) (l u : ℝ) (hlu : l < u)
    (hd : Disjoint (intervalReplace r j l u hlu).closed q.closed) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (intervalReplace r j (l - ε) (u + ε) (by linarith)).closed q.closed := by
  obtain ⟨k, hg⟩ := (rect_disjoint_iff_gap _ _).mp hd
  by_cases hkj : k = j
  · subst k
    rcases hg with hg | hg
    · have hg' : u < q.lo j := by simpa [intervalReplace] using hg
      refine ⟨(q.lo j - u) / 2, by linarith, ?_⟩
      intro ε hε he
      apply (rect_disjoint_iff_gap _ _).mpr
      refine ⟨j, Or.inl ?_⟩
      simp [intervalReplace]
      linarith
    · have hg' : q.hi j < l := by simpa [intervalReplace] using hg
      refine ⟨(l - q.hi j) / 2, by linarith, ?_⟩
      intro ε hε he
      apply (rect_disjoint_iff_gap _ _).mpr
      refine ⟨j, Or.inr ?_⟩
      simp [intervalReplace]
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro ε hε _
    apply (rect_disjoint_iff_gap _ _).mpr
    refine ⟨k, ?_⟩
    simpa [intervalReplace, hkj] using hg

/-- One strip can be widened while staying inside the core and avoiding
every other tooth of the finite family. -/
theorem exists_expanded_strip {I : Type*} [Fintype I]
    (r : Rect) (t : I → Rect) (axis : I → Fin 2) (i : I)
    (hinside : r.lo (axis i) < (t i).lo (axis i) ∧
      (t i).hi (axis i) < r.hi (axis i))
    (hclear : ∀ k, i ≠ k → Disjoint
      (intervalReplace r (axis i) ((t i).lo (axis i)) ((t i).hi (axis i))
        ((t i).positive (axis i))).closed (t k).closed) :
    ∃ ε : ℝ, ∃ hε : 0 < ε,
      r.lo (axis i) < (t i).lo (axis i) - ε ∧
      (t i).hi (axis i) + ε < r.hi (axis i) ∧
      ∀ k, i ≠ k → Disjoint
        (intervalReplace r (axis i) ((t i).lo (axis i) - ε) ((t i).hi (axis i) + ε)
          (by linarith [(t i).positive (axis i)])).closed (t k).closed := by
  classical
  let J := {k : I // i ≠ k}
  have hc : ∀ k : J, ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (intervalReplace r (axis i) ((t i).lo (axis i) - ε)
        ((t i).hi (axis i) + ε) (by linarith [(t i).positive (axis i)])).closed
          (t k.val).closed := by
    intro k
    exact exists_strip_clearance r (t k.val) (axis i) ((t i).lo (axis i))
      ((t i).hi (axis i)) ((t i).positive (axis i)) (hclear k.val k.property)
  choose δ hδ hδclear using hc
  obtain ⟨d, hd, hbound⟩ := BlockTwoNormalCycle.finite_positive_lower_bound δ hδ
  let ε := min d (min (((t i).lo (axis i) - r.lo (axis i)) / 2)
    ((r.hi (axis i) - (t i).hi (axis i)) / 2))
  have hε : 0 < ε := by
    apply lt_min hd
    apply lt_min <;> linarith [hinside.1, hinside.2]
  have helo : ε ≤ ((t i).lo (axis i) - r.lo (axis i)) / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hehi : ε ≤ (r.hi (axis i) - (t i).hi (axis i)) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · linarith [hinside.1]
  · linarith [hinside.2]
  · intro k hik
    exact hδclear ⟨k, hik⟩ ε hε ((min_le_left _ _).trans (hbound ⟨k, hik⟩))

/-- The complete collar family is produced from rectangle overlap and
strict coordinate separation; none of its topological fields is assumed. -/
def stripLeafFamily {I : Type*} [Fintype I]
    (r : Rect) (t : I → Rect) (axis : I → Fin 2)
    (hoverlap : ∀ i, (interior r.closed ∩ interior (t i).closed).Nonempty)
    (hinside : ∀ i, r.lo (axis i) < (t i).lo (axis i) ∧
      (t i).hi (axis i) < r.hi (axis i))
    (hclear : ∀ i k, i ≠ k → Disjoint
      (intervalReplace r (axis i) ((t i).lo (axis i)) ((t i).hi (axis i))
        ((t i).positive (axis i))).closed (t k).closed)
    (hteeth : ∀ i k, i ≠ k → Disjoint (t i).closed (t k).closed) :
    LeafFamily r.closed (fun i => (t i).closed) := by
  classical
  choose ε hε hlo hhi havoid using
    (fun i => exists_expanded_strip r t axis i (hinside i) (hclear i))
  choose o hor hot using hoverlap
  let l i := (t i).lo (axis i) - ε i
  let u i := (t i).hi (axis i) + ε i
  have hlu i : l i < u i := by dsimp [l, u]; linarith [(t i).positive (axis i), hε i]
  have hsl i : l i < (t i).lo (axis i) := by dsimp [l]; linarith [hε i]
  have hsu i : (t i).hi (axis i) < u i := by dsimp [u]; linarith [hε i]
  exact {
    collar := fun i => (intervalReplace r (axis i) (l i) (u i) (hlu i)).closed
    remainder := fun i => stripRemainder r (axis i) (l i) (u i) (hlo i) (hhi i)
    collar_closed := fun _ => (rect_compact _).isClosed
    remainder_closed := fun i => stripRemainder_closed r (axis i) (l i) (u i) (hlo i) (hhi i)
    leaf_closed := fun _ => (rect_compact _).isClosed
    core_split := fun i => (strip_decomposition r (axis i) (l i) (u i) (hlo i) (hlu i) (hhi i)).symm
    local_map := fun i => stripUnionHomeomorph r (t i) (axis i) (l i) (u i) (hlu i)
      (hsl i) (hsu i) (o i) (hor i) (hot i)
    overlap := fun i => strip_overlap_unchanged r (t i) (axis i) (l i) (u i)
      (hlo i) (hlu i) (hhi i) (hsl i) (hsu i)
    fixed_overlap := fun i x hx he => stripUnionHomeomorph_fixes r (t i) (axis i) (l i) (u i)
      (hlo i) (hlu i) (hhi i) (hsl i) (hsu i) (o i) (hor i) (hot i) ⟨x, hx⟩ he
    collar_avoids := fun i k hik => havoid i k hik
    leaves_disjoint := hteeth }

theorem stripFamily_disk {I : Type*} [Fintype I]
    (r : Rect) (t : I → Rect) (axis : I → Fin 2)
    (hoverlap : ∀ i, (interior r.closed ∩ interior (t i).closed).Nonempty)
    (hinside : ∀ i, r.lo (axis i) < (t i).lo (axis i) ∧
      (t i).hi (axis i) < r.hi (axis i))
    (hclear : ∀ i k, i ≠ k → Disjoint
      (intervalReplace r (axis i) ((t i).lo (axis i)) ((t i).hi (axis i))
        ((t i).positive (axis i))).closed (t k).closed)
    (hteeth : ∀ i k, i ≠ k → Disjoint (t i).closed (t k).closed)
    (is : List I) (hnd : is.Nodup) :
    Nonempty (↥(r.closed ∪ leafSet (fun i => (t i).closed) is) ≃ₜ unitSquare) :=
  (stripLeafFamily r t axis hoverlap hinside hclear hteeth).finite_union_disk is
    ⟨rectangleHomeomorphUnitSquare r⟩ hnd

theorem stripFamily_profile_simple {I : Type*} [Fintype I]
    (r : Rect) (t : I → Rect) (axis : I → Fin 2)
    (hoverlap : ∀ i, (interior r.closed ∩ interior (t i).closed).Nonempty)
    (hinside : ∀ i, r.lo (axis i) < (t i).lo (axis i) ∧
      (t i).hi (axis i) < r.hi (axis i))
    (hclear : ∀ i k, i ≠ k → Disjoint
      (intervalReplace r (axis i) ((t i).lo (axis i)) ((t i).hi (axis i))
        ((t i).positive (axis i))).closed (t k).closed)
    (hteeth : ∀ i k, i ≠ k → Disjoint (t i).closed (t k).closed)
    (is : List I) (hnd : is.Nodup) (q : Profile)
    (hcarrier : q.carrier = r.closed ∪ leafSet (fun i => (t i).closed) is) : IsSimpleProfile q := by
  unfold IsSimpleProfile
  rw [hcarrier]
  exact stripFamily_disk r t axis hoverlap hinside hclear hteeth is hnd

#print axioms exists_expanded_strip
#print axioms stripLeafFamily
#print axioms stripFamily_profile_simple

end Conj1.LetterA.Leaf

end
