import Conj1.LetterARectilinearBridgeNarrow

/-! Reserve a different narrow port on the same free face of the target.
The port remains inside the incoming obstacle-free guard, but its transverse
coordinate is separated from the entire incoming straight pin. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

def nextNarrowGuard (t R : Rect) (y : PlanePoint) (j : Fin 2)
    (hy : y ∈ interior t.closed) (hyR : y ∈ interior R.closed)
    (ht : t.hi j < R.hi j) : Rect where
  lo i := if i = j then (max (t.lo i) (R.lo i) + y i) / 2
    else (y i + min (t.hi i) (R.hi i)) / 2
  hi i := if i = j then (t.hi i + R.hi i) / 2
    else (y i + 3 * min (t.hi i) (R.hi i)) / 4
  positive i := by
    have hyt := hy
    have hyr := hyR
    rw [GlueGeom.rect_interior_eq_pi] at hyt hyr
    have hl : max (t.lo i) (R.lo i) < y i := max_lt (hyt i (Set.mem_univ i)).1 (hyr i (Set.mem_univ i)).1
    have hh : y i < min (t.hi i) (R.hi i) := lt_min (hyt i (Set.mem_univ i)).2 (hyr i (Set.mem_univ i)).2
    split_ifs with hi
    · subst i
      linarith [(hyt j (Set.mem_univ j)).2]
    · linarith

theorem nextNarrowGuard_geometry (t R : Rect) (y : PlanePoint) (j : Fin 2)
    (hy : y ∈ interior t.closed) (hyR : y ∈ interior R.closed)
    (ht : t.hi j < R.hi j) :
    let N := nextNarrowGuard t R y j hy hyR ht
    N.closed ⊆ interior R.closed ∧ t.hi j < N.hi j ∧
      y (Trace.other j) < N.lo (Trace.other j) ∧
      (interior t.closed ∩ interior N.closed).Nonempty := by
  let N := nextNarrowGuard t R y j hy hyR ht
  have hyt := hy
  have hyr := hyR
  rw [GlueGeom.rect_interior_eq_pi] at hyt hyr
  have hlo (i : Fin 2) : max (t.lo i) (R.lo i) < y i :=
    max_lt (hyt i (Set.mem_univ i)).1 (hyr i (Set.mem_univ i)).1
  have hhi (i : Fin 2) : y i < min (t.hi i) (R.hi i) :=
    lt_min (hyt i (Set.mem_univ i)).2 (hyr i (Set.mem_univ i)).2
  have hnlo (i : Fin 2) : R.lo i < N.lo i ∧ t.lo i < N.lo i := by
    dsimp [N, nextNarrowGuard]
    split_ifs with hi
    · constructor <;> linarith [hlo i, le_max_left (t.lo i) (R.lo i), le_max_right (t.lo i) (R.lo i)]
    · constructor <;> linarith [hhi i, (hyt i (Set.mem_univ i)).1, (hyr i (Set.mem_univ i)).1]
  have hnhi (i : Fin 2) : N.hi i < R.hi i := by
    dsimp [N, nextNarrowGuard]
    split_ifs with hi
    · subst i
      linarith
    · linarith [hhi i, min_le_right (t.hi i) (R.hi i)]
  have hfit (i : Fin 2) (hi : i ≠ j) : N.hi i < t.hi i := by
    dsimp [N, nextNarrowGuard]
    rw [if_neg hi]
    linarith [hhi i, min_le_left (t.hi i) (R.hi i)]
  have hnormal : N.lo j < t.hi j ∧ t.hi j < N.hi j := by
    have hh : (max (t.lo j) (R.lo j) + y j) / 2 < t.hi j ∧
        t.hi j < (t.hi j + R.hi j) / 2 := by
      constructor <;> linarith [hlo j, (hyt j (Set.mem_univ j)).2]
    simpa [N, nextNarrowGuard] using hh
  refine ⟨?_, hnormal.2, ?_, ?_⟩
  · rw [GlueGeom.rect_interior_eq_pi]
    intro z hz i _
    exact ⟨(hnlo i).1.trans_le (hz i).1, (hz i).2.trans_lt (hnhi i)⟩
  · dsimp [N, nextNarrowGuard]
    rw [if_neg (Trace.other_ne j)]
    linarith [hhi (Trace.other j)]
  · let z : PlanePoint := fun i => if i = j then (N.lo i + t.hi i) / 2
        else (N.lo i + N.hi i) / 2
    refine ⟨z, ?_, ?_⟩
    all_goals rw [GlueGeom.rect_interior_eq_pi]
    · intro i _
      dsimp [z]
      split_ifs with hi
      · subst i
        constructor <;> linarith [(hnlo j).2]
      · constructor <;> linarith [(hnlo i).2, N.positive i, hfit i hi]
    · intro i _
      dsimp [z]
      split_ifs with hi
      · subst i
        constructor <;> linarith
      · constructor <;> linarith [N.positive i]

theorem nextNarrowGuard_avoided_by_tubes {t R : Rect} {y q : PlanePoint}
    {j : Fin 2} {x : PlanePoint} {ps : List PlanePoint}
    (hy : y ∈ interior t.closed) (hp : PositivePort R y q j)
    (ht : t.hi j < R.hi j) (htrace : chainTrace x ps ∩ R.closed ⊆ segment y q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (tubeCarrier ε hε x ps) (nextNarrowGuard t R y j hy hp.inside ht).closed := by
  apply tubeCarrier_avoids_closed (Leaf.rect_compact _).isClosed
  obtain ⟨hNR, _, hsep, _⟩ := nextNarrowGuard_geometry t R y j hy hp.inside ht
  apply Set.disjoint_left.mpr
  intro z hz hzN
  have hpin := htrace ⟨hz, interior_subset (hNR hzN)⟩
  have hzeq := hp.transverse_fixed hpin (Trace.other_ne j)
  have hzlo := (hzN (Trace.other j)).1
  linarith

theorem nextNarrowGuard_upper_face (t R : Rect) (y : PlanePoint) (j : Fin 2)
    (hy : y ∈ interior t.closed) (hyR : y ∈ interior R.closed)
    (ht : t.hi j < R.hi j) :
    let N := nextNarrowGuard t R y j hy hyR ht
    (∀ i, t.lo i ≤ N.lo i) ∧ N.lo j < t.hi j ∧
      ∀ i, i ≠ j → N.hi i ≤ t.hi i := by
  let N := nextNarrowGuard t R y j hy hyR ht
  have hyt := hy
  have hyr := hyR
  rw [GlueGeom.rect_interior_eq_pi] at hyt hyr
  have hlo (i : Fin 2) : max (t.lo i) (R.lo i) < y i :=
    max_lt (hyt i (Set.mem_univ i)).1 (hyr i (Set.mem_univ i)).1
  have hhi (i : Fin 2) : y i < min (t.hi i) (R.hi i) :=
    lt_min (hyt i (Set.mem_univ i)).2 (hyr i (Set.mem_univ i)).2
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp [N, nextNarrowGuard]
    split_ifs with hi
    · linarith [hlo i, le_max_left (t.lo i) (R.lo i)]
    · linarith [hhi i, (hyt i (Set.mem_univ i)).1]
  · have hh : (max (t.lo j) (R.lo j) + y j) / 2 < t.hi j := by
      linarith [hlo j, (hyt j (Set.mem_univ j)).2]
    simpa [N, nextNarrowGuard] using hh
  · intro i hi
    dsimp [N, nextNarrowGuard]
    rw [if_neg hi]
    linarith [hhi i, min_le_left (t.hi i) (R.hi i)]

#print axioms nextNarrowGuard_geometry
#print axioms nextNarrowGuard_avoided_by_tubes
#print axioms nextNarrowGuard_upper_face

end Conj1.LetterA.Rectilinear
