import Conj1.LetterARectilinearBridgeChoose

/-! Preserve an explicit unused outgoing port after absorbing a terminal.
The next port is on a face perpendicular to the incoming straight segment. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

def nextGuard (t R : Rect) (y : PlanePoint) (incoming : Fin 2)
    (ht : ∀ k, R.lo k < t.lo k ∧ t.hi k < R.hi k)
    (hy : y ∈ interior t.closed) : Rect where
  lo k := if k = Trace.other incoming then (y k + t.hi k) / 2 else (R.lo k + t.lo k) / 2
  hi k := (t.hi k + R.hi k) / 2
  positive k := by
    have hy' := hy
    rw [GlueGeom.rect_interior_eq_pi] at hy'
    have hytlo := (hy' k (Set.mem_univ k)).1
    have hythi := (hy' k (Set.mem_univ k)).2
    split_ifs <;> linarith [(ht k).1, (ht k).2, t.positive k, (hy' k (Set.mem_univ k)).2]

theorem nextGuard_inside (t R : Rect) (y : PlanePoint) (incoming : Fin 2)
    (ht : ∀ k, R.lo k < t.lo k ∧ t.hi k < R.hi k)
    (hy : y ∈ interior t.closed) :
    (nextGuard t R y incoming ht hy).closed ⊆ interior R.closed := by
  rw [GlueGeom.rect_interior_eq_pi]
  intro p hp k _
  have hp' := hp k
  have hy' := hy
  rw [GlueGeom.rect_interior_eq_pi] at hy'
  have hytlo := (hy' k (Set.mem_univ k)).1
  have hythi := (hy' k (Set.mem_univ k)).2
  dsimp [nextGuard] at hp'
  split_ifs at hp' <;> constructor <;> linarith [(ht k).1, (ht k).2, t.positive k]

theorem nextGuard_past_incoming (t R : Rect) (y : PlanePoint) (incoming : Fin 2)
    (ht : ∀ k, R.lo k < t.lo k ∧ t.hi k < R.hi k)
    (hy : y ∈ interior t.closed) :
    y (Trace.other incoming) < (nextGuard t R y incoming ht hy).lo (Trace.other incoming) := by
  have hy' := hy
  rw [GlueGeom.rect_interior_eq_pi] at hy'
  have hyt := (hy' (Trace.other incoming) (Set.mem_univ _)).2
  simpa [nextGuard] using
    (show y (Trace.other incoming) < (y (Trace.other incoming) + t.hi (Trace.other incoming)) / 2 by linarith)

theorem nextGuard_beyond_terminal (t R : Rect) (y : PlanePoint) (incoming : Fin 2)
    (ht : ∀ k, R.lo k < t.lo k ∧ t.hi k < R.hi k)
    (hy : y ∈ interior t.closed) (k : Fin 2) :
    t.hi k < (nextGuard t R y incoming ht hy).hi k := by
  change t.hi k < (t.hi k + R.hi k) / 2
  linarith [(ht k).2]

theorem nextGuard_has_open_port (t R : Rect) (y : PlanePoint) (incoming : Fin 2)
    (ht : ∀ k, R.lo k < t.lo k ∧ t.hi k < R.hi k)
    (hy : y ∈ interior t.closed) :
    (interior t.closed ∩ interior (nextGuard t R y incoming ht hy).closed).Nonempty := by
  let N := nextGuard t R y incoming ht hy
  let x : PlanePoint := fun k => if k = Trace.other incoming then (N.lo k + t.hi k) / 2
    else (t.lo k + t.hi k) / 2
  have hy' := hy
  rw [GlueGeom.rect_interior_eq_pi] at hy'
  have hN (k : Fin 2) : N.lo k < t.hi k ∧ t.hi k < N.hi k := by
    constructor
    · dsimp [N, nextGuard]
      split_ifs <;> linarith [(ht k).1, (ht k).2, t.positive k,
        (hy' k (Set.mem_univ k)).1, (hy' k (Set.mem_univ k)).2]
    · exact nextGuard_beyond_terminal t R y incoming ht hy k
  refine ⟨x, ?_, ?_⟩
  all_goals rw [GlueGeom.rect_interior_eq_pi]
  · intro k _
    dsimp [x]
    split_ifs with hk
    · have hlo : t.lo k < N.lo k := by
        simpa [N, nextGuard, hk] using
          (show t.lo k < (y k + t.hi k) / 2 by
            linarith [(hy' k (Set.mem_univ k)).1, t.positive k])
      constructor <;> linarith [hN k]
    · constructor <;> linarith [t.positive k]
  · intro k _
    dsimp [x]
    split_ifs with hk
    · constructor <;> linarith [hN k]
    · have hlo : N.lo k < t.lo k := by
        simp only [N, nextGuard, if_neg hk]
        linarith [(ht k).1]
      constructor <;> linarith [hlo, hN k, t.positive k]

/-- The incoming route never enters the reserved perpendicular outgoing
guard, using its exact prescribed straight trace inside the outer zone. -/
theorem nextGuard_disjoint_trace {t R : Rect}
    {y q : PlanePoint} {incoming : Fin 2} {x : PlanePoint} {ps : List PlanePoint}
    (ht : ∀ k, R.lo k < t.lo k ∧ t.hi k < R.hi k) (hy : y ∈ interior t.closed)
    (hport : PositivePort R y q incoming)
    (htrace : chainTrace x ps ∩ R.closed ⊆ segment y q) :
    Disjoint (chainTrace x ps) (nextGuard t R y incoming ht hy).closed := by
  apply Set.disjoint_left.mpr
  intro z hz hzN
  have hzR := interior_subset (nextGuard_inside t R y incoming ht hy hzN)
  have hzseg := htrace ⟨hz, hzR⟩
  have hzeq := hport.transverse_fixed hzseg (Trace.other_ne incoming)
  have hlo := (hzN (Trace.other incoming)).1
  have hgt := nextGuard_past_incoming t R y incoming ht hy
  linarith

theorem nextGuard_avoided_by_tubes {t R : Rect} {y q : PlanePoint}
    {incoming : Fin 2} {x : PlanePoint} {ps : List PlanePoint}
    (ht : ∀ k, R.lo k < t.lo k ∧ t.hi k < R.hi k) (hy : y ∈ interior t.closed)
    (hport : PositivePort R y q incoming)
    (htrace : chainTrace x ps ∩ R.closed ⊆ segment y q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (tubeCarrier ε hε x ps) (nextGuard t R y incoming ht hy).closed :=
  tubeCarrier_avoids_closed (Leaf.rect_compact _).isClosed
    (nextGuard_disjoint_trace ht hy hport htrace)

#print axioms nextGuard_has_open_port
#print axioms nextGuard_avoided_by_tubes

end Conj1.LetterA.Rectilinear
