import Conj1.LetterAModel

/- -/

namespace Conj1.LetterA.Rectilinear

def segment (x y : PlanePoint) : Set PlanePoint :=
  {p | ∀ j, min (x j) (y j) ≤ p j ∧ p j ≤ max (x j) (y j)}

def Aligned (x y : PlanePoint) : Prop := x 0 = y 0 ∨ x 1 = y 1

structure Step (U : Set PlanePoint) (x y : PlanePoint) : Prop where
  aligned : Aligned x y
  contained : segment x y ⊆ U

theorem left_mem_segment (x y : PlanePoint) : x ∈ segment x y :=
  fun _ => ⟨min_le_left _ _, le_max_left _ _⟩

theorem right_mem_segment (x y : PlanePoint) : y ∈ segment x y :=
  fun _ => ⟨min_le_right _ _, le_max_right _ _⟩

theorem segment_symm (x y : PlanePoint) : segment x y = segment y x := by
  ext p
  simp only [segment, Set.mem_setOf_eq, min_comm, max_comm]

theorem Step.symm {U : Set PlanePoint} {x y : PlanePoint} (h : Step U x y) :
    Step U y x := by
  refine ⟨?_, ?_⟩
  · rcases h.aligned with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rw [segment_symm]
    exact h.contained

inductive Reach (U : Set PlanePoint) : PlanePoint → PlanePoint → Prop where
  | refl {x} (hx : x ∈ U) : Reach U x x
  | tail {x y z} (hxy : Reach U x y) (hyz : Step U y z) : Reach U x z

theorem Reach.end_mem {U : Set PlanePoint} {x y : PlanePoint} (h : Reach U x y) :
    y ∈ U := by
  cases h with
  | refl hx => exact hx
  | tail hxy hyz => exact hyz.contained (right_mem_segment _ _)

theorem Reach.start_mem {U : Set PlanePoint} {x y : PlanePoint} (h : Reach U x y) :
    x ∈ U := by
  induction h with
  | refl hx => exact hx
  | tail hxy hyz ih => exact ih

theorem Reach.trans {U : Set PlanePoint} {x y z : PlanePoint}
    (hxy : Reach U x y) (hyz : Reach U y z) : Reach U x z := by
  induction hyz with
  | refl hy => exact hxy
  | tail hzw hstep ih => exact ih.tail hstep

theorem Reach.symm {U : Set PlanePoint} {x y : PlanePoint} (h : Reach U x y) :
    Reach U y x := by
  induction h with
  | refl hx => exact .refl hx
  | @tail y z hxy hyz ih =>
    exact (Reach.tail (.refl (hyz.contained (right_mem_segment _ _))) hyz.symm).trans ih

/-- Sup-metric balls are coordinate boxes, so they contain the entire
coordinate box spanned by any two of their points. -/
theorem segment_subset_ball {c x y : PlanePoint} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r) :
    segment x y ⊆ Metric.ball c r := by
  intro p hp
  apply (dist_pi_lt_iff hr).mpr
  intro j
  have hxj := (dist_pi_lt_iff hr).mp hx j
  have hyj := (dist_pi_lt_iff hr).mp hy j
  rw [Real.dist_eq, abs_lt] at hxj hyj ⊢
  have hlo : c j - r < min (x j) (y j) :=
    lt_min (by linarith [hxj.1]) (by linarith [hyj.1])
  have hhi : max (x j) (y j) < c j + r :=
    max_lt (by linarith [hxj.2]) (by linarith [hyj.2])
  constructor <;> linarith [(hp j).1, (hp j).2]

def bend (x y : PlanePoint) : PlanePoint := fun j => if j = 0 then y 0 else x 1

theorem bend_mem_ball {c x y : PlanePoint} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r) :
    bend x y ∈ Metric.ball c r := by
  apply (dist_pi_lt_iff hr).mpr
  intro j
  fin_cases j
  · simpa [bend] using (dist_pi_lt_iff hr).mp hy 0
  · simpa [bend] using (dist_pi_lt_iff hr).mp hx 1

/-- A two-segment route inside a sufficiently small box. -/
theorem reach_of_ball {U : Set PlanePoint} {c x y : PlanePoint} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r) : Reach U x y := by
  have hb := bend_mem_ball hr hx hy
  have hxb : Step U x (bend x y) :=
    ⟨Or.inr (by simp [bend]), (segment_subset_ball hr hx hb).trans hball⟩
  have hby : Step U (bend x y) y :=
    ⟨Or.inl (by simp [bend]), (segment_subset_ball hr hb hy).trans hball⟩
  exact ((Reach.refl (hball hx)).tail hxb).tail hby

theorem reachable_isOpen {U : Set PlanePoint} (hU : IsOpen U) (x : PlanePoint) :
    IsOpen {y | Reach U x y} := by
  apply Metric.isOpen_iff.mpr
  intro y hy
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU y hy.end_mem
  refine ⟨r, hr, ?_⟩
  intro z hz
  exact hy.trans (reach_of_ball hr hb (Metric.mem_ball_self hr) hz)

theorem unreachable_isOpen {U : Set PlanePoint} (hU : IsOpen U) (x : PlanePoint) :
    IsOpen {y | y ∈ U ∧ ¬ Reach U x y} := by
  apply Metric.isOpen_iff.mpr
  intro y hy
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU y hy.1
  refine ⟨r, hr, ?_⟩
  intro z hz
  refine ⟨hb hz, ?_⟩
  intro hxz
  exact hy.2 (hxz.trans (reach_of_ball hr hb hz (Metric.mem_ball_self hr)))

/-- Every pair of points in a preconnected open planar set is joined by a
finite chain of closed horizontal/vertical segments lying in that set. -/
theorem reach_of_isOpen_isPreconnected {U : Set PlanePoint}
    (hU : IsOpen U) (hc : IsPreconnected U) {x y : PlanePoint}
    (hx : x ∈ U) (hy : y ∈ U) : Reach U x y := by
  classical
  by_contra hnot
  let A : Set PlanePoint := {z | Reach U x z}
  let B : Set PlanePoint := {z | z ∈ U ∧ ¬ Reach U x z}
  have hcover : U ⊆ A ∪ B := by
    intro z hz
    by_cases hr : Reach U x z
    · exact Or.inl hr
    · exact Or.inr ⟨hz, hr⟩
  obtain ⟨z, hzU, hzA, hzB⟩ := hc A B (reachable_isOpen hU x)
    (unreachable_isOpen hU x) hcover ⟨x, hx, Reach.refl hx⟩ ⟨y, hy, hy, hnot⟩
  exact hzB.2 hzA

theorem reach_of_isOpen_isConnected {U : Set PlanePoint}
    (hU : IsOpen U) (hc : IsConnected U) {x y : PlanePoint}
    (hx : x ∈ U) (hy : y ∈ U) : Reach U x y :=
  reach_of_isOpen_isPreconnected hU hc.isPreconnected hx hy

/-- Concrete finite route data. `vertices` lists destinations; the starting
point is separately supplied, including the zero-length route case. -/
inductive Chain (U : Set PlanePoint) : PlanePoint → List PlanePoint → PlanePoint → Prop where
  | nil {x} (hx : x ∈ U) : Chain U x [] x
  | cons {x y z ps} (hxy : Step U x y) (hrest : Chain U y ps z) :
      Chain U x (y :: ps) z

theorem Chain.append_step {U : Set PlanePoint} {x y z : PlanePoint} {ps : List PlanePoint}
    (h : Chain U x ps y) (hyz : Step U y z) : Chain U x (ps ++ [z]) z := by
  induction h with
  | nil hx => exact .cons hyz (.nil (hyz.contained (right_mem_segment _ _)))
  | cons hxy hrest ih => exact .cons hxy (ih hyz)

theorem Reach.exists_chain {U : Set PlanePoint} {x y : PlanePoint} (h : Reach U x y) :
    ∃ ps : List PlanePoint, Chain U x ps y := by
  induction h with
  | refl hx => exact ⟨[], .nil hx⟩
  | tail hyz hzx ih =>
    obtain ⟨ps, hp⟩ := ih
    exact ⟨ps ++ [_], hp.append_step hzx⟩

theorem exists_chain_of_isOpen_isPreconnected {U : Set PlanePoint}
    (hU : IsOpen U) (hc : IsPreconnected U) {x y : PlanePoint}
    (hx : x ∈ U) (hy : y ∈ U) : ∃ ps : List PlanePoint, Chain U x ps y :=
  (reach_of_isOpen_isPreconnected hU hc hx hy).exists_chain

#print axioms reach_of_isOpen_isPreconnected
#print axioms exists_chain_of_isOpen_isPreconnected

end Conj1.LetterA.Rectilinear
