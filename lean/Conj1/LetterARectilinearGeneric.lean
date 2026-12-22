import Conj1.LetterARectilinearSimple

/-! Finite critical-line avoidance for rectilinear routes. -/

namespace Conj1.LetterA.Rectilinear

def Good (C : Fin 2 → Finset ℝ) (p : PlanePoint) : Prop :=
  ∀ j, p j ∉ C j

theorem exists_good_in_ball (C : Fin 2 → Finset ℝ) (x : PlanePoint)
    {r : ℝ} (hr : 0 < r) : ∃ y ∈ Metric.ball x r, Good C y := by
  classical
  have hex (j : Fin 2) : ∃ t : ℝ, x j - r < t ∧ t < x j + r ∧ t ∉ C j := by
    have hi : (Set.Ioo (x j - r) (x j + r)).Infinite := Set.Ioo_infinite (by linarith)
    by_contra hn
    apply hi
    apply (C j).finite_toSet.subset
    intro t ht
    by_contra hnot
    exact hn ⟨t, ht.1, ht.2, hnot⟩
  choose y hylo hyhi hyg using hex
  refine ⟨y, ?_, hyg⟩
  apply (dist_pi_lt_iff hr).mpr
  intro j
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hylo j, hyhi j]

theorem exists_good_in_open (C : Fin 2 → Finset ℝ) {U : Set PlanePoint}
    (hU : IsOpen U) (hn : U.Nonempty) : ∃ y ∈ U, Good C y := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨y, hy, hg⟩ := exists_good_in_ball C x hr
  exact ⟨y, hb hy, hg⟩

theorem Good.bend {C : Fin 2 → Finset ℝ} {x y : PlanePoint}
    (hx : Good C x) (hy : Good C y) : Good C (bend x y) := by
  intro j
  fin_cases j
  · simpa [bend] using hy 0
  · simpa [bend] using hx 1

inductive GReach (C : Fin 2 → Finset ℝ) (U : Set PlanePoint) :
    PlanePoint → PlanePoint → Prop where
  | refl {x} (hx : x ∈ U) (hg : Good C x) : GReach C U x x
  | tail {x y z} (hxy : GReach C U x y) (hyz : Step U y z) (hg : Good C z) :
      GReach C U x z

theorem GReach.end_good {C : Fin 2 → Finset ℝ} {U : Set PlanePoint} {x y : PlanePoint}
    (h : GReach C U x y) : Good C y := by
  cases h with
  | refl hx hg => exact hg
  | tail hxy hyz hg => exact hg

theorem GReach.trans {C : Fin 2 → Finset ℝ} {U : Set PlanePoint} {x y z : PlanePoint}
    (hxy : GReach C U x y) (hyz : GReach C U y z) : GReach C U x z := by
  induction hyz with
  | refl hy hg => exact hxy
  | tail hyz hzw hg ih => exact ih.tail hzw hg

theorem greach_of_ball {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {c x y : PlanePoint} {r : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ U)
    (hx : x ∈ Metric.ball c r) (hy : y ∈ Metric.ball c r)
    (hgx : Good C x) (hgy : Good C y) : GReach C U x y := by
  have hb := bend_mem_ball hr hx hy
  have hxb : Step U x (bend x y) :=
    ⟨Or.inr (by simp [bend]), (segment_subset_ball hr hx hb).trans hball⟩
  have hby : Step U (bend x y) y :=
    ⟨Or.inl (by simp [bend]), (segment_subset_ball hr hb hy).trans hball⟩
  exact ((GReach.refl (hball hx) hgx).tail hxb (hgx.bend hgy)).tail hby hgy

/-- Extension of generic reachability to nongeneric ambient points through a
whole neighbourhood of generic endpoints. Critical lines are crossed, rather
than deleted from the routing domain. -/
def GenericNeighbourhood (C : Fin 2 → Finset ℝ) (U : Set PlanePoint)
    (x y : PlanePoint) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Metric.ball y r ⊆ U ∧
    ∀ z ∈ Metric.ball y r, Good C z → GReach C U x z

theorem genericNeighbourhood_isOpen (C : Fin 2 → Finset ℝ) (U : Set PlanePoint)
    (x : PlanePoint) : IsOpen {y | GenericNeighbourhood C U x y} := by
  apply Metric.isOpen_iff.mpr
  rintro y ⟨r, hr, hb, hreach⟩
  refine ⟨r, hr, ?_⟩
  intro z hz
  obtain ⟨t, ht, htb⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
  exact ⟨t, ht, htb.trans hb, fun w hw hg => hreach w (htb hw) hg⟩

theorem genericNeighbourhood_compl_isOpen (C : Fin 2 → Finset ℝ) {U : Set PlanePoint}
    (hU : IsOpen U) (x : PlanePoint) :
    IsOpen {y | y ∈ U ∧ ¬ GenericNeighbourhood C U x y} := by
  apply Metric.isOpen_iff.mpr
  intro y hy
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU y hy.1
  refine ⟨r, hr, ?_⟩
  intro z hz
  refine ⟨hb hz, ?_⟩
  rintro ⟨t, ht, htb, hreach⟩
  have hopen : IsOpen (Metric.ball y r ∩ Metric.ball z t) :=
    Metric.isOpen_ball.inter Metric.isOpen_ball
  obtain ⟨w, hw, hgw⟩ := exists_good_in_open C hopen ⟨z, hz, Metric.mem_ball_self ht⟩
  have hxw := hreach w hw.2 hgw
  apply hy.2
  refine ⟨r, hr, hb, ?_⟩
  intro q hq hgq
  exact hxw.trans (greach_of_ball hr hb hw.1 hq hgw hgq)

theorem greach_of_isOpen_isPreconnected {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    (hU : IsOpen U) (hc : IsPreconnected U) {x y : PlanePoint}
    (hx : x ∈ U) (hy : y ∈ U) (hgx : Good C x) (hgy : Good C y) :
    GReach C U x y := by
  classical
  have hxA : GenericNeighbourhood C U x x := by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x hx
    exact ⟨r, hr, hb, fun z hz hg =>
      greach_of_ball hr hb (Metric.mem_ball_self hr) hz hgx hg⟩
  have hyA : GenericNeighbourhood C U x y := by
    by_contra hnot
    let A : Set PlanePoint := {z | GenericNeighbourhood C U x z}
    let B : Set PlanePoint := {z | z ∈ U ∧ ¬ GenericNeighbourhood C U x z}
    have hcover : U ⊆ A ∪ B := by
      intro z hz
      by_cases hg : GenericNeighbourhood C U x z
      · exact Or.inl hg
      · exact Or.inr ⟨hz, hg⟩
    obtain ⟨z, hzU, hzA, hzB⟩ := hc A B (genericNeighbourhood_isOpen C U x)
      (genericNeighbourhood_compl_isOpen C hU x) hcover ⟨x, hx, hxA⟩ ⟨y, hy, hy, hnot⟩
    exact hzB.2 hzA
  obtain ⟨r, hr, hb, hreach⟩ := hyA
  exact hreach y (Metric.mem_ball_self hr) hgy

theorem GReach.exists_chain {C : Fin 2 → Finset ℝ} {U : Set PlanePoint} {x y : PlanePoint}
    (h : GReach C U x y) : ∃ ps, Chain U x ps y ∧ ∀ z ∈ x :: ps, Good C z := by
  induction h with
  | refl hx hg =>
    refine ⟨[], .nil hx, ?_⟩
    intro z hz
    have hz' : z = _ := List.mem_singleton.mp hz
    subst z
    exact hg
  | tail hxy hyz hg ih =>
    obtain ⟨ps, hp, hgood⟩ := ih
    refine ⟨ps ++ [_], hp.append_step hyz, ?_⟩
    intro z hz
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · exact hgood _ (by simp)
    · exact hgood _ (by simp [hz])
    · exact hg

theorem exists_generic_chain_of_isOpen_isPreconnected
    {C : Fin 2 → Finset ℝ} {U : Set PlanePoint} (hU : IsOpen U) (hc : IsPreconnected U)
    {x y : PlanePoint} (hx : x ∈ U) (hy : y ∈ U) (hgx : Good C x) (hgy : Good C y) :
    ∃ ps, Chain U x ps y ∧ ∀ z ∈ x :: ps, Good C z :=
  (greach_of_isOpen_isPreconnected hU hc hx hy hgx hgy).exists_chain

#print axioms greach_of_isOpen_isPreconnected
#print axioms exists_generic_chain_of_isOpen_isPreconnected

end Conj1.LetterA.Rectilinear
