import Conj1.LetterADetourBoxes

/-! The initial forest complement: disjoint terminal rectangles and obstacle
intervals, including zero-width rectangles, have path-connected complement. -/

noncomputable section

namespace Conj1.LetterA.Detour

theorem ClosedBox.exists_pair_clearance (b c : ClosedBox)
    (hd : Disjoint b.carrier c.carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (b.enlarge ε hε).closed (c.enlarge ε hε).closed := by
  obtain ⟨j, hg | hg⟩ := b.disjoint_iff_gap c |>.mp hd
  · refine ⟨(c.lo j - b.hi j) / 3, by linarith, ?_⟩
    intro ε hε he
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' := (hx j).2
    have hy' := (hy j).1
    change x j ≤ b.hi j + ε at hx'
    change c.lo j - ε ≤ x j at hy'
    linarith
  · refine ⟨(b.lo j - c.hi j) / 3, by linarith, ?_⟩
    intro ε hε he
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hx' := (hx j).1
    have hy' := (hy j).2
    change b.lo j - ε ≤ x j at hx'
    change x j ≤ c.hi j + ε at hy'
    linarith

theorem ClosedBox.exists_point_clearance (b : ClosedBox) (x : PlanePoint)
    (hx : x ∉ b.carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      x ∉ (b.enlarge ε hε).closed := by
  have hex : ∃ j, x j < b.lo j ∨ b.hi j < x j := by
    by_contra hn
    simp only [not_exists, not_or, not_lt] at hn
    exact hx (fun j => ⟨(hn j).1, (hn j).2⟩)
  obtain ⟨j, hj | hj⟩ := hex
  · refine ⟨(b.lo j - x j) / 2, by linarith, ?_⟩
    intro ε hε he hm
    have hm' := (hm j).1
    change b.lo j - ε ≤ x j at hm'
    linarith
  · refine ⟨(x j - b.hi j) / 2, by linarith, ?_⟩
    intro ε hε he hm
    have hm' := (hm j).2
    change x j ≤ b.hi j + ε at hm'
    linarith

theorem exists_disjoint_enlargements {I : Type*} [Fintype I] (b : I → ClosedBox)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).carrier (b j).carrier)
    (x y : PlanePoint) (hx : ∀ i, x ∉ (b i).carrier) (hy : ∀ i, y ∉ (b i).carrier) :
    ∃ ε : ℝ, ∃ hε : 0 < ε,
      (∀ i j, i ≠ j → Disjoint ((b i).enlarge ε hε).closed ((b j).enlarge ε hε).closed) ∧
      (∀ i, x ∉ ((b i).enlarge ε hε).closed) ∧
      (∀ i, y ∉ ((b i).enlarge ε hε).closed) := by
  classical
  let J := {p : I × I // p.1 ≠ p.2}
  have hp (p : J) := (b p.val.1).exists_pair_clearance (b p.val.2)
    (hd _ _ p.property)
  choose d hd₀ hdclear using hp
  obtain ⟨d₀, hd₀pos, hdmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd₀
  choose dx hdx hxclear using (fun i => (b i).exists_point_clearance x (hx i))
  obtain ⟨dx₀, hdx₀, hdxmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound dx hdx
  choose dy hdy hyclear using (fun i => (b i).exists_point_clearance y (hy i))
  obtain ⟨dy₀, hdy₀, hdymin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound dy hdy
  let ε := min d₀ (min dx₀ dy₀)
  have hε : 0 < ε := lt_min hd₀pos (lt_min hdx₀ hdy₀)
  refine ⟨ε, hε, ?_, ?_, ?_⟩
  · intro i j hij
    exact hdclear ⟨(i, j), hij⟩ ε hε ((min_le_left _ _).trans (hdmin ⟨(i, j), hij⟩))
  · intro i
    exact hxclear i ε hε (((min_le_right _ _).trans (min_le_left _ _)).trans (hdxmin i))
  · intro i
    exact hyclear i ε hε (((min_le_right _ _).trans (min_le_right _ _)).trans (hdymin i))

/- -/
theorem joinedIn_closedBoxes_complement {I : Type*} [Fintype I] (b : I → ClosedBox)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).carrier (b j).carrier)
    (x y : PlanePoint) (hx : x ∉ ⋃ i, (b i).carrier) (hy : y ∉ ⋃ i, (b i).carrier) :
    JoinedIn (⋃ i, (b i).carrier)ᶜ x y := by
  have hx' : ∀ i, x ∉ (b i).carrier := fun i hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hy' : ∀ i, y ∉ (b i).carrier := fun i hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨ε, hε, hdisj, hxx, hyy⟩ := exists_disjoint_enlargements b hd x y hx' hy'
  exact joinedIn_complement_of_localPush (fun i => (b i).carrier)
    (fun i => ((b i).enlarge ε hε).closed)
    (fun i => (b i).localPush ε hε) hdisj x y hxx hyy

theorem closedBoxes_complement_pathConnected {I : Type*} [Fintype I] (b : I → ClosedBox)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).carrier (b j).carrier) :
    IsPathConnected (⋃ i, (b i).carrier)ᶜ := by
  apply isPathConnected_iff.mpr
  constructor
  · obtain ⟨R, _, hR⟩ := exists_support_radius (fun i => (b i).hi 0)
    refine ⟨fun _ => R, ?_⟩
    intro hm
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
    have hu := (hi 0).2
    have hh := (le_abs_self ((b i).hi 0)).trans_lt (hR i)
    exact (not_le_of_gt hh) hu
  · intro x hx y hy
    exact joinedIn_closedBoxes_complement b hd x y hx hy

#print axioms exists_disjoint_enlargements
#print axioms joinedIn_closedBoxes_complement
#print axioms closedBoxes_complement_pathConnected

end Conj1.LetterA.Detour

end
