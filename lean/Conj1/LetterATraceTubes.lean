import Conj1.LetterATrace
import Conj1.LetterAIntervalsClearance
import Conj1.LetterARectilinear

/- -/

noncomputable section

namespace Conj1.LetterA.Trace

def tubeRect (x y : PlanePoint) (ε : ℝ) (hε : 0 < ε) : Rect where
  lo := fun j => min (x j) (y j) - ε
  hi := fun j => max (x j) (y j) + ε
  positive j := by linarith [(min_le_max : min (x j) (y j) ≤ max (x j) (y j))]

def tubeUnion {I : Type*} (x y : I → PlanePoint) (ε : ℝ) (hε : 0 < ε) : Set PlanePoint :=
  ⋃ i, (tubeRect (x i) (y i) ε hε).closed

def tubeRectangles {I : Type*} [Fintype I]
    (x y : I → PlanePoint) (ε : ℝ) (hε : 0 < ε) : List Rect :=
  Finset.univ.toList.map (fun i => tubeRect (x i) (y i) ε hε)

theorem tubeRectangles_carrier {I : Type*} [Fintype I]
    (x y : I → PlanePoint) (ε : ℝ) (hε : 0 < ε) :
    profileSet (tubeRectangles x y ε hε) = tubeUnion x y ε hε := by
  classical
  ext p
  simp only [profileSet, tubeRectangles, tubeUnion, Set.mem_setOf_eq, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and, Set.mem_iUnion]
  aesop

def Crossing {I : Type*} (x y : I → PlanePoint) (j : Fin 2) (c : ℝ) :=
  {i : I // min (x i j) (y i j) < c ∧ c < max (x i j) (y i j)}

instance crossingFintype {I : Type*} [Fintype I]
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ) : Fintype (Crossing x y j c) := by
  classical
  unfold Crossing
  infer_instance

theorem aligned_other_eq {x y : PlanePoint} {j : Fin 2}
    (ha : Rectilinear.Aligned x y) (hj : x j ≠ y j) :
    x (other j) = y (other j) := by
  fin_cases j
  · change x 1 = y 1
    exact ha.resolve_left hj
  · change x 0 = y 0
    exact ha.resolve_right hj

theorem crossing_other_eq {I : Type*} (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i)) (i : Crossing x y j c) :
    x i.val (other j) = y i.val (other j) := by
  apply aligned_other_eq (ha i.val)
  intro heq
  have h := i.property
  simp [heq] at h
  linarith [h.1, h.2]

theorem crossing_mem_segment {I : Type*} (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i)) (i : Crossing x y j c) :
    linePoint j c (x i.val (other j)) ∈ Rectilinear.segment (x i.val) (y i.val) := by
  intro k
  rcases eq_fixed_or_other j k with hkj | hkj
  · subst k
    simp only [linePoint_fixed]
    exact ⟨i.property.1.le, i.property.2.le⟩
  · subst k
    simp only [linePoint_other]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- For a geometric forest or simple route, distinct edges meet only at
vertices.  If the vertices avoid the critical line then all crossings of that
line are automatically distinct; their scalar ordering is unrestricted. -/
theorem generic_crossings_injective_of_endpoint_intersections {I : Type*}
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j)
    (hshared : ∀ i k, i ≠ k → ∀ p ∈ Rectilinear.segment (x i) (y i),
      p ∈ Rectilinear.segment (x k) (y k) → p = x i ∨ p = y i) :
    Function.Injective (fun i : Crossing x y j c => x i.val (other j)) := by
  intro i k heq
  apply Subtype.ext
  by_contra hik
  dsimp only at heq
  have hi := crossing_mem_segment x y j c ha i
  have hk := crossing_mem_segment x y j c ha k
  rw [← heq] at hk
  rcases hshared i.val k.val hik _ hi hk with hp | hp
  · apply (hg i.val).1
    simpa only [linePoint_fixed] using congrFun hp j
  · apply (hg i.val).2
    simpa only [linePoint_fixed] using congrFun hp j

theorem within_expanded_interval_of_endpoint_clearance {a b c η : ℝ}
    (ha : η < |c - a|) (hb : η < |c - b|)
    (hlo : min a b - η ≤ c) (hhi : c ≤ max a b + η) :
    min a b < c ∧ c < max a b := by
  have hm : η < |c - min a b| := by
    rcases le_total a b with h | h
    · simpa [min_eq_left h] using ha
    · simpa [min_eq_right h] using hb
  have hM : η < |c - max a b| := by
    rcases le_total a b with h | h
    · simpa [max_eq_right h] using hb
    · simpa [max_eq_left h] using ha
  constructor
  · by_contra hn
    have hn' := le_of_not_gt hn
    rw [abs_of_nonpos (by linarith : c - min a b ≤ 0)] at hm
    linarith
  · by_contra hn
    have hn' := le_of_not_gt hn
    rw [abs_of_nonneg (by linarith : 0 ≤ c - max a b)] at hM
    linarith

theorem finite_endpoint_clearance {I : Type*} [Fintype I]
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i,
      δ < |c - x i j| ∧ δ < |c - y i j| := by
  let d (i : I) := min |c - x i j| |c - y i j| / 2
  have hd : ∀ i, 0 < d i := by
    intro i
    exact div_pos (lt_min (abs_pos.mpr (sub_ne_zero.mpr (hg i).1))
      (abs_pos.mpr (sub_ne_zero.mpr (hg i).2))) (by norm_num)
  obtain ⟨δ, hδ, hbound⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  refine ⟨δ, hδ, ?_⟩
  intro i
  have hmin0 := min_le_left |c - x i j| |c - y i j|
  have hmin1 := min_le_right |c - x i j| |c - y i j|
  have hb := hbound i
  dsimp [d] at hb
  constructor <;> linarith

theorem finite_tubes_generic {I : Type*} [Fintype I]
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Generic (tubeRectangles x y ε hε) j c := by
  obtain ⟨δ, hδ, hbound⟩ := finite_endpoint_clearance x y j c hg
  refine ⟨δ, hδ, ?_⟩
  intro ε hε he r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  have hmin : ε < |c - min (x i j) (y i j)| := by
    rcases le_total (x i j) (y i j) with h | h
    · simpa only [min_eq_left h] using he.trans_lt (hbound i).1
    · simpa only [min_eq_right h] using he.trans_lt (hbound i).2
  have hmax : ε < |c - max (x i j) (y i j)| := by
    rcases le_total (x i j) (y i j) with h | h
    · simpa only [max_eq_right h] using he.trans_lt (hbound i).2
    · simpa only [max_eq_left h] using he.trans_lt (hbound i).1
  constructor
  · intro hc
    change c = min (x i j) (y i j) - ε at hc
    rw [hc, show min (x i j) (y i j) - ε - min (x i j) (y i j) = -ε by ring,
      abs_neg, abs_of_pos hε] at hmin
    exact (lt_irrefl _ hmin)
  · intro hc
    change c = max (x i j) (y i j) + ε at hc
    rw [hc, show max (x i j) (y i j) + ε - max (x i j) (y i j) = ε by ring,
      abs_of_pos hε] at hmax
    exact (lt_irrefl _ hmax)

theorem tube_trace_subset_crossings {I : Type*} [Fintype I]
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      trace j c (tubeUnion x y ε hε) ⊆
        ⋃ i : Crossing x y j c,
          Set.Icc (x i.val (other j) - ε) (x i.val (other j) + ε) := by
  obtain ⟨δ, hδ, hbound⟩ := finite_endpoint_clearance x y j c hg
  refine ⟨δ, hδ, ?_⟩
  intro ε hε he t ht
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
  have hij := hi j
  have hio := hi (other j)
  simp only [tubeRect, linePoint_fixed, linePoint_other] at hij hio
  have hc := within_expanded_interval_of_endpoint_clearance
    (he.trans_lt (hbound i).1) (he.trans_lt (hbound i).2) hij.1 hij.2
  let k : Crossing x y j c := ⟨i, hc⟩
  have hxy : x i (other j) = y i (other j) := crossing_other_eq x y j c ha k
  apply Set.mem_iUnion.mpr
  refine ⟨k, ?_⟩
  change x i (other j) - ε ≤ t ∧ t ≤ x i (other j) + ε
  simpa only [← hxy, min_self, max_self] using hio

theorem crossing_mem_tube_trace {I : Type*}
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (ε : ℝ) (hε : 0 < ε) (i : Crossing x y j c) :
    x i.val (other j) ∈ trace j c (tubeUnion x y ε hε) := by
  apply Set.mem_iUnion.mpr
  refine ⟨i.val, ?_⟩
  apply (mem_trace_rect j c (x i.val (other j)) _).mpr
  constructor
  · change min (x i.val j) (y i.val j) - ε ≤ c ∧
      c ≤ max (x i.val j) (y i.val j) + ε
    constructor <;> linarith [i.property.1, i.property.2]
  · change min (x i.val (other j)) (y i.val (other j)) - ε ≤ x i.val (other j) ∧
      x i.val (other j) ≤ max (x i.val (other j)) (y i.val (other j)) + ε
    constructor <;> linarith [min_le_left (x i.val (other j)) (y i.val (other j)),
      le_max_left (x i.val (other j)) (y i.val (other j))]

/-- The finite-crossing hypothesis and endpoint genericity produce a
positive tube width isolating all crossing components simultaneously. -/
theorem generic_tubes_isolate_crossings {I : Type*} [Fintype I]
    (x y : I → PlanePoint) (j : Fin 2) (c : ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j)
    (hinj : Function.Injective (fun i : Crossing x y j c => x i.val (other j))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Function.Injective (fun i : Crossing x y j c =>
        connectedComponentIn (trace j c (tubeUnion x y ε hε)) (x i.val (other j))) := by
  obtain ⟨d, hd, htrace⟩ := tube_trace_subset_crossings x y j c ha hg
  obtain ⟨e, he, hiso⟩ := finite_sites_isolated_under_thinning
    (fun i : Crossing x y j c => x i.val (other j)) hinj
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro ε hε hεbound
  apply hiso (trace j c (tubeUnion x y ε hε))
  · exact crossing_mem_tube_trace x y j c ha ε hε
  · intro t ht
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (htrace ε hε (hεbound.trans (min_le_left _ _)) ht)
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    have hεe := hεbound.trans (min_le_right d e)
    constructor <;> linarith [hi.1, hi.2]

/-- One width works for both orientations and every prescribed critical
line, including empty families of segments or lines. -/
theorem finite_lines_tubes_isolate_crossings {I L : Type*} [Fintype I] [Fintype L]
    (x y : I → PlanePoint) (axis : L → Fin 2) (support : L → ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ l i, support l ≠ x i (axis l) ∧ support l ≠ y i (axis l))
    (hinj : ∀ l, Function.Injective
      (fun i : Crossing x y (axis l) (support l) => x i.val (other (axis l)))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ → ∀ l,
      Function.Injective (fun i : Crossing x y (axis l) (support l) =>
        connectedComponentIn (trace (axis l) (support l) (tubeUnion x y ε hε))
          (x i.val (other (axis l)))) := by
  have hex l := generic_tubes_isolate_crossings x y (axis l) (support l) ha (hg l) (hinj l)
  choose d hd hiso using hex
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound l
  exact hiso l ε hε (hbound.trans (hmin l))

theorem finite_forest_tubes_isolate_crossings {I L : Type*} [Fintype I] [Fintype L]
    (x y : I → PlanePoint) (axis : L → Fin 2) (support : L → ℝ)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ l i, support l ≠ x i (axis l) ∧ support l ≠ y i (axis l))
    (hshared : ∀ i k, i ≠ k → ∀ p ∈ Rectilinear.segment (x i) (y i),
      p ∈ Rectilinear.segment (x k) (y k) → p = x i ∨ p = y i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ → ∀ l,
      Function.Injective (fun i : Crossing x y (axis l) (support l) =>
        connectedComponentIn (trace (axis l) (support l) (tubeUnion x y ε hε))
          (x i.val (other (axis l)))) :=
  finite_lines_tubes_isolate_crossings x y axis support ha hg
    (fun l => generic_crossings_injective_of_endpoint_intersections
      x y (axis l) (support l) ha (hg l) hshared)

#print axioms tube_trace_subset_crossings
#print axioms finite_tubes_generic
#print axioms generic_tubes_isolate_crossings
#print axioms finite_lines_tubes_isolate_crossings
#print axioms finite_forest_tubes_isolate_crossings

end Conj1.LetterA.Trace
