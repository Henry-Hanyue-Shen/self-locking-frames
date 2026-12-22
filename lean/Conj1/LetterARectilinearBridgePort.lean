import Conj1.LetterARectilinearBridgeRoute

namespace Conj1.LetterA.Rectilinear

def lerp (x y : PlanePoint) (t : ℝ) : PlanePoint :=
  fun j => (1 - t) * x j + t * y j

theorem lerp_mem_segment (x y : PlanePoint) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lerp x y t ∈ segment x y := by
  intro j
  have ha : 0 ≤ 1 - t := by linarith
  constructor
  · have hx := mul_nonneg ha (sub_nonneg.mpr (min_le_left (x j) (y j)))
    have hy := mul_nonneg ht0 (sub_nonneg.mpr (min_le_right (x j) (y j)))
    change min (x j) (y j) ≤ (1 - t) * x j + t * y j
    nlinarith
  · have hx := mul_nonneg ha (sub_nonneg.mpr (le_max_left (x j) (y j)))
    have hy := mul_nonneg ht0 (sub_nonneg.mpr (le_max_right (x j) (y j)))
    change (1 - t) * x j + t * y j ≤ max (x j) (y j)
    nlinarith

theorem Step.initial_point {S O : Set PlanePoint} {x y : PlanePoint}
    (h : Step S x y) (hO : IsOpen O) (hx : x ∈ O) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ lerp x y t ∈ S ∩ O := by
  have hf : Continuous (lerp x y) := by
    unfold lerp
    fun_prop
  have hpre : IsOpen ((lerp x y) ⁻¹' O) := hO.preimage hf
  have hzero : (0 : ℝ) ∈ (lerp x y) ⁻¹' O := by
    have he : lerp x y 0 = x := by
      funext j
      simp [lerp]
    change lerp x y 0 ∈ O
    rw [he]
    exact hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let t := min (r / 2) (1 / 2 : ℝ)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have htr : t < r := (min_le_left _ _).trans_lt (by linarith)
  have htball : t ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htr
  exact ⟨t, ht, ht1, h.contained (lerp_mem_segment x y ht.le ht1), hb htball⟩

theorem Step.coordinate_eq_of_local {S O : Set PlanePoint} {x y : PlanePoint}
    (h : Step S x y) (hO : IsOpen O) (hx : x ∈ O) (j : Fin 2)
    (hlocal : ∀ p ∈ S ∩ O, p j = x j) : y j = x j := by
  obtain ⟨t, ht, ht1, hp⟩ := h.initial_point hO hx
  have he := hlocal _ hp
  change (1 - t) * x j + t * y j = x j at he
  have hm : t * (y j - x j) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (ne_of_gt ht))

theorem Step.coordinate_ge_of_local {S O : Set PlanePoint} {x y : PlanePoint}
    (h : Step S x y) (hO : IsOpen O) (hx : x ∈ O) (j : Fin 2)
    (hlocal : ∀ p ∈ S ∩ O, x j ≤ p j) : x j ≤ y j := by
  obtain ⟨t, ht, ht1, hp⟩ := h.initial_point hO hx
  have he := hlocal _ hp
  change x j ≤ (1 - t) * x j + t * y j at he
  by_contra hn
  have hneg : t * (y j - x j) < 0 := mul_neg_of_pos_of_neg ht (by linarith)
  nlinarith

theorem GenericMinimalChain.no_head_merge {C : Fin 2 → Finset ℝ} {S : Set PlanePoint}
    {x a b y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C S x (a :: b :: ps) y) (hrest : Chain S b ps y) :
    ¬ Step S x b := by
  intro hxb
  have hg : ∀ z ∈ x :: b :: ps, Good C z := by
    intro z hz
    apply h.1.2 z
    simp only [List.mem_cons] at hz ⊢
    tauto
  have hn := h.2 _ ⟨.cons hxb hrest, hg⟩
  simp only [List.length_cons] at hn
  omega

/-- A minimal route cannot turn inside an open zone where the allowed
routing set is contained in a single straight coordinate line. -/
theorem GenericMinimalChain.first_bend_outside {C : Fin 2 → Finset ℝ}
    {S O : Set PlanePoint} {x a b y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C S x (a :: b :: ps) y) (hO : IsOpen O) (hx : x ∈ O)
    (j : Fin 2) (hline : ∀ p ∈ S ∩ O, p j = x j)
    (hxa : Step S x a) (hab : Step S a b) (hrest : Chain S b ps y) : a ∉ O := by
  intro ha
  have haj : a j = x j := hxa.coordinate_eq_of_local hO hx j hline
  have hbj : b j = a j := hab.coordinate_eq_of_local hO ha j (by
    intro p hp
    exact (hline p hp).trans haj.symm)
  apply h.no_head_merge hrest
  fin_cases j
  · exact hxa.merge_zero hab haj.symm hbj.symm
  · exact hxa.merge_one hab haj.symm hbj.symm

/-- A port through the positive side of an actual rectangular end zone. -/
structure PositivePort (r : Rect) (x p : PlanePoint) (j : Fin 2) : Prop where
  inside : x ∈ interior r.closed
  outside : r.hi j < p j
  straight : ∀ k : Fin 2, k ≠ j → x k = p k

theorem PositivePort.aligned {r : Rect} {x p : PlanePoint} {j : Fin 2}
    (h : PositivePort r x p j) : Aligned x p := by
  fin_cases j
  · exact Or.inr (h.straight 1 (by decide))
  · exact Or.inl (h.straight 0 (by decide))

theorem PositivePort.start_lt_end {r : Rect} {x p : PlanePoint} {j : Fin 2}
    (h : PositivePort r x p j) : x j < p j := by
  have hx := h.inside
  rw [GlueGeom.rect_interior_eq_pi] at hx
  exact (hx j (Set.mem_univ j)).2.trans h.outside

theorem PositivePort.transverse_fixed {r : Rect} {x p : PlanePoint} {j : Fin 2}
    (h : PositivePort r x p j) {z : PlanePoint} (hz : z ∈ segment x p)
    {k : Fin 2} (hk : k ≠ j) : z k = x k := by
  have hzk := hz k
  rw [← h.straight k hk, min_self, max_self] at hzk
  exact le_antisymm hzk.2 hzk.1

theorem PositivePort.step_direction {S : Set PlanePoint} {r : Rect}
    {x p a : PlanePoint} {j : Fin 2} (hport : PositivePort r x p j)
    (hallowed : S ∩ r.closed ⊆ segment x p) (hxa : Step S x a) :
    x j ≤ a j ∧ ∀ k, k ≠ j → a k = x k := by
  constructor
  · apply hxa.coordinate_ge_of_local isOpen_interior hport.inside j
    intro z hz
    have hp := hallowed ⟨hz.1, interior_subset hz.2⟩
    simpa only [min_eq_left hport.start_lt_end.le] using (hp j).1
  · intro k hk
    apply hxa.coordinate_eq_of_local isOpen_interior hport.inside k
    intro z hz
    exact hport.transverse_fixed (hallowed ⟨hz.1, interior_subset hz.2⟩) hk

theorem PositivePort.head_exit {C : Fin 2 → Finset ℝ} {S : Set PlanePoint}
    {r : Rect} {x p a b y : PlanePoint} {j : Fin 2} {ps : List PlanePoint}
    (hport : PositivePort r x p j) (hallowed : S ∩ r.closed ⊆ segment x p)
    (hmin : GenericMinimalChain C S x (a :: b :: ps) y)
    (hxa : Step S x a) (hab : Step S a b) (hrest : Chain S b ps y) :
    r.hi j ≤ a j ∧ ∀ k, k ≠ j → a k = x k := by
  have heq (k : Fin 2) (hk : k ≠ j) : a k = x k := by
    apply hxa.coordinate_eq_of_local isOpen_interior hport.inside k
    intro z hz
    exact hport.transverse_fixed (hallowed ⟨hz.1, interior_subset hz.2⟩) hk
  have hge : x j ≤ a j := by
    apply hxa.coordinate_ge_of_local isOpen_interior hport.inside j
    intro z hz
    have hp := hallowed ⟨hz.1, interior_subset hz.2⟩
    simpa only [min_eq_left hport.start_lt_end.le] using (hp j).1
  have hout : a ∉ interior r.closed := by
    apply hmin.first_bend_outside isOpen_interior hport.inside (Trace.other j) _ hxa hab hrest
    intro z hz
    exact hport.transverse_fixed (hallowed ⟨hz.1, interior_subset hz.2⟩) (Trace.other_ne j)
  refine ⟨?_, heq⟩
  by_contra hn
  apply hout
  rw [GlueGeom.rect_interior_eq_pi]
  have hx := hport.inside
  rw [GlueGeom.rect_interior_eq_pi] at hx
  intro k _
  by_cases hk : k = j
  · subst k
    exact ⟨(hx j (Set.mem_univ j)).1.trans_le hge, lt_of_not_ge hn⟩
  · rw [heq k hk]
    exact hx k (Set.mem_univ k)

theorem PositivePort.guard_segment_subset_head {r : Rect} {x p a : PlanePoint} {j : Fin 2}
    (hport : PositivePort r x p j) (ha : r.hi j ≤ a j)
    (hat : ∀ k, k ≠ j → a k = x k) : segment x p ∩ r.closed ⊆ segment x a := by
  intro z hz k
  by_cases hk : k = j
  · subst k
    have hx := hport.inside
    rw [GlueGeom.rect_interior_eq_pi] at hx
    have hxa : x j ≤ a j := (hx j (Set.mem_univ j)).2.le.trans ha
    rw [min_eq_left hxa, max_eq_right hxa]
    have hzlo : x j ≤ z j := by
      simpa only [min_eq_left hport.start_lt_end.le] using (hz.1 j).1
    exact ⟨hzlo, (hz.2 j).2.trans ha⟩
  · have hzk := hport.transverse_fixed hz.1 hk
    simp [hat k hk, hzk]

theorem GenericMinimalChain.head_intersection_tail {C : Fin 2 → Finset ℝ}
    {S : Set PlanePoint} {x a b y : PlanePoint} {ps : List PlanePoint}
    (h : GenericMinimalChain C S x (a :: b :: ps) y)
    (hxa : Step S x a) (hab : Step S a b) (hrest : Chain S b ps y) :
    segment x a ∩ chainTrace a (b :: ps) ⊆ {a} := by
  rintro z ⟨hz, hzt | hzt⟩
  · have hi := h.adjacent_intersection (pre := [])
      (.nil (hxa.contained (left_mem_segment _ _))) hxa hab hrest
    exact hi ▸ (show z ∈ segment x a ∩ segment a b from ⟨hz, hzt⟩)
  · exact False.elim (Set.disjoint_left.mp (h.head_disjoint_tail hxa hab hrest) hz hzt)

/-- Once the first bend has left an outer end guard, no later point of the
route returns to any inner end zone. This is stronger than distinct endpoints
or a freely chosen generic path. -/
theorem PositivePort.tail_avoids_inner {C : Fin 2 → Finset ℝ} {S K : Set PlanePoint}
    {r : Rect} {x p a b y : PlanePoint} {j : Fin 2} {ps : List PlanePoint}
    (hport : PositivePort r x p j) (hallowed : S ∩ r.closed ⊆ segment x p)
    (hmin : GenericMinimalChain C S x (a :: b :: ps) y)
    (hxa : Step S x a) (hab : Step S a b) (hrest : Chain S b ps y)
    (hK : K ⊆ interior r.closed) : Disjoint (chainTrace a (b :: ps)) K := by
  obtain ⟨ha, hat⟩ := hport.head_exit hallowed hmin hxa hab hrest
  apply Set.disjoint_left.mpr
  intro z hz hzK
  have hzR : z ∈ r.closed := interior_subset (hK hzK)
  have hzS : z ∈ S := hmin.tail.1.1.trace_subset hz
  have hzhead := hport.guard_segment_subset_head ha hat ⟨hallowed ⟨hzS, hzR⟩, hzR⟩
  have hza := hmin.head_intersection_tail hxa hab hrest ⟨hzhead, hz⟩
  have hzeq : z = a := Set.mem_singleton_iff.mp hza
  have hin := hK hzK
  rw [hzeq, GlueGeom.rect_interior_eq_pi] at hin
  exact (not_lt_of_ge ha) (hin j (Set.mem_univ j)).2

theorem tubeCarrier_avoids_closed {x : PlanePoint} {ps : List PlanePoint} {K : Set PlanePoint}
    (hK : IsClosed K) (hd : Disjoint (chainTrace x ps) K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (tubeCarrier ε hε x ps) K := by
  obtain ⟨r, hr, hg⟩ := Metric.exists_pos_forall_lt_edist (chainTrace_compact x ps) hK hd
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(r : ℝ) / 2, by positivity, ?_⟩
  intro ε hε hbound
  apply Set.disjoint_left.mpr
  intro p hp hpK
  obtain ⟨q, hq, hdist⟩ := tubeCarrier_near_trace ε hε x ps hp
  have hrlt := hg q hq p hpK
  rw [edist_nndist, ENNReal.coe_lt_coe] at hrlt
  have hgt : (r : ℝ) < dist q p := by
    rw [← coe_nndist]
    exact_mod_cast hrlt
  linarith

theorem PositivePort.tail_tubes_avoid_inner {C : Fin 2 → Finset ℝ} {S K : Set PlanePoint}
    {r : Rect} {x p a b y : PlanePoint} {j : Fin 2} {ps : List PlanePoint}
    (hport : PositivePort r x p j) (hallowed : S ∩ r.closed ⊆ segment x p)
    (hmin : GenericMinimalChain C S x (a :: b :: ps) y)
    (hxa : Step S x a) (hab : Step S a b) (hrest : Chain S b ps y)
    (hK : K ⊆ interior r.closed) (hKclosed : IsClosed K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (tubeCarrier ε hε a (b :: ps)) K :=
  tubeCarrier_avoids_closed hKclosed (hport.tail_avoids_inner hallowed hmin hxa hab hrest hK)

theorem PositivePort.segment_point_inside {r : Rect} {x p z : PlanePoint} {j : Fin 2}
    (hport : PositivePort r x p j) (hz : z ∈ segment x p) (hzhi : z j < r.hi j) :
    z ∈ interior r.closed := by
  rw [GlueGeom.rect_interior_eq_pi]
  have hx := hport.inside
  rw [GlueGeom.rect_interior_eq_pi] at hx
  intro k _
  by_cases hk : k = j
  · subst k
    have hlo : x j ≤ z j := by
      simpa only [min_eq_left hport.start_lt_end.le] using (hz j).1
    exact ⟨(hx j (Set.mem_univ j)).1.trans_le hlo, hzhi⟩
  · rw [hport.transverse_fixed hz hk]
    exact hx k (Set.mem_univ k)

/-- The material need not fit inside the end guard. It suffices that the
allowed route meets it only along the prescribed departure, before that
departure exits the guard. In the forest application this material is the
entire source component: active terminal rectangle plus old core. -/
theorem PositivePort.tail_avoids_material {C : Fin 2 → Finset ℝ}
    {S M : Set PlanePoint} {r : Rect} {x p a b y : PlanePoint}
    {j : Fin 2} {ps : List PlanePoint}
    (hport : PositivePort r x p j) (hallowed : S ∩ r.closed ⊆ segment x p)
    (hmin : GenericMinimalChain C S x (a :: b :: ps) y)
    (hxa : Step S x a) (hab : Step S a b) (hrest : Chain S b ps y)
    (hMlocal : S ∩ M ⊆ segment x p) (hMbound : ∀ z ∈ S ∩ M, z j < r.hi j) :
    Disjoint (chainTrace a (b :: ps)) M := by
  have hinside : S ∩ M ⊆ interior r.closed :=
    fun z hz => hport.segment_point_inside (hMlocal hz) (hMbound z hz)
  have hd := hport.tail_avoids_inner hallowed hmin hxa hab hrest hinside
  apply Set.disjoint_left.mpr
  intro z hz hzM
  exact Set.disjoint_left.mp hd hz ⟨hmin.tail.1.1.trace_subset hz, hzM⟩

theorem PositivePort.all_tail_avoids_material {C : Fin 2 → Finset ℝ}
    {S M : Set PlanePoint} {r : Rect} {x p a y : PlanePoint}
    {j : Fin 2} {ps : List PlanePoint}
    (hport : PositivePort r x p j) (hallowed : S ∩ r.closed ⊆ segment x p)
    (hmin : GenericMinimalChain C S x (a :: ps) y)
    (hMlocal : S ∩ M ⊆ segment x p) (hMbound : ∀ z ∈ S ∩ M, z j < r.hi j)
    (hy : y ∉ M) : Disjoint (chainTrace a ps) M := by
  obtain ⟨hxa, hrest⟩ : Step S x a ∧ Chain S a ps y := by
    cases hmin.1.1 with
    | cons hxa hrest => exact ⟨hxa, hrest⟩
  cases ps with
  | nil =>
    have hay : a = y := by cases hrest; rfl
    subst a
    apply Set.disjoint_left.mpr
    intro z hz hzM
    have he : z = y := by simpa [chainTrace] using hz
    exact hy (he ▸ hzM)
  | cons b ps =>
    cases hrest with
    | cons hab hrest => exact hport.tail_avoids_material hallowed hmin hxa hab hrest hMlocal hMbound

theorem PositivePort.all_tail_tubes_avoid_material {C : Fin 2 → Finset ℝ}
    {S M : Set PlanePoint} {r : Rect} {x p a y : PlanePoint}
    {j : Fin 2} {ps : List PlanePoint}
    (hport : PositivePort r x p j) (hallowed : S ∩ r.closed ⊆ segment x p)
    (hmin : GenericMinimalChain C S x (a :: ps) y)
    (hMlocal : S ∩ M ⊆ segment x p) (hMbound : ∀ z ∈ S ∩ M, z j < r.hi j)
    (hy : y ∉ M) (hMclosed : IsClosed M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (tubeCarrier ε hε a ps) M :=
  tubeCarrier_avoids_closed hMclosed
    (hport.all_tail_avoids_material hallowed hmin hMlocal hMbound hy)

#print axioms GenericMinimalChain.first_bend_outside
#print axioms PositivePort.head_exit
#print axioms PositivePort.tail_tubes_avoid_inner
#print axioms PositivePort.all_tail_tubes_avoid_material

end Conj1.LetterA.Rectilinear
