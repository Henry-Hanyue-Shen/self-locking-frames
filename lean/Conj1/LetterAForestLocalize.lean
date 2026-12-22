import Conj1.LetterAForestTranslate

/-! Tight support for a leaf map. A small dilation of the union of the two
rectangles is used as the guard, rather than its generally much larger bounding
rectangle. This permits arbitrary other closed material in the empty corners. -/

noncomputable section

namespace Conj1.LetterA.Forest

def unionGauge (q t : RadialGauge) (α : ℝ) (hα : 0 < α) : RadialGauge where
  value x := min (q.value x) (t.value x) / α
  continuous := (q.continuous.inf t.continuous).div_const α
  zero := by simp [q.zero, t.zero]
  homogeneous := by
    intro a ha x
    rw [q.homogeneous a ha, t.homogeneous a ha]
    by_cases h : q.value x ≤ t.value x
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h ha)]
      ring
    · have ht : t.value x ≤ q.value x := (lt_of_not_ge h).le
      rw [min_eq_right ht, min_eq_right (mul_le_mul_of_nonneg_left ht ha)]
      ring
  positive := fun x hx => div_pos (lt_min (q.positive x hx) (t.positive x hx)) hα

theorem unionGauge_of_mem (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) (α : ℝ) (hα : 0 < α)
    (x : PlanePoint) (hx : x ∈ r.closed ∪ s.closed) :
    (unionGauge (rectangleGauge r hr) (rectangleGauge s hs) α hα).value x ≤ 1 / α := by
  apply div_le_div_of_nonneg_right _ hα.le
  rcases hx with hx | hx
  · exact (min_le_left _ _).trans ((rectangleGauge_le_iff r hr x).mpr hx)
  · exact (min_le_right _ _).trans ((rectangleGauge_le_iff s hs x).mpr hx)

def localizedCutoffData (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) (α : ℝ) (hα : 1 < α) : CutoffData where
  inner := rectangleGauge r hr
  outer := unionGauge (rectangleGauge r hr) (rectangleGauge s hs) α (by linarith)
  radial := rectangleExpansion r s hr hs
  radial_law := rectangleExpansion_law r s hr hs
  inner_guard := by
    intro x hx
    change min ((rectangleGauge r hr).value x) ((rectangleGauge s hs).value x) / α <
      (rectangleGauge r hr).value x
    apply (div_lt_iff₀ (by linarith : 0 < α)).mpr
    have hq := (rectangleGauge r hr).positive x hx
    have hm := min_le_left ((rectangleGauge r hr).value x) ((rectangleGauge s hs).value x)
    nlinarith
  image_guard := by
    intro x hx
    let q := rectangleGauge r hr
    let w := unionGauge q (rectangleGauge s hs) α (by linarith)
    let H := rectangleExpansion r s hr hs
    have hq : 0 < q.value x := q.positive x hx
    have hn : q.value ((q.value x)⁻¹ • x) = 1 := by
      rw [q.homogeneous _ (inv_pos.mpr hq).le, inv_mul_cancel₀ hq.ne']
    have hm : (q.value x)⁻¹ • x ∈ r.closed := (rectangleGauge_le_iff r hr _).mp hn.le
    have hi : H ((q.value x)⁻¹ • x) ∈ r.closed ∪ s.closed := by
      rw [← rectangleExpansion_image r s hr hs]
      exact ⟨_, hm, rfl⟩
    have hb : w.value (H ((q.value x)⁻¹ • x)) ≤ 1 / α :=
      unionGauge_of_mem r s hr hs α (by linarith) _ hi
    rw [(rectangleExpansion_law r s hr hs).homogeneous _ (inv_pos.mpr hq).le,
      w.homogeneous _ (inv_pos.mpr hq).le] at hb
    have hdiv : 1 / α < 1 := (div_lt_one (by linarith : 0 < α)).mpr hα
    have hlt : (q.value x)⁻¹ * w.value (H x) < 1 := hb.trans_lt hdiv
    rw [← div_eq_inv_mul] at hlt
    have hh := (div_lt_iff₀ hq).mp hlt
    simpa only [one_mul] using hh

def localizedExpansion (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) (α : ℝ) (hα : 1 < α) :
    PlanePoint ≃ₜ PlanePoint := (localizedCutoffData r s hr hs α hα).homeomorph

theorem localizedExpansion_image (r s : Rect) (hr : (0 : PlanePoint) ∈ interior r.closed)
    (hs : (0 : PlanePoint) ∈ interior s.closed) (α : ℝ) (hα : 1 < α) :
    localizedExpansion r s hr hs α hα '' r.closed = r.closed ∪ s.closed := by
  rw [← rectangleExpansion_image r s hr hs]
  apply Set.image_congr
  intro x hx
  exact (localizedCutoffData r s hr hs α hα).forward_eq_radial x
    ((rectangleGauge_le_iff r hr x).mpr hx)

theorem unionGauge_lt_normalize_mem (r s : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed) (hs : (0 : PlanePoint) ∈ interior s.closed)
    (α : ℝ) (hα : 0 < α) (x : PlanePoint)
    (hx : (unionGauge (rectangleGauge r hr) (rectangleGauge s hs) α hα).value x < 1) :
    α⁻¹ • x ∈ r.closed ∪ s.closed := by
  have hm : min ((rectangleGauge r hr).value x) ((rectangleGauge s hs).value x) < α := by
    exact (div_lt_one hα).mp hx
  rcases min_lt_iff.mp hm with h | h
  · left
    apply (rectangleGauge_le_iff r hr _).mp
    rw [(rectangleGauge r hr).homogeneous _ (inv_pos.mpr hα).le, ← div_eq_inv_mul]
    exact (div_le_one hα).mpr h.le
  · right
    apply (rectangleGauge_le_iff s hs _).mp
    rw [(rectangleGauge s hs).homogeneous _ (inv_pos.mpr hα).le, ← div_eq_inv_mul]
    exact (div_le_one hα).mpr h.le

/-- Compact clearance chooses a tight guard disjoint from any prescribed
other closed material. The conclusion is pointwise fixation by the actual map. -/
theorem exists_localizedExpansion_avoiding (r s : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed) (hs : (0 : PlanePoint) ∈ interior s.closed)
    (E : Set PlanePoint) (hE : IsClosed E) (hd : Disjoint (r.closed ∪ s.closed) E) :
    ∃ α : ℝ, ∃ hα : 1 < α, ∀ x ∈ E, localizedExpansion r s hr hs α hα x = x := by
  have hC : IsCompact (r.closed ∪ s.closed) := (Leaf.rect_compact r).union (Leaf.rect_compact s)
  obtain ⟨d, hdpos, hdsep⟩ := Metric.exists_pos_forall_lt_edist hC hE hd
  have hdposR : 0 < (d : ℝ) := by exact_mod_cast hdpos
  obtain ⟨M, hM⟩ := (hC.image continuous_norm).bddAbove
  let N : ℝ := max 1 M
  have hN : 0 < N := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hb : ∀ p ∈ r.closed ∪ s.closed, ‖p‖ ≤ N := by
    intro p hp
    exact (hM ⟨p, hp, rfl⟩).trans (le_max_right _ _)
  let α : ℝ := 1 + (d : ℝ) / (2 * N)
  have hα : 1 < α := by
    have hp := div_pos hdposR (mul_pos (by norm_num : (0 : ℝ) < 2) hN)
    dsimp [α]
    linarith
  refine ⟨α, hα, ?_⟩
  intro x hx
  apply CutoffData.homeomorph_fixed_outside
  by_contra hn
  have hm := unionGauge_lt_normalize_mem r s hr hs α (by linarith) x (lt_of_not_ge hn)
  let p := α⁻¹ • x
  have hxp : x = α • p := by dsimp [p]; rw [smul_smul, mul_inv_cancel₀ (by linarith : α ≠ 0), one_smul]
  have hdist : dist p x ≤ (d : ℝ) / 2 := by
    rw [dist_comm, hxp, dist_eq_norm]
    have he : α • p - p = (α - 1) • p := by rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ α - 1)]
    have hpM := hb p hm
    have hmul := mul_le_mul_of_nonneg_left hpM (by linarith : 0 ≤ α - 1)
    have heq : (α - 1) * N = (d : ℝ) / 2 := by
      dsimp [α]
      field_simp [hN.ne']
      <;> ring
    exact hmul.trans_eq heq
  have hfar := hdsep p hm x hx
  rw [edist_nndist, ENNReal.coe_lt_coe] at hfar
  have hfarR : (d : ℝ) < dist p x := by
    rw [← coe_nndist]
    exact_mod_cast hfar
  linarith

theorem localizedExpansion_fixed_side_ray (r s : Rect)
    (hr : (0 : PlanePoint) ∈ interior r.closed) (hs : (0 : PlanePoint) ∈ interior s.closed)
    (α : ℝ) (hα : 1 < α) (p : PlanePoint) (hp : p ∈ r.closed) (j : Fin 2)
    (hside : (p j = r.hi j ∧ s.hi j ≤ r.hi j) ∨
      (p j = r.lo j ∧ r.lo j ≤ s.lo j)) (a : ℝ) (ha : 0 ≤ a) :
    localizedExpansion r s hr hs α hα (a • p) = a • p := by
  apply CutoffData.homeomorph_fixed_ray
  change rectangleExpansion r s hr hs (a • p) = a • p
  rw [(rectangleExpansion_law r s hr hs).homogeneous a ha p,
    rectangleExpansion_fixed_side r s hr hs p hp j hside]

#print axioms localizedExpansion_image
#print axioms exists_localizedExpansion_avoiding
#print axioms localizedExpansion_fixed_side_ray

end Conj1.LetterA.Forest

end
