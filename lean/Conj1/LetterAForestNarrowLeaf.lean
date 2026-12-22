import Conj1.LetterAForestLocalLeaf

/-! A genuinely local free-face attachment.  An arbitrary point of the old
rectangle outside a smaller face collar lies on a ray through one of the
three unextended sides. This permits repeated narrow ports on the same face,
including contact collars whose opposite face touches an obstacle interval. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem boundary_side_of_not_interior (r : Rect) (p : PlanePoint)
    (hp : p ∈ r.closed) (hn : p ∉ interior r.closed) :
    ∃ k, p k = r.lo k ∨ p k = r.hi k := by
  by_contra hno
  apply hn
  rw [GlueGeom.rect_interior_eq_pi]
  intro k _
  have hl : p k ≠ r.lo k := fun he => hno ⟨k, Or.inl he⟩
  have hu : p k ≠ r.hi k := fun he => hno ⟨k, Or.inr he⟩
  exact ⟨lt_of_le_of_ne (hp k).1 (Ne.symm hl), lt_of_le_of_ne (hp k).2 hu⟩

theorem nonupper_boundary_ray (r : Rect) (o : PlanePoint) (ho : o ∈ interior r.closed)
    (j : Fin 2) (x : PlanePoint) (hx : x ∉ r.closed) (hxj : x j ≤ r.hi j) :
    ∃ p ∈ r.closed, ∃ a : ℝ, 0 ≤ a ∧ x = a • (p - o) + o ∧
      ∃ k, p k = r.lo k ∨ (k ≠ j ∧ p k = r.hi k) := by
  let r' := Leaf.recenteredRect o r
  have h0 : (0 : PlanePoint) ∈ interior r'.closed := Leaf.recentered_zero_interior o r ho
  let q := rectangleGauge r' h0
  let X := x - o
  have hg : 1 < q.value X := by
    apply lt_of_not_ge
    intro hh
    have hm := (rectangleGauge_le_iff r' h0 X).mp hh
    apply hx
    intro k
    have hk := hm k
    change r.lo k - o k ≤ x k - o k ∧ x k - o k ≤ r.hi k - o k at hk
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hg0 : 0 < q.value X := zero_lt_one.trans hg
  let t := (q.value X)⁻¹
  have ht : 0 < t := inv_pos.mpr hg0
  have ht1 : t < 1 := by
    dsimp [t]
    rw [inv_eq_one_div]
    exact (div_lt_one hg0).mpr hg
  let p := t • X + o
  have hgp : q.value (t • X) = 1 := by
    rw [q.homogeneous t ht.le X]
    exact inv_mul_cancel₀ hg0.ne'
  have hp' : t • X ∈ r'.closed := (rectangleGauge_le_iff r' h0 _).mp hgp.le
  have hp : p ∈ r.closed := by
    intro k
    have hk := hp' k
    change r.lo k - o k ≤ t * (x k - o k) ∧ t * (x k - o k) ≤ r.hi k - o k at hk
    change r.lo k ≤ t * (x k - o k) + o k ∧ t * (x k - o k) + o k ≤ r.hi k
    constructor <;> linarith [hk.1, hk.2]
  have hnot : p ∉ interior r.closed := by
    intro hin
    have hp'in : t • X ∈ interior r'.closed := by
      have hh := hin
      rw [GlueGeom.rect_interior_eq_pi] at hh ⊢
      intro k _
      have hk := hh k (Set.mem_univ k)
      change r.lo k < t * (x k - o k) + o k ∧ t * (x k - o k) + o k < r.hi k at hk
      change r.lo k - o k < t * (x k - o k) ∧ t * (x k - o k) < r.hi k - o k
      constructor <;> linarith [hk.1, hk.2]
    have hlt := (gauge_lt_one_iff_mem_interior (Leaf.rect_convex r')
      (mem_interior_iff_mem_nhds.mp h0)).mpr hp'in
    change q.value (t • X) < 1 at hlt
    linarith
  have hpj : p j < r.hi j := by
    have hoj : o j < r.hi j := by
      rw [GlueGeom.rect_interior_eq_pi] at ho
      exact (ho j (Set.mem_univ j)).2
    change t * (x j - o j) + o j < r.hi j
    nlinarith [mul_nonneg (sub_nonneg.mpr hxj) ht.le,
      mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hoj)]
  obtain ⟨k, hk⟩ := boundary_side_of_not_interior r p hp hnot
  refine ⟨p, hp, q.value X, hg0.le, ?_, k, ?_⟩
  · dsimp [p]
    rw [add_sub_cancel_right, smul_smul]
    have he : q.value X * t = 1 := mul_inv_cancel₀ hg0.ne'
    rw [he, one_smul]
    exact (sub_add_cancel x o).symm
  · rcases hk with hk | hk
    · exact Or.inl hk
    · right
      refine ⟨?_, hk⟩
      intro he
      subst k
      exact (ne_of_lt hpj) hk

theorem localLeaf_fixed_nonupper_remainder (c s : Rect) (o : PlanePoint)
    (hc : o ∈ interior c.closed) (hs : o ∈ interior s.closed) (α : ℝ) (hα : 1 < α)
    (j : Fin 2) (hlo : ∀ k, c.lo k ≤ s.lo k)
    (hhi : ∀ k, k ≠ j → s.hi k ≤ c.hi k)
    (x : PlanePoint) (hx : x ∉ c.closed) (hxj : x j ≤ c.hi j) :
    localLeaf c s o hc hs α hα x = x := by
  obtain ⟨p, hp, a, ha, hxp, k, hk⟩ := nonupper_boundary_ray c o hc j x hx hxj
  rw [hxp]
  apply localLeaf_fixed_side_ray c s o hc hs α hα p hp k _ a ha
  rcases hk with hk | ⟨hkj, hk⟩
  · exact Or.inr ⟨hk, hlo k⟩
  · exact Or.inl ⟨hk, hhi k hkj⟩

theorem narrow_upper_ambient_extension (r c s : Rect) (E : Set PlanePoint)
    (j : Fin 2) (hcr : c.closed ⊆ r.closed) (hrhi : r.hi j ≤ c.hi j)
    (hlo : ∀ k, c.lo k ≤ s.lo k) (hhi : ∀ k, k ≠ j → s.hi k ≤ c.hi k)
    (o : PlanePoint) (hc : o ∈ interior c.closed) (hs : o ∈ interior s.closed)
    (hE : IsClosed E) (hcE : Disjoint c.closed E) (hsE : Disjoint s.closed E) :
    ∃ h : PlanePoint ≃ₜ PlanePoint,
      h '' (r.closed ∪ E) = (r.closed ∪ E) ∪ s.closed ∧ ∀ x ∈ E, h x = x := by
  obtain ⟨α, hα, hfixE⟩ := exists_localLeaf_avoiding c s o hc hs E hE (hcE.union_left hsE)
  let h := localLeaf c s o hc hs α hα
  let F := (r.closed \ c.closed) ∪ E
  have hfixF : ∀ x ∈ F, h x = x := by
    intro x hx
    rcases hx with hx | hx
    · exact localLeaf_fixed_nonupper_remainder c s o hc hs α hα j hlo hhi x hx.2
        ((hx.1 j).2.trans hrhi)
    · exact hfixE x hx
  have hsource : r.closed ∪ E = c.closed ∪ F := by
    ext x
    simp only [F, Set.mem_union, Set.mem_diff]
    constructor
    · rintro (hr | he)
      · by_cases hxc : x ∈ c.closed
        · exact Or.inl hxc
        · exact Or.inr (Or.inl ⟨hr, hxc⟩)
      · exact Or.inr (Or.inr he)
    · rintro (hc | ⟨hr, hn⟩ | he)
      · exact Or.inl (hcr hc)
      · exact Or.inl hr
      · exact Or.inr he
  have himF : h '' F = F := by
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      rw [hfixF z hz] at he
      exact he ▸ hz
    · exact fun hx => ⟨x, hx, hfixF x hx⟩
  refine ⟨h, ?_, hfixE⟩
  rw [hsource, Set.image_union, localLeaf_image, himF]
  ext x
  simp only [Set.mem_union]
  tauto

#print axioms nonupper_boundary_ray
#print axioms narrow_upper_ambient_extension

end Conj1.LetterA.Forest

end
