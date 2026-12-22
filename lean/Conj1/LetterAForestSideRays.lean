import Conj1.LetterAForestTranslate

/-! A one-sided incoming strip consists of fixed rays through the collar's
incoming side. These coordinate lemmas turn a geometric tail condition into
the pointwise fixation needed by ambient leaf attachment. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem lower_side_ray (r : Rect) (o : PlanePoint) (ho : o ∈ interior r.closed)
    (j : Fin 2) (x : PlanePoint) (hxj : x j ≤ r.lo j)
    (hxo : ∀ k, k ≠ j → r.lo k ≤ x k ∧ x k ≤ r.hi k) :
    ∃ p ∈ r.closed, ∃ a : ℝ, 0 ≤ a ∧ p j = r.lo j ∧ x = a • (p - o) + o := by
  have ho' : ∀ k, r.lo k < o k ∧ o k < r.hi k := by
    rw [GlueGeom.rect_interior_eq_pi] at ho
    exact fun k => ho k (Set.mem_univ k)
  have hd : 0 < o j - x j := by linarith [(ho' j).1]
  let b := (o j - r.lo j) / (o j - x j)
  have hb : 0 < b := div_pos (by linarith [(ho' j).1]) hd
  have hb1 : b ≤ 1 := (div_le_one hd).mpr (by linarith)
  let p : PlanePoint := b • (x - o) + o
  have hpj : p j = r.lo j := by
    change b * (x j - o j) + o j = r.lo j
    dsimp [b]
    field_simp [hd.ne']
    <;> ring
  have hp : p ∈ r.closed := by
    intro k
    by_cases hkj : k = j
    · subst k
      rw [hpj]
      exact ⟨le_rfl, (r.positive j).le⟩
    · obtain ⟨hxl, hxu⟩ := hxo k hkj
      obtain ⟨hol, hou⟩ := ho' k
      change r.lo k ≤ b * (x k - o k) + o k ∧
        b * (x k - o k) + o k ≤ r.hi k
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxl) hb.le,
          mul_nonneg (sub_nonneg.mpr hol.le) (sub_nonneg.mpr hb1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxu) hb.le,
          mul_nonneg (sub_nonneg.mpr hou.le) (sub_nonneg.mpr hb1)]
  refine ⟨p, hp, b⁻¹, (inv_pos.mpr hb).le, hpj, ?_⟩
  dsimp [p]
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hb.ne', one_smul, sub_add_cancel]

theorem upper_side_ray (r : Rect) (o : PlanePoint) (ho : o ∈ interior r.closed)
    (j : Fin 2) (x : PlanePoint) (hxj : r.hi j ≤ x j)
    (hxo : ∀ k, k ≠ j → r.lo k ≤ x k ∧ x k ≤ r.hi k) :
    ∃ p ∈ r.closed, ∃ a : ℝ, 0 ≤ a ∧ p j = r.hi j ∧ x = a • (p - o) + o := by
  have ho' : ∀ k, r.lo k < o k ∧ o k < r.hi k := by
    rw [GlueGeom.rect_interior_eq_pi] at ho
    exact fun k => ho k (Set.mem_univ k)
  have hd : 0 < x j - o j := by linarith [(ho' j).2]
  let b := (r.hi j - o j) / (x j - o j)
  have hb : 0 < b := div_pos (by linarith [(ho' j).2]) hd
  have hb1 : b ≤ 1 := (div_le_one hd).mpr (by linarith)
  let p : PlanePoint := b • (x - o) + o
  have hpj : p j = r.hi j := by
    change b * (x j - o j) + o j = r.hi j
    dsimp [b]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  have hp : p ∈ r.closed := by
    intro k
    by_cases hkj : k = j
    · subst k
      rw [hpj]
      exact ⟨(r.positive j).le, le_rfl⟩
    · obtain ⟨hxl, hxu⟩ := hxo k hkj
      obtain ⟨hol, hou⟩ := ho' k
      change r.lo k ≤ b * (x k - o k) + o k ∧
        b * (x k - o k) + o k ≤ r.hi k
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxl) hb.le,
          mul_nonneg (sub_nonneg.mpr hol.le) (sub_nonneg.mpr hb1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hxu) hb.le,
          mul_nonneg (sub_nonneg.mpr hou.le) (sub_nonneg.mpr hb1)]
  refine ⟨p, hp, b⁻¹, (inv_pos.mpr hb).le, hpj, ?_⟩
  dsimp [p]
  rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hb.ne', one_smul, sub_add_cancel]

theorem supportedLeaf_fixed_lower_strip (r s w : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (hw : o ∈ interior w.closed) (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (j : Fin 2) (hside : r.lo j ≤ s.lo j) (x : PlanePoint) (hxj : x j ≤ r.lo j)
    (hxo : ∀ k, k ≠ j → r.lo k ≤ x k ∧ x k ≤ r.hi k) :
    supportedLeaf r s w o hr hs hw hsub x = x := by
  obtain ⟨p, hp, a, ha, hpj, rfl⟩ := lower_side_ray r o hr j x hxj hxo
  exact supportedLeaf_fixed_side_ray r s w o hr hs hw hsub p hp j (Or.inr ⟨hpj, hside⟩) a ha

theorem supportedLeaf_fixed_upper_strip (r s w : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (hw : o ∈ interior w.closed) (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (j : Fin 2) (hside : s.hi j ≤ r.hi j) (x : PlanePoint) (hxj : r.hi j ≤ x j)
    (hxo : ∀ k, k ≠ j → r.lo k ≤ x k ∧ x k ≤ r.hi k) :
    supportedLeaf r s w o hr hs hw hsub x = x := by
  obtain ⟨p, hp, a, ha, hpj, rfl⟩ := upper_side_ray r o hr j x hxj hxo
  exact supportedLeaf_fixed_side_ray r s w o hr hs hw hsub p hp j (Or.inl ⟨hpj, hside⟩) a ha

#print axioms lower_side_ray
#print axioms upper_side_ray
#print axioms supportedLeaf_fixed_lower_strip
#print axioms supportedLeaf_fixed_upper_strip

end Conj1.LetterA.Forest

end
