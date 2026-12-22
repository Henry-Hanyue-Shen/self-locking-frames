import Conj1.LetterAForestLocalLeaf

/-! Lower-end absorption, allowing a terminal wider than the incoming tube. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem lowerEnd_ambient_extension (r s : Rect) (E : Set PlanePoint)
    (j : Fin 2) (k : ℝ) (hlo : r.lo j < k) (hk : k ≤ r.hi j)
    (hnear : s.hi j ≤ k) (o : PlanePoint)
    (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed)
    (hE : IsClosed E)
    (hCE : Disjoint (Leaf.intervalReplace r j (r.lo j) k hlo).closed E)
    (hSE : Disjoint s.closed E) :
    ∃ h : PlanePoint ≃ₜ PlanePoint,
      h '' (r.closed ∪ E) = (r.closed ∪ E) ∪ s.closed ∧ ∀ x ∈ E, h x = x := by
  let c := Leaf.intervalReplace r j (r.lo j) k hlo
  have hoc : o ∈ interior c.closed := by
    apply (Leaf.mem_interior_intervalReplace r j (r.lo j) k hlo o).mpr
    have hro := hor
    have hso := hos
    rw [GlueGeom.rect_interior_eq_pi] at hro hso
    refine ⟨⟨(hro j (Set.mem_univ j)).1, ?_⟩, ?_⟩
    · exact (hso j (Set.mem_univ j)).2.trans_le hnear
    · intro z hz
      exact hro z (Set.mem_univ z)
  have hd : Disjoint (c.closed ∪ s.closed) E := hCE.union_left hSE
  obtain ⟨α, hα, hfixE⟩ := exists_localLeaf_avoiding c s o hoc hos E hE hd
  let h := localLeaf c s o hoc hos α hα
  let R : Set PlanePoint := r.closed ∩ {x | k ≤ x j}
  have hsplit : r.closed = c.closed ∪ R := by
    ext x
    constructor
    · intro hx
      by_cases hxj : k ≤ x j
      · exact Or.inr ⟨hx, hxj⟩
      · left
        apply (Leaf.mem_intervalReplace r j (r.lo j) k hlo x).mpr
        exact ⟨⟨(hx j).1, (lt_of_not_ge hxj).le⟩, fun z _ => hx z⟩
    · rintro (hx | hx)
      · obtain ⟨hj, ho⟩ := (Leaf.mem_intervalReplace r j (r.lo j) k hlo x).mp hx
        intro z
        by_cases hz : z = j
        · subst z
          exact ⟨hj.1, hj.2.trans hk⟩
        · exact ho z hz
      · exact hx.1
  have hfixR : ∀ x ∈ R, h x = x := by
    intro x hx
    apply localLeaf_fixed_upper_strip c s o hoc hos α hα j
    · simpa [c, Leaf.intervalReplace] using hnear
    · simpa [c, Leaf.intervalReplace] using hx.2
    · intro z hz
      simpa [c, Leaf.intervalReplace, hz] using hx.1 z
  have himR : h '' R = R := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      rw [hfixR y hy] at he
      exact he ▸ hy
    · intro hx
      exact ⟨x, hx, hfixR x hx⟩
  have himE : h '' E = E := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩
      rw [hfixE y hy] at he
      exact he ▸ hy
    · intro hx
      exact ⟨x, hx, hfixE x hx⟩
  refine ⟨h, ?_, hfixE⟩
  rw [hsplit, Set.image_union, Set.image_union, localLeaf_image, himR, himE]
  ext x
  simp only [Set.mem_union]
  tauto

#print axioms lowerEnd_ambient_extension

end Conj1.LetterA.Forest

end
