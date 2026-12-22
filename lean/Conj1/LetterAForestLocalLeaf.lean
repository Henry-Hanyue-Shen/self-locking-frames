import Conj1.LetterAForestLocalize
import Conj1.LetterAForestSideRays
import Conj1.LetterACollar

/-! Localized leaf maps at an arbitrary center and a literal one-sided terminal
absorption theorem. Only closed-set clearance from the new collar and leaf is
needed; the incoming remainder is fixed by the proved side-ray geometry. -/

noncomputable section

namespace Conj1.LetterA.Forest

def localLeaf (r s : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed) (α : ℝ) (hα : 1 < α) :
    PlanePoint ≃ₜ PlanePoint :=
  (Leaf.recenter o).trans ((localizedExpansion (Leaf.recenteredRect o r) (Leaf.recenteredRect o s)
    (Leaf.recentered_zero_interior o r hr) (Leaf.recentered_zero_interior o s hs) α hα).trans
      (Leaf.recenter o).symm)

theorem localLeaf_image (r s : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed) (α : ℝ) (hα : 1 < α) :
    localLeaf r s o hr hs α hα '' r.closed = r.closed ∪ s.closed := by
  let e := Leaf.recenter o
  let h := localizedExpansion (Leaf.recenteredRect o r) (Leaf.recenteredRect o s)
    (Leaf.recentered_zero_interior o r hr) (Leaf.recentered_zero_interior o s hs) α hα
  have hc : localLeaf r s o hr hs α hα '' r.closed = e.symm '' (h '' (e '' r.closed)) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [hc, Leaf.recenter_image_rect, localizedExpansion_image]
  have he : e '' (r.closed ∪ s.closed) =
      (Leaf.recenteredRect o r).closed ∪ (Leaf.recenteredRect o s).closed := by
    rw [Set.image_union, Leaf.recenter_image_rect, Leaf.recenter_image_rect]
  rw [← he, Set.image_image]
  simp only [Function.comp_def, e.symm_apply_apply, Set.image_id']

theorem localLeaf_fixed_side_ray (r s : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed) (α : ℝ) (hα : 1 < α)
    (p : PlanePoint) (hp : p ∈ r.closed) (j : Fin 2)
    (hside : (p j = r.hi j ∧ s.hi j ≤ r.hi j) ∨
      (p j = r.lo j ∧ r.lo j ≤ s.lo j)) (a : ℝ) (ha : 0 ≤ a) :
    localLeaf r s o hr hs α hα (a • (p - o) + o) = a • (p - o) + o := by
  let e := Leaf.recenter o
  have hp' : e p ∈ (Leaf.recenteredRect o r).closed := by
    rw [← Leaf.recenter_image_rect o r]
    exact ⟨p, hp, rfl⟩
  have hside' : ((e p) j = (Leaf.recenteredRect o r).hi j ∧
      (Leaf.recenteredRect o s).hi j ≤ (Leaf.recenteredRect o r).hi j) ∨
      ((e p) j = (Leaf.recenteredRect o r).lo j ∧
        (Leaf.recenteredRect o r).lo j ≤ (Leaf.recenteredRect o s).lo j) := by
    rcases hside with ⟨he, hb⟩ | ⟨he, hb⟩
    · exact Or.inl ⟨congrArg (fun z => z - o j) he, sub_le_sub_right hb _⟩
    · exact Or.inr ⟨congrArg (fun z => z - o j) he, sub_le_sub_right hb _⟩
  have hc : e (a • (p - o) + o) = a • e p := by
    change (a • (p - o) + o) - o = a • (p - o)
    exact add_sub_cancel_right _ _
  change e.symm (localizedExpansion _ _ _ _ _ _ (e (a • (p - o) + o))) = _
  rw [hc, localizedExpansion_fixed_side_ray _ _ _ _ _ _ (e p) hp' j hside' a ha]
  rfl

theorem localLeaf_fixed_lower_strip (r s : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed) (α : ℝ) (hα : 1 < α)
    (j : Fin 2) (hside : r.lo j ≤ s.lo j) (x : PlanePoint) (hxj : x j ≤ r.lo j)
    (hxo : ∀ k, k ≠ j → r.lo k ≤ x k ∧ x k ≤ r.hi k) :
    localLeaf r s o hr hs α hα x = x := by
  obtain ⟨p, hp, a, ha, hpj, rfl⟩ := lower_side_ray r o hr j x hxj hxo
  exact localLeaf_fixed_side_ray r s o hr hs α hα p hp j (Or.inr ⟨hpj, hside⟩) a ha

theorem localLeaf_fixed_upper_strip (r s : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed) (α : ℝ) (hα : 1 < α)
    (j : Fin 2) (hside : s.hi j ≤ r.hi j) (x : PlanePoint) (hxj : r.hi j ≤ x j)
    (hxo : ∀ k, k ≠ j → r.lo k ≤ x k ∧ x k ≤ r.hi k) :
    localLeaf r s o hr hs α hα x = x := by
  obtain ⟨p, hp, a, ha, hpj, rfl⟩ := upper_side_ray r o hr j x hxj hxo
  exact localLeaf_fixed_side_ray r s o hr hs α hα p hp j (Or.inl ⟨hpj, hside⟩) a ha

theorem exists_localLeaf_avoiding (r s : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (E : Set PlanePoint) (hE : IsClosed E) (hd : Disjoint (r.closed ∪ s.closed) E) :
    ∃ α : ℝ, ∃ hα : 1 < α, ∀ x ∈ E, localLeaf r s o hr hs α hα x = x := by
  let e := Leaf.recenter o
  have hE' : IsClosed (e '' E) := e.isClosedMap E hE
  have hd' : Disjoint ((Leaf.recenteredRect o r).closed ∪ (Leaf.recenteredRect o s).closed)
      (e '' E) := by
    rw [← Leaf.recenter_image_rect o r, ← Leaf.recenter_image_rect o s, ← Set.image_union]
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.mp hd hx ((e.injective he) ▸ hy)
  obtain ⟨α, hα, hfix⟩ := exists_localizedExpansion_avoiding
    (Leaf.recenteredRect o r) (Leaf.recenteredRect o s)
    (Leaf.recentered_zero_interior o r hr) (Leaf.recentered_zero_interior o s hs)
    (e '' E) hE' hd'
  refine ⟨α, hα, ?_⟩
  intro x hx
  change e.symm (localizedExpansion _ _ _ _ α hα (e x)) = x
  rw [hfix (e x) ⟨x, hx, rfl⟩, e.symm_apply_apply]

/-- Exact ambient terminal absorption through the upper end of an old tube.
The terminal may be arbitrarily wide laterally or extend past the old end.
The only near-side requirement is `k ≤ s.lo j`. -/
theorem upperEnd_ambient_extension (r s : Rect) (E : Set PlanePoint)
    (j : Fin 2) (k : ℝ) (hlo : r.lo j ≤ k) (hk : k < r.hi j)
    (hnear : k ≤ s.lo j) (o : PlanePoint)
    (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed)
    (hE : IsClosed E)
    (hCE : Disjoint (Leaf.intervalReplace r j k (r.hi j) hk).closed E)
    (hSE : Disjoint s.closed E) :
    ∃ h : PlanePoint ≃ₜ PlanePoint,
      h '' (r.closed ∪ E) = (r.closed ∪ E) ∪ s.closed ∧ ∀ x ∈ E, h x = x := by
  let c := Leaf.intervalReplace r j k (r.hi j) hk
  have hoc : o ∈ interior c.closed := by
    apply (Leaf.mem_interior_intervalReplace r j k (r.hi j) hk o).mpr
    have hro := hor
    have hso := hos
    rw [GlueGeom.rect_interior_eq_pi] at hro hso
    refine ⟨⟨?_, (hro j (Set.mem_univ j)).2⟩, ?_⟩
    · exact hnear.trans_lt (hso j (Set.mem_univ j)).1
    · intro z hz
      exact hro z (Set.mem_univ z)
  have hd : Disjoint (c.closed ∪ s.closed) E := hCE.union_left hSE
  obtain ⟨α, hα, hfixE⟩ := exists_localLeaf_avoiding c s o hoc hos E hE hd
  let h := localLeaf c s o hoc hos α hα
  let R : Set PlanePoint := r.closed ∩ {x | x j ≤ k}
  have hsplit : r.closed = c.closed ∪ R := by
    ext x
    constructor
    · intro hx
      by_cases hxj : x j ≤ k
      · exact Or.inr ⟨hx, hxj⟩
      · left
        apply (Leaf.mem_intervalReplace r j k (r.hi j) hk x).mpr
        exact ⟨⟨(lt_of_not_ge hxj).le, (hx j).2⟩, fun z _ => hx z⟩
    · rintro (hx | hx)
      · obtain ⟨hj, ho⟩ := (Leaf.mem_intervalReplace r j k (r.hi j) hk x).mp hx
        intro z
        by_cases hz : z = j
        · subst z
          exact ⟨hlo.trans hj.1, hj.2⟩
        · exact ho z hz
      · exact hx.1
  have hfixR : ∀ x ∈ R, h x = x := by
    intro x hx
    apply localLeaf_fixed_lower_strip c s o hoc hos α hα j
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

#print axioms exists_localLeaf_avoiding
#print axioms upperEnd_ambient_extension

end Conj1.LetterA.Forest

end
