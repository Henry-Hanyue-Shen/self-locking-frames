import Conj1.LetterAForestAmbient

/-! Supported leaf attachment at an arbitrary overlap point. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem recenter_mem_interior_iff (o : PlanePoint) (w : Rect) (x : PlanePoint) :
    Leaf.recenter o x ∈ interior (Leaf.recenteredRect o w).closed ↔ x ∈ interior w.closed := by
  rw [GlueGeom.rect_interior_eq_pi, GlueGeom.rect_interior_eq_pi]
  constructor <;> intro h j hj
  · have hh := h j hj
    change w.lo j - o j < x j - o j ∧ x j - o j < w.hi j - o j at hh
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  · have hh := h j hj
    change w.lo j - o j < x j - o j ∧ x j - o j < w.hi j - o j
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem recenter_guard (o : PlanePoint) (r s w : Rect)
    (hsub : r.closed ∪ s.closed ⊆ interior w.closed) :
    (Leaf.recenteredRect o r).closed ∪ (Leaf.recenteredRect o s).closed ⊆
      interior (Leaf.recenteredRect o w).closed := by
  intro x hx
  have he : (Leaf.recenter o) '' (r.closed ∪ s.closed) =
      (Leaf.recenteredRect o r).closed ∪ (Leaf.recenteredRect o s).closed := by
    rw [Set.image_union, Leaf.recenter_image_rect, Leaf.recenter_image_rect]
  rw [← he] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (recenter_mem_interior_iff o w y).mpr (hsub hy)

def supportedLeaf (r s w : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (hw : o ∈ interior w.closed) (hsub : r.closed ∪ s.closed ⊆ interior w.closed) :
    PlanePoint ≃ₜ PlanePoint :=
  (Leaf.recenter o).trans ((supportedRectangleExpansion
    (Leaf.recenteredRect o r) (Leaf.recenteredRect o s) (Leaf.recenteredRect o w)
    (Leaf.recentered_zero_interior o r hr) (Leaf.recentered_zero_interior o s hs)
    (Leaf.recentered_zero_interior o w hw) (recenter_guard o r s w hsub)).trans (Leaf.recenter o).symm)

theorem supportedLeaf_image (r s w : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (hw : o ∈ interior w.closed) (hsub : r.closed ∪ s.closed ⊆ interior w.closed) :
    supportedLeaf r s w o hr hs hw hsub '' r.closed = r.closed ∪ s.closed := by
  let e := Leaf.recenter o
  let h := supportedRectangleExpansion
    (Leaf.recenteredRect o r) (Leaf.recenteredRect o s) (Leaf.recenteredRect o w)
    (Leaf.recentered_zero_interior o r hr) (Leaf.recentered_zero_interior o s hs)
    (Leaf.recentered_zero_interior o w hw) (recenter_guard o r s w hsub)
  have hcomp : supportedLeaf r s w o hr hs hw hsub '' r.closed =
      e.symm '' (h '' (e '' r.closed)) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [hcomp]
  have he : e '' r.closed = (Leaf.recenteredRect o r).closed := Leaf.recenter_image_rect o r
  rw [he, supportedRectangleExpansion_image]
  have heu : e '' (r.closed ∪ s.closed) =
      (Leaf.recenteredRect o r).closed ∪ (Leaf.recenteredRect o s).closed := by
    rw [Set.image_union, Leaf.recenter_image_rect, Leaf.recenter_image_rect]
  rw [← heu, Set.image_image]
  simpa only [Function.comp_def, e.symm_apply_apply, Set.image_id']

theorem supportedLeaf_fixed_outside (r s w : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (hw : o ∈ interior w.closed) (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (x : PlanePoint) (hx : x ∉ interior w.closed) : supportedLeaf r s w o hr hs hw hsub x = x := by
  let e := Leaf.recenter o
  have hx' : e x ∉ interior (Leaf.recenteredRect o w).closed :=
    fun hh => hx ((recenter_mem_interior_iff o w x).mp hh)
  change e.symm (supportedRectangleExpansion _ _ _ _ _ _ _ (e x)) = x
  rw [supportedRectangleExpansion_fixed_outside _ _ _ _ _ _ _ _ hx', e.symm_apply_apply]

theorem supportedLeaf_fixed_side_ray (r s w : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (hw : o ∈ interior w.closed) (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (p : PlanePoint) (hp : p ∈ r.closed) (j : Fin 2)
    (hside : (p j = r.hi j ∧ s.hi j ≤ r.hi j) ∨
      (p j = r.lo j ∧ r.lo j ≤ s.lo j)) (a : ℝ) (ha : 0 ≤ a) :
    supportedLeaf r s w o hr hs hw hsub (a • (p - o) + o) = a • (p - o) + o := by
  let e := Leaf.recenter o
  have hp' : e p ∈ (Leaf.recenteredRect o r).closed := by
    rw [← Leaf.recenter_image_rect o r]
    exact ⟨p, hp, rfl⟩
  have hside' : ((e p) j = (Leaf.recenteredRect o r).hi j ∧
      (Leaf.recenteredRect o s).hi j ≤ (Leaf.recenteredRect o r).hi j) ∨
      ((e p) j = (Leaf.recenteredRect o r).lo j ∧
        (Leaf.recenteredRect o r).lo j ≤ (Leaf.recenteredRect o s).lo j) := by
    rcases hside with ⟨he, hb⟩ | ⟨he, hb⟩
    · left
      exact ⟨congrArg (fun z => z - o j) he, sub_le_sub_right hb _⟩
    · right
      exact ⟨congrArg (fun z => z - o j) he, sub_le_sub_right hb _⟩
  have hc : e (a • (p - o) + o) = a • e p := by
    change (a • (p - o) + o) - o = a • (p - o)
    exact add_sub_cancel_right _ _
  change e.symm (supportedRectangleExpansion _ _ _ _ _ _ _ (e (a • (p - o) + o))) = _
  rw [hc, supportedRectangleExpansion_fixed_side_ray _ _ _ _ _ _ _ (e p) hp' j hside' a ha]
  rfl

theorem supportedLeaf_image_union (r s w : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (hw : o ∈ interior w.closed) (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (E : Set PlanePoint)
    (hfix : ∀ x ∈ E, supportedLeaf r s w o hr hs hw hsub x = x) :
    supportedLeaf r s w o hr hs hw hsub '' (r.closed ∪ E) =
      (r.closed ∪ s.closed) ∪ E := by
  rw [Set.image_union, supportedLeaf_image r s w o hr hs hw hsub]
  have he : supportedLeaf r s w o hr hs hw hsub '' E = E := by
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      rw [hfix z hz] at he
      exact he ▸ hz
    · intro hx
      exact ⟨x, hx, hfix x hx⟩
  rw [he]

theorem AmbientState.leaf_attachment {I : Type*} {b : I → Detour.ClosedBox}
    (F : AmbientState b) (r s w : Rect) (o : PlanePoint)
    (hr : o ∈ interior r.closed) (hs : o ∈ interior s.closed)
    (hw : o ∈ interior w.closed) (hsub : r.closed ∪ s.closed ⊆ interior w.closed)
    (E : Set PlanePoint) (hcarrier : F.carrier = r.closed ∪ E)
    (hfix : ∀ x ∈ E, supportedLeaf r s w o hr hs hw hsub x = x) :
    (F.modify (supportedLeaf r s w o hr hs hw hsub)).carrier = F.carrier ∪ s.closed := by
  rw [F.modify_carrier, hcarrier, supportedLeaf_image_union r s w o hr hs hw hsub E hfix]
  ext x
  simp only [Set.mem_union]
  tauto

#print axioms supportedLeaf_image
#print axioms supportedLeaf_fixed_outside
#print axioms supportedLeaf_fixed_side_ray
#print axioms supportedLeaf_image_union
#print axioms AmbientState.leaf_attachment

end Conj1.LetterA.Forest

end
