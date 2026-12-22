import Conj1.GadgetsProfileTools
import Conj1.GadgetsTypes

/-!
# Letter A: exact local segment and trimmed face contacts

This module proves local coordinate facts only.  In local coordinates the
receiver has normal x, the tongue has normal y, and the contact runs along z.
The global routing and simple-polygon obligations are not premises hidden in
these results and are not established here.
-/

noncomputable section

namespace Conj1.LetterA.Local

open Gadgets

def receiverRect (b t ρ : ℝ) (hρ : 0 < ρ) : Rect :=
  rawRect b t (-ρ) ρ (-ρ) ρ (by linarith) (by linarith)

def tongueRect (a t ρ d w : ℝ) (hρ : 0 < ρ) (hdw : d < w) : Rect :=
  rawRect a t d w (-ρ / 2) (ρ / 2) hdw (by linarith)

def receiverBox (a b t ρ h : ℝ) (hρ : 0 < ρ) (hh : 0 ≤ h) : Box :=
  (receiverRect b t ρ hρ).extrude .x a h hh

def tongueBox (a b t ρ h w : ℝ) (hρ : 0 < ρ) (hh : 0 ≤ h)
    (hhw : h < w) : Box :=
  (tongueRect a t ρ h w hρ hhw).extrude .y b h hh

theorem mem_receiverBox (a b t ρ h : ℝ) (hρ : 0 < ρ) (hh : 0 ≤ h)
    (p : Point) :
    p ∈ (receiverBox a b t ρ h hρ hh).closed ↔
      (a - h ≤ p .x ∧ p .x ≤ a + h) ∧
      (b - ρ ≤ p .y ∧ p .y ≤ b + ρ) ∧
      (t - ρ ≤ p .z ∧ p .z ≤ t + ρ) := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · simpa [receiverBox, receiverRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hp .x
    · simpa [receiverBox, receiverRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hp .y
    · simpa [receiverBox, receiverRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hp .z
  · rintro ⟨hx, hy, hz⟩ i
    cases i
    · simpa [receiverBox, receiverRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hx
    · simpa [receiverBox, receiverRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hy
    · simpa [receiverBox, receiverRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hz

theorem mem_tongueBox (a b t ρ h w : ℝ) (hρ : 0 < ρ) (hh : 0 ≤ h)
    (hhw : h < w) (p : Point) :
    p ∈ (tongueBox a b t ρ h w hρ hh hhw).closed ↔
      (a + h ≤ p .x ∧ p .x ≤ a + w) ∧
      (b - h ≤ p .y ∧ p .y ≤ b + h) ∧
      (t - ρ / 2 ≤ p .z ∧ p .z ≤ t + ρ / 2) := by
  constructor
  · intro hp
    refine ⟨?_, ?_, ?_⟩
    · simpa [tongueBox, tongueRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hp .x
    · simpa [tongueBox, tongueRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hp .y
    · simpa [tongueBox, tongueRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hp .z
  · rintro ⟨hx, hy, hz⟩ i
    cases i
    · simpa [tongueBox, tongueRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hx
    · simpa [tongueBox, tongueRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hy
    · simpa [tongueBox, tongueRect, Rect.extrude, Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div]
        using hz

/-- Exact intersection after the tongue is trimmed by the half-thickness.
At `h = 0` this is a segment, not just a subset of the intersection. -/
theorem intersection_exact (a b t ρ h w : ℝ) (hρ : 0 < ρ) (hh : 0 ≤ h)
    (hhρ : h ≤ ρ) (hhw : h < w) :
    (receiverBox a b t ρ h hρ hh).closed ∩
        (tongueBox a b t ρ h w hρ hh hhw).closed =
      {p | p .x = a + h ∧ (b - h ≤ p .y ∧ p .y ≤ b + h) ∧
        (t - ρ / 2 ≤ p .z ∧ p .z ≤ t + ρ / 2)} := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, mem_receiverBox, mem_tongueBox]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, ⟨hx', hy', hz'⟩⟩
    exact ⟨le_antisymm hx.2 hx'.1, hy', hz'⟩
  · rintro ⟨hx, hy, hz⟩
    constructor
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hy.1, hy.2, hz.1, hz.2]
    · refine ⟨⟨?_, ?_⟩, hy, hz⟩ <;> linarith

theorem zero_intersection_exact (a b t ρ w : ℝ) (hρ : 0 < ρ) (hw : 0 < w) :
    (receiverBox a b t ρ 0 hρ le_rfl).closed ∩
        (tongueBox a b t ρ 0 w hρ le_rfl hw).closed =
      {p | p .x = a ∧ p .y = b ∧
        (t - ρ / 2 ≤ p .z ∧ p .z ≤ t + ρ / 2)} := by
  rw [intersection_exact a b t ρ 0 w hρ le_rfl hρ.le hw]
  ext p
  simp only [Set.mem_setOf_eq, add_zero, sub_zero]
  constructor
  · rintro ⟨hx, hy, hz⟩
    exact ⟨hx, le_antisymm hy.2 hy.1, hz⟩
  · rintro ⟨hx, hy, hz⟩
    exact ⟨hx, ⟨hy.ge, hy.le⟩, hz⟩

/-- Both endpoints are strictly inside the receiver's planar profile. -/
theorem zero_segment_in_receiver_interior (a b t ρ : ℝ) (hρ : 0 < ρ)
    (p : Point) (hy : p .y = b)
    (hz : t - ρ / 2 ≤ p .z ∧ p .z ≤ t + ρ / 2) :
    Axis.x.project p ∈ interior (receiverRect b t ρ hρ).closed := by
  rw [GlueGeom.rect_interior_eq_pi]
  intro j _
  fin_cases j
  · change b + -ρ < p .y ∧ p .y < b + ρ
    rw [hy]
    constructor <;> linarith
  · change t + -ρ < p .z ∧ p .z < t + ρ
    constructor <;> linarith [hz.1, hz.2]

theorem zero_segment_in_tongue_boundary (a b t ρ w : ℝ) (hρ : 0 < ρ)
    (hw : 0 < w) (p : Point) (hx : p .x = a)
    (hz : t - ρ / 2 ≤ p .z ∧ p .z ≤ t + ρ / 2) :
    Axis.y.project p ∈ (tongueRect a t ρ 0 w hρ hw).closed ∧
      Axis.y.project p ∉ interior (tongueRect a t ρ 0 w hρ hw).closed := by
  constructor
  · intro j
    fin_cases j
    · change a + 0 ≤ p .x ∧ p .x ≤ a + w
      rw [hx]
      constructor <;> linarith
    · simpa [Axis.project, Axis.tangent, tongueRect, rawRect, uv, sub_eq_add_neg, neg_div] using hz
  · rw [GlueGeom.rect_interior_eq_pi]
    intro hi
    have hi0 := hi 0 (Set.mem_univ 0)
    simp [Axis.project, Axis.tangent, tongueRect, rawRect, uv, hx] at hi0

/-- The boundary above is also the topological frontier of the closed
rectangle; its straight supporting edge has coordinate `x = a`. -/
theorem zero_segment_in_tongue_frontier (a b t ρ w : ℝ) (hρ : 0 < ρ)
    (hw : 0 < w) (p : Point) (hx : p .x = a)
    (hz : t - ρ / 2 ≤ p .z ∧ p .z ≤ t + ρ / 2) :
    Axis.y.project p ∈ frontier (tongueRect a t ρ 0 w hρ hw).closed := by
  let r := tongueRect a t ρ 0 w hρ hw
  have hc : IsClosed r.closed := by
    have hr : closure (interior r.closed) = r.closed := by
      have hr' := (GlueGeom.rectangleProfile r).regular
      change closure (interior (GlueGeom.rectangleProfile r).carrier) =
        (GlueGeom.rectangleProfile r).carrier at hr'
      simpa only [GlueGeom.rectangleProfile_carrier] using hr'
    rw [← hr]
    exact isClosed_closure
  change Axis.y.project p ∈ closure r.closed \ interior r.closed
  rw [hc.closure_eq]
  exact zero_segment_in_tongue_boundary a b t ρ w hρ hw p hx hz

theorem segment_length_pos (t ρ : ℝ) (hρ : 0 < ρ) :
    0 < (t + ρ / 2) - (t - ρ / 2) := by linarith

def receiverPlate (a b t ρ h : ℝ) (hρ : 0 < ρ) (hh : 0 < h) : Plate where
  normal := .x
  support := a
  halfThickness := h
  thickness_pos := hh
  profile := GlueGeom.rectangleProfile (receiverRect b t ρ hρ)

def tonguePlate (a b t ρ h w : ℝ) (hρ : 0 < ρ) (hh : 0 < h)
    (hhw : h < w) : Plate where
  normal := .y
  support := b
  halfThickness := h
  thickness_pos := hh
  profile := GlueGeom.rectangleProfile (tongueRect a t ρ h w hρ hhw)

@[simp] theorem receiverPlate_solid (a b t ρ h : ℝ) (hρ : 0 < ρ) (hh : 0 < h) :
    (receiverPlate a b t ρ h hρ hh).solid =
      (receiverBox a b t ρ h hρ hh.le).closed := by
  ext p
  simp [Plate.solid, Plate.boxes, receiverPlate, GlueGeom.rectangleProfile, receiverBox]

@[simp] theorem tonguePlate_solid (a b t ρ h w : ℝ) (hρ : 0 < ρ) (hh : 0 < h)
    (hhw : h < w) :
    (tonguePlate a b t ρ h w hρ hh hhw).solid =
      (tongueBox a b t ρ h w hρ hh.le hhw).closed := by
  ext p
  simp [Plate.solid, Plate.boxes, tonguePlate, GlueGeom.rectangleProfile, tongueBox]

def contactFace (a b t ρ h : ℝ) (hρ : 0 < ρ) (hh : 0 < h) : FacePatch .x where
  box := rawBrick (xyz a b t) h h (-h) h (-ρ / 2) (ρ / 2)
    le_rfl (by linarith) (by linarith)
  flat := rfl
  positive := by
    intro i hi
    cases i
    · exact False.elim (hi rfl)
    · change b + -h < b + h
      linarith
    · change t + -ρ / 2 < t + ρ / 2
      linarith

theorem thick_face_contact (a b t ρ h w : ℝ) (hρ : 0 < ρ) (hh : 0 < h)
    (hhρ : h ≤ ρ) (hhw : h < w) :
    FaceContact (receiverPlate a b t ρ h hρ hh)
      (tonguePlate a b t ρ h w hρ hh hhw) := by
  refine ⟨.x, contactFace a b t ρ h hρ hh, ?_⟩
  rw [receiverPlate_solid, tonguePlate_solid,
    intersection_exact a b t ρ h w hρ hh.le hhρ hhw]
  intro p hp
  have hx := hp .x
  have hy := hp .y
  have hz := hp .z
  simp only [contactFace, rawBrick, xyz, Pi.add_apply] at hx hy hz
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

/-- The same positive-area contact patch survives inclusion in larger
profiles. Avoidance of extra contacts remains a separate global obligation. -/
theorem thick_face_contact_of_subsets (a b t ρ h w : ℝ) (hρ : 0 < ρ)
    (hh : 0 < h) (hhρ : h ≤ ρ) (hhw : h < w) (p q : Plate)
    (hp : (receiverBox a b t ρ h hρ hh.le).closed ⊆ p.solid)
    (hq : (tongueBox a b t ρ h w hρ hh.le hhw).closed ⊆ q.solid) :
    FaceContact p q := by
  obtain ⟨i, f, hf⟩ := thick_face_contact a b t ρ h w hρ hh hhρ hhw
  refine ⟨i, f, ?_⟩
  intro z hz
  have hs := hf hz
  rw [receiverPlate_solid, tonguePlate_solid] at hs
  exact ⟨hp hs.1, hq hs.2⟩

theorem box_interior_eq_pi (b : Box) :
    interior b.closed = Set.pi Set.univ (fun i => Set.Ioo (b.lo i) (b.hi i)) := by
  rw [Gadgets.box_closed_pi, interior_pi_set Set.finite_univ]
  simp only [interior_Icc]

/-- Actual topological interiors are disjoint, not merely the open boxes
used in the Model.Collision convention. -/
theorem thick_interiors_disjoint (a b t ρ h w : ℝ) (hρ : 0 < ρ) (hh : 0 < h)
    (hhw : h < w) :
    Disjoint (interior (receiverPlate a b t ρ h hρ hh).solid)
      (interior (tonguePlate a b t ρ h w hρ hh hhw).solid) := by
  rw [receiverPlate_solid, tonguePlate_solid]
  apply Set.disjoint_left.mpr
  intro p hp hq
  rw [box_interior_eq_pi] at hp hq
  have hx := hp Axis.x (Set.mem_univ Axis.x)
  have hx' := hq Axis.x (Set.mem_univ Axis.x)
  simp [receiverBox, tongueBox, receiverRect, tongueRect, Rect.extrude,
    Axis.tangent, rawRect, uv, sub_eq_add_neg, neg_div] at hx hx'
  linarith [hx.2, hx'.1]

#print axioms intersection_exact
#print axioms zero_intersection_exact
#print axioms zero_segment_in_receiver_interior
#print axioms zero_segment_in_tongue_boundary
#print axioms zero_segment_in_tongue_frontier
#print axioms thick_face_contact
#print axioms thick_interiors_disjoint

end Conj1.LetterA.Local

end
