import Mathlib
import Conj1.Model
import Conj1.BlockGeomLayout

/-!
# Actual-model paths and separation inequalities for block geometry

All path conclusions quantify over every point on finite segments and the
unbounded last ray. The first two segments still require the routed-layout
lemmas; an abstract singleton free mask is deliberately not used as a
substitute for these hypotheses.
-/

namespace Conj1
namespace BlockGeom

def UpperBound (p : Plate) (axis : Axis) (b : ℝ) : Prop :=
  ∀ box ∈ p.boxes, box.hi axis ≤ b

def LowerBound (p : Plate) (axis : Axis) (b : ℝ) : Prop :=
  ∀ box ∈ p.boxes, b ≤ box.lo axis

theorem box_normal_lo (p : Plate) (b : Box) (hb : b ∈ p.boxes) :
    b.lo p.normal = p.support - p.halfThickness := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
  simp [Rect.extrude]

theorem box_normal_hi (p : Plate) (b : Box) (hb : b ∈ p.boxes) :
    b.hi p.normal = p.support + p.halfThickness := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hb
  simp [Rect.extrude]

theorem normal_lowerBound (p : Plate) :
    LowerBound p p.normal (p.support - p.halfThickness) := by
  intro b hb
  exact (box_normal_lo p b hb).ge

theorem normal_upperBound (p : Plate) :
    UpperBound p p.normal (p.support + p.halfThickness) := by
  intro b hb
  exact (box_normal_hi p b hb).le

/-- Weak interval separation is enough for the open-box collision model;
it permits exactly the boundary sliding allowed by D4/D6. -/
theorem noCollision_of_box_separation (p q : Plate) (u : Point)
    (hsep : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, ∃ i : Axis,
      a.hi i + u i ≤ b.lo i ∨ b.hi i ≤ a.lo i + u i) :
    ¬ Collision p q u := by
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  obtain ⟨i, hi⟩ := hsep a ha b hb
  have hxi := hx i
  have hyi := hy i
  change a.lo i + u i < x i ∧ x i < a.hi i + u i at hxi
  rcases hi with hi | hi <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

theorem noCollision_of_upper_lower {p q : Plate} {u : Point} {i : Axis}
    {A B : ℝ} (hp : UpperBound p i A) (hq : LowerBound q i B)
    (hgap : A + u i ≤ B) : ¬ Collision p q u := by
  apply noCollision_of_box_separation p q u
  intro a ha b hb
  exact ⟨i, Or.inl (by linarith [hp a ha, hq b hb])⟩

theorem noCollision_of_lower_upper {p q : Plate} {u : Point} {i : Axis}
    {A B : ℝ} (hp : LowerBound p i A) (hq : UpperBound q i B)
    (hgap : B ≤ A + u i) : ¬ Collision p q u := by
  apply noCollision_of_box_separation p q u
  intro a ha b hb
  exact ⟨i, Or.inr (by linarith [hp a ha, hq b hb])⟩

/-- Projection separation survives ANY displacement in the omitted axis.
Each constituent-box pair may use a different separating transverse axis. -/
theorem noCollision_of_projection_separation {p q : Plate} {u : Point} {i : Axis}
    (hsep : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, ∃ j : Axis, j ≠ i ∧
      (a.hi j ≤ b.lo j ∨ b.hi j ≤ a.lo j))
    (hu : ∀ j, j ≠ i → u j = 0) : ¬ Collision p q u := by
  apply noCollision_of_box_separation p q u
  intro a ha b hb
  obtain ⟨j, hj, h⟩ := hsep a ha b hb
  exact ⟨j, by simpa only [hu j hj, add_zero] using h⟩

def twoStepPath (s1 s2 : AxisSegment) (d : Dir) : AxisPath :=
  ⟨[s1, s2], d⟩

/-- Exact trace decomposition, including both joins and the infinite tail. -/
theorem twoStepPath_trace {s1 s2 : AxisSegment} {d : Dir} {u : Point}
    (hu : u ∈ (twoStepPath s1 s2 d).trace) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ s1.length ∧ u = s1.direction.displacement t) ∨
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ s2.length ∧
      u = s1.offset + s2.direction.displacement t) ∨
    (∃ t : ℝ, 0 ≤ t ∧ u = s1.offset + s2.offset + d.displacement t) := by
  rcases hu with hpre | htail
  · rcases hpre with hfirst | hrest
    · exact Or.inl hfirst
    · rcases hrest with hsecond | hend
      · right
        left
        obtain ⟨t, ht, htop, heq⟩ := hsecond
        refine ⟨t, ht, htop, ?_⟩
        have heq' := (sub_eq_iff_eq_add).mp heq
        simpa only [add_comm] using heq'
      · right
        right
        have heq : u - s1.offset - s2.offset = 0 := hend
        refine ⟨0, le_rfl, ?_⟩
        simp only [Dir.displacement_zero, add_zero]
        have heq' := (sub_eq_zero.mp heq)
        exact (sub_eq_iff_eq_add).mp heq' |>.trans (add_comm _ _)
  · right
    right
    obtain ⟨t, ht, heq⟩ := htail
    refine ⟨t, ht, ?_⟩
    simpa only [twoStepPath, prefixEnd, add_zero, add_assoc] using heq

theorem twoStepPath_free {p q : Plate} {s1 s2 : AxisSegment} {d : Dir}
    (hfirst : ∀ t : ℝ, 0 ≤ t → t ≤ s1.length →
      ¬ Collision p q (s1.direction.displacement t))
    (hsecond : ∀ t : ℝ, 0 ≤ t → t ≤ s2.length →
      ¬ Collision p q (s1.offset + s2.direction.displacement t))
    (htail : ∀ t : ℝ, 0 ≤ t →
      ¬ Collision p q (s1.offset + s2.offset + d.displacement t)) :
    ∀ u ∈ (twoStepPath s1 s2 d).trace, ¬ Collision p q u := by
  intro u hu
  rcases twoStepPath_trace hu with h | h | h
  · obtain ⟨t, ht, htop, rfl⟩ := h
    exact hfirst t ht htop
  · obtain ⟨t, ht, htop, rfl⟩ := h
    exact hsecond t ht htop
  · obtain ⟨t, ht, rfl⟩ := h
    exact htail t ht

/- -/
def xPath (a A h : ℝ) (hh : 0 < h) (ha : a ≤ A) : AxisPath :=
  twoStepPath ⟨.posY, 12 * h, by positivity⟩
    ⟨.posX, A - a + 5 * h, normal_prefix_pos ha hh⟩ .negZ

/- -/
def yPath (b B h Delta : ℝ) (hh : 0 < h) (hb : b ≤ B)
    (hDelta : 0 < Delta) : AxisPath :=
  twoStepPath ⟨.negX, Delta, hDelta⟩
    ⟨.posY, B - b + 5 * h, normal_prefix_pos hb hh⟩ .negZ

/- -/
def zPath (h Delta : ℝ) (hh : 0 < h) (hDelta : 0 < Delta) : AxisPath :=
  twoStepPath ⟨.negX, Delta, hDelta⟩ ⟨.posZ, 5 * h, by positivity⟩ .negY

def keyPath : AxisPath := ⟨[], .posZ⟩

def xTail (a A h t : ℝ) : Point :=
  Dir.posY.displacement (12 * h) + Dir.posX.displacement (A - a + 5 * h) +
    Dir.negZ.displacement t

def yTail (b B h Delta t : ℝ) : Point :=
  Dir.negX.displacement Delta + Dir.posY.displacement (B - b + 5 * h) +
    Dir.negZ.displacement t

def zTail (h Delta t : ℝ) : Point :=
  Dir.negX.displacement Delta + Dir.posZ.displacement (5 * h) +
    Dir.negY.displacement t

@[simp] theorem xTail_x (a A h t : ℝ) : xTail a A h t .x = A - a + 5 * h := by
  simp [xTail, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

@[simp] theorem yTail_x (b B h Delta t : ℝ) : yTail b B h Delta t .x = -Delta := by
  simp [yTail, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

@[simp] theorem yTail_y (b B h Delta t : ℝ) : yTail b B h Delta t .y = B - b + 5 * h := by
  simp [yTail, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

@[simp] theorem zTail_x (h Delta t : ℝ) : zTail h Delta t .x = -Delta := by
  simp [zTail, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

@[simp] theorem zTail_z (h Delta t : ℝ) : zTail h Delta t .z = 5 * h := by
  simp [zTail, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

@[simp] theorem zTail_y (h Delta t : ℝ) : zTail h Delta t .y = -t := by
  simp [zTail, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

def zLift (Delta t : ℝ) : Point :=
  Dir.negX.displacement Delta + Dir.posZ.displacement t

@[simp] theorem zLift_x (Delta t : ℝ) : zLift Delta t .x = -Delta := by
  simp [zLift, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

@[simp] theorem zLift_y (Delta t : ℝ) : zLift Delta t .y = 0 := by
  simp [zLift, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

@[simp] theorem zLift_z (Delta t : ℝ) : zLift Delta t .z = t := by
  simp [zLift, Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

/-- All X infinite tails are safe once the actual global upper bound is
proved. The conclusion covers any t, and therefore every t >= 0. -/
theorem x_tail_free {p q : Plate} {a A h : ℝ} (hh : 0 < h)
    (hp : LowerBound p .x (a - h)) (hq : UpperBound q .x (A + 3 * h))
    (t : ℝ) : ¬ Collision p q (xTail a A h t) := by
  apply noCollision_of_lower_upper hp hq
  rw [xTail_x]
  linarith

/-- The Y tail avoids X by x and Y/Z by y. These are whole-plate bounds. -/
theorem y_tail_free {p q : Plate} {aMin aMax b B h : ℝ}
    (hh : 0 < h) (hsmall : h < 1 / 4)
    (hpx : UpperBound p .x (aMax + 3 * h))
    (hpy : LowerBound p .y (b - h))
    (hq : LowerBound q .x (aMin - h) ∨ UpperBound q .y (B + 3 * h))
    (t : ℝ) : ¬ Collision p q (yTail b B h (aMax - aMin + 1) t) := by
  rcases hq with hq | hq
  · apply noCollision_of_upper_lower hpx hq
    rw [yTail_x]
    linarith
  · apply noCollision_of_lower_upper hpy hq
    rw [yTail_y]
    linarith

theorem z_tail_avoids_x {p q : Plate} {aMin aMax h : ℝ}
    (hsmall : h < 1 / 4) (hp : UpperBound p .x (aMax + 3 * h))
    (hq : LowerBound q .x (aMin - h)) (t : ℝ) :
    ¬ Collision p q (zTail h (aMax - aMin + 1) t) := by
  apply noCollision_of_upper_lower hp hq
  rw [zTail_x]
  linarith

/-- All supports, including repeats, are handled; the arbitrary -y tail
does not change the separating z coordinate. -/
theorem z_tail_avoids_z {p q : Plate} {c d h gamma Delta : ℝ}
    (hh : 0 < h) (hscale : 20 * h < gamma)
    (hgap : c ≠ d → gamma ≤ |c - d|)
    (hplo : LowerBound p .z (c - h)) (hphi : UpperBound p .z (c + h))
    (hqlo : LowerBound q .z (d - h)) (hqhi : UpperBound q .z (d + h))
    (t : ℝ) : ¬ Collision p q (zTail h Delta t) := by
  rcases small_lift_separates hh hscale hgap with h | h
  · apply noCollision_of_upper_lower hphi hqlo
    rw [zTail_z]
    linarith
  · apply noCollision_of_lower_upper hplo hqhi
    rw [zTail_z]
    linarith

/-- Host main material, low gates, rear rows, and both orientations of
foreign xz-window separation. The height cap is essential for foreign
material ABOVE the finite protection box. All actual boxes need classification. -/
theorem z_lift_avoids_y {p q : Plate} {h Delta t : ℝ} (ht : 0 ≤ t)
    (htop : t ≤ 5 * h)
    (hboxes : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes,
      a.hi .x - Delta ≤ b.lo .x ∨
      b.hi .x ≤ a.lo .x - Delta ∨
      b.hi .z ≤ a.lo .z ∨
      a.hi .z + 5 * h ≤ b.lo .z ∨ a.hi .y ≤ b.lo .y) :
    ¬ Collision p q (zLift Delta t) := by
  apply noCollision_of_box_separation p q (zLift Delta t)
  intro a ha b hb
  rcases hboxes a ha b hb with hx | hx | hz | hz | hy
  · exact ⟨.x, Or.inl (by simpa only [zLift_x, sub_eq_add_neg] using hx)⟩
  · exact ⟨.x, Or.inr (by simpa only [zLift_x, sub_eq_add_neg] using hx)⟩
  · exact ⟨.z, Or.inr (by rw [zLift_z]; linarith)⟩
  · exact ⟨.z, Or.inl (by rw [zLift_z]; linarith)⟩
  · exact ⟨.y, Or.inl (by simpa only [zLift_y, add_zero] using hy)⟩

theorem z_tail_avoids_y {p q : Plate} {h Delta t : ℝ} (ht : 0 ≤ t)
    (hboxes : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes,
      a.hi .x - Delta ≤ b.lo .x ∨
      b.hi .x ≤ a.lo .x - Delta ∨
      b.hi .z ≤ a.lo .z + 5 * h ∨
      a.hi .z + 5 * h ≤ b.lo .z ∨ a.hi .y ≤ b.lo .y) :
    ¬ Collision p q (zTail h Delta t) := by
  apply noCollision_of_box_separation p q (zTail h Delta t)
  intro a ha b hb
  rcases hboxes a ha b hb with hx | hx | hz | hz | hy
  · exact ⟨.x, Or.inl (by simpa only [zTail_x, sub_eq_add_neg] using hx)⟩
  · exact ⟨.x, Or.inr (by simpa only [zTail_x, sub_eq_add_neg] using hx)⟩
  · exact ⟨.z, Or.inr (by simpa only [zTail_z] using hz)⟩
  · exact ⟨.z, Or.inl (by simpa only [zTail_z] using hz)⟩
  · exact ⟨.y, Or.inl (by rw [zTail_y]; linarith)⟩

#print axioms twoStepPath_free
#print axioms x_tail_free
#print axioms y_tail_free
#print axioms z_tail_avoids_z
#print axioms z_tail_avoids_y

end BlockGeom
end Conj1
