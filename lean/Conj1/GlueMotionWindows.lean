import Mathlib
import Conj1.GlueMotion

/-!
# Full-window and permanent bridge-residue inequalities

These are finite geometric classifiers, over explicit final boxes. They
include local old frames and low connections. Foreign routing still has to
supply the stated coordinate/window inequalities for every actual box.
-/
namespace Conj1
namespace GlueMotion

open GlueGeom

def CoordinateGap (a b : Box) (i : Axis) (s : ℝ) : Prop :=
  a.hi i + s ≤ b.lo i ∨ b.hi i ≤ a.lo i + s

theorem endpoint_of_coordinate {a b : Box} {u v : Point} {i : Axis}
    (he : u i = v i) (hg : CoordinateGap a b i (u i)) : EndpointClear a b u v := by
  refine ⟨i, ?_⟩
  rcases hg with hg | hg
  · exact Or.inl ⟨hg, by simpa [← he] using hg⟩
  · exact Or.inr ⟨hg, by simpa [← he] using hg⟩

theorem ray_of_transverse {a b : Box} {u : Point} {d : Dir} {i : Axis}
    (hne : i ≠ d.axis) (hg : CoordinateGap a b i (u i)) : RayClear a b u d := by
  have hv : d.vec i = 0 := by simp [Dir.vec, hne]
  refine ⟨i, ?_⟩
  rcases hg with hg | hg
  · exact Or.inl ⟨hg, by rw [hv]⟩
  · exact Or.inr ⟨hg, by rw [hv]⟩

/-- Complete +y short sweep: foreign x/z windows or one-sided y separation. -/
def XShortClass (a b : Box) (h : ℝ) : Prop :=
  CoordinateGap a b .x 0 ∨ CoordinateGap a b .z 0 ∨
  a.hi .y + 12*h ≤ b.lo .y ∨ b.hi .y ≤ a.lo .y

/-- The +x tail uses an unchanged yz window or material behind the X slab. -/
def XTailClass (a b : Box) (h : ℝ) : Prop :=
  b.hi .x ≤ a.lo .x ∨ CoordinateGap a b .y (12*h) ∨ CoordinateGap a b .z 0

theorem xShort_endpoint {a b : Box} {h : ℝ} (hh : 0 ≤ h)
    (hc : XShortClass a b h) : EndpointClear a b 0 (xyz 0 (12*h) 0) := by
  rcases hc with hx | hz | hy | hy
  · exact endpoint_of_coordinate (i := .x) rfl hx
  · exact endpoint_of_coordinate (i := .z) rfl hz
  · refine ⟨.y, Or.inl ⟨?_, hy⟩⟩
    change a.hi .y + 0 ≤ b.lo .y
    linarith
  · refine ⟨.y, Or.inr ⟨?_, ?_⟩⟩ <;> dsimp [xyz] <;> linarith

theorem xTail_ray {a b : Box} {h : ℝ} (hc : XTailClass a b h) :
    RayClear a b (xyz 0 (12*h) 0) .posX := by
  rcases hc with hx | hy | hz
  · exact ⟨.x, Or.inr ⟨by simpa [xyz] using hx, by norm_num [Dir.vec, Dir.axis, Dir.sign]⟩⟩
  · exact ray_of_transverse (i := .y) (by decide) hy
  · exact ray_of_transverse (i := .z) (by decide) hz

theorem xTable_of_classification {A B : List Box} {h : ℝ} (hh : 0 ≤ h)
    (hshort : ∀ a ∈ A, ∀ b ∈ B, XShortClass a b h)
    (htail : ∀ a ∈ A, ∀ b ∈ B, XTailClass a b h) : XTable A B h := by
  exact ⟨fun a ha b hb => xShort_endpoint hh (hshort a ha b hb),
    fun a ha b hb => xTail_ray (htail a ha b hb)⟩

/-- Includes full pending-root Y material, regardless of its eventual path. -/
def YShortClass (a b : Box) (Δ : ℝ) : Prop :=
  CoordinateGap a b .y 0 ∨ CoordinateGap a b .z 0 ∨
  a.hi .x ≤ b.lo .x ∨ b.hi .x ≤ a.lo .x - Δ

def YTailClass (a b : Box) (Δ : ℝ) : Prop :=
  b.hi .y ≤ a.lo .y ∨ CoordinateGap a b .x (-Δ) ∨ CoordinateGap a b .z 0

theorem yShort_endpoint {a b : Box} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hc : YShortClass a b Δ) : EndpointClear a b 0 (xyz (-Δ) 0 0) := by
  rcases hc with hy | hz | hx | hx
  · exact endpoint_of_coordinate (i := .y) rfl hy
  · exact endpoint_of_coordinate (i := .z) rfl hz
  · refine ⟨.x, Or.inl ⟨?_, ?_⟩⟩ <;> dsimp [xyz] <;> linarith
  · refine ⟨.x, Or.inr ⟨?_, ?_⟩⟩ <;> dsimp [xyz] <;> linarith

theorem yTail_ray {a b : Box} {Δ : ℝ} (hc : YTailClass a b Δ) :
    RayClear a b (xyz (-Δ) 0 0) .posY := by
  rcases hc with hy | hx | hz
  · exact ⟨.y, Or.inr ⟨by simpa [xyz] using hy, by norm_num [Dir.vec, Dir.axis, Dir.sign]⟩⟩
  · exact ray_of_transverse (i := .x) (by decide) hx
  · exact ray_of_transverse (i := .z) (by decide) hz

theorem yTable_of_classification {A B : List Box} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hshort : ∀ a ∈ A, ∀ b ∈ B, YShortClass a b Δ)
    (htail : ∀ a ∈ A, ∀ b ∈ B, YTailClass a b Δ) : YTable A B Δ := by
  exact ⟨fun a ha b hb => yShort_endpoint hΔ (hshort a ha b hb),
    fun a ha b hb => yTail_ray (htail a ha b hb)⟩

/-- A root's first +z lift uses slot-side separation or a z half-space. -/
def RootLiftClass (a b : Box) (h : ℝ) : Prop :=
  CoordinateGap a b .x 0 ∨ CoordinateGap a b .y 0 ∨
  b.hi .z ≤ a.lo .z ∨ a.hi .z + 5*h ≤ b.lo .z

theorem rootLift_endpoint {a b : Box} {h : ℝ} (hh : 0 ≤ h)
    (hc : RootLiftClass a b h) : EndpointClear a b 0 (xyz 0 0 (5*h)) := by
  rcases hc with hx | hy | hz | hz
  · exact endpoint_of_coordinate (i := .x) rfl hx
  · exact endpoint_of_coordinate (i := .y) rfl hy
  · refine ⟨.z, Or.inr ⟨?_, ?_⟩⟩ <;> dsimp [xyz] <;> linarith
  · refine ⟨.z, Or.inl ⟨?_, ?_⟩⟩ <;> dsimp [xyz] <;> linarith

/-- c+4h equals the lifted lower face: legal boundary sliding is included.
This applies to complete old slots, new high frames and their low gates. -/
theorem lifted_frame_gap {a b : Box} {c h : ℝ}
    (ha : c-h ≤ a.lo .z) (hb : b.hi .z ≤ c+4*h) :
    CoordinateGap a b .z (5*h) := by
  right
  linarith

theorem rootZ_local_frames_table {A B : List Box} {c h Δ Θ : ℝ} (hh : 0 ≤ h)
    (ha : ∀ a ∈ A, c-h ≤ a.lo .z)
    (hb : ∀ b ∈ B, b.hi .z ≤ c+4*h)
    (hlift : ∀ a ∈ A, ∀ b ∈ B, RootLiftClass a b h) : RootZTable A B h Δ Θ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a hA b hB
    exact rootLift_endpoint hh (hlift a hA b hB)
  · intro a hA b hB
    exact endpoint_of_coordinate (i := .z) rfl (lifted_frame_gap (ha a hA) (hb b hB))
  · intro a hA b hB
    exact endpoint_of_coordinate (i := .z) rfl (lifted_frame_gap (ha a hA) (hb b hB))
  · intro a hA b hB
    refine ⟨.z, Or.inr ⟨?_, by norm_num [Dir.vec, Dir.axis, Dir.sign]⟩⟩
    dsimp [xyz]
    linarith [ha a hA, hb b hB]

/- -/
def YZReturnClass (a : Box) (b0 x0 h Δ : ℝ) : Prop :=
  a.hi .y ≤ b0-h ∨ b0+h ≤ a.lo .y ∨ x0+Δ+4*h ≤ a.lo .x

theorem yzReturn_initial_gap {a b : Box} {b0 x0 h Δ : ℝ}
    (hh : 0 ≤ h) (hΔ : 0 ≤ Δ)
    (hby : b0-h ≤ b.lo .y ∧ b.hi .y ≤ b0+h)
    (hbx : b.hi .x ≤ x0+2*h)
    (hc : YZReturnClass a b0 x0 h Δ) :
    EndpointClear a b 0 (xyz (-Δ) 0 0) := by
  rcases hc with hy | hy | hx
  · apply endpoint_of_coordinate (u := 0) (v := xyz (-Δ) 0 0) (i := .y) rfl
    left
    change a.hi .y + 0 ≤ b.lo .y
    linarith [hby.1]
  · apply endpoint_of_coordinate (u := 0) (v := xyz (-Δ) 0 0) (i := .y) rfl
    right
    change b.hi .y ≤ a.lo .y + 0
    linarith [hby.2]
  · refine ⟨.x, Or.inr ⟨?_, ?_⟩⟩ <;> dsimp [xyz] <;> linarith

theorem yzReturn_lift_gap {a b : Box} {b0 x0 h Δ : ℝ}
    (hh : 0 ≤ h) (hby : b0-h ≤ b.lo .y ∧ b.hi .y ≤ b0+h)
    (hbx : b.hi .x ≤ x0+2*h)
    (hc : YZReturnClass a b0 x0 h Δ) :
    EndpointClear a b (xyz (-Δ) 0 0) (xyz (-Δ) 0 (5*h)) := by
  rcases hc with hy | hy | hx
  · apply endpoint_of_coordinate (u := xyz (-Δ) 0 0)
      (v := xyz (-Δ) 0 (5*h)) (i := .y) rfl
    left
    change a.hi .y + 0 ≤ b.lo .y
    linarith [hby.1]
  · apply endpoint_of_coordinate (u := xyz (-Δ) 0 0)
      (v := xyz (-Δ) 0 (5*h)) (i := .y) rfl
    right
    change b.hi .y ≤ a.lo .y + 0
    linarith [hby.2]
  · apply endpoint_of_coordinate (u := xyz (-Δ) 0 0)
      (v := xyz (-Δ) 0 (5*h)) (i := .x) rfl
    right
    change b.hi .x ≤ a.lo .x + (-Δ)
    linarith

/-- Full four-stage Z motion for ALL permanent YZ bridge return boxes against
ALL boxes of the local host fixture. Low connections can instead use the
same z half-space; no part is discarded after the wedge is removed. -/
theorem yz_bridge_returns_table {A B : List Box} {b0 x0 c h Δ Θ : ℝ}
    (hh : 0 ≤ h) (hΔ : 0 ≤ Δ)
    (ha : ∀ a ∈ A, c-h ≤ a.lo .z)
    (hb : ∀ b ∈ B, (b0-h ≤ b.lo .y ∧ b.hi .y ≤ b0+h) ∧
      b.hi .x ≤ x0+2*h ∧ b.hi .z ≤ c+3*h)
    (hclass : ∀ a ∈ A, YZReturnClass a b0 x0 h Δ) : ZTable A B h Δ Θ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a hA b hB
    exact yzReturn_initial_gap hh hΔ (hb b hB).1 (hb b hB).2.1 (hclass a hA)
  · intro a hA b hB
    exact yzReturn_lift_gap hh (hb b hB).1 (hb b hB).2.1 (hclass a hA)
  · intro a hA b hB
    apply endpoint_of_coordinate (u := xyz (-Δ) 0 (5*h))
      (v := xyz (-Δ) (-Θ) (5*h)) (i := .z) rfl
    right
    change b.hi .z ≤ a.lo .z + 5*h
    linarith [ha a hA, (hb b hB).2.2]
  · intro a hA b hB
    refine ⟨.z, Or.inr ⟨?_, by norm_num [Dir.vec, Dir.axis, Dir.sign]⟩⟩
    dsimp [xyz]
    linarith [ha a hA, (hb b hB).2.2]

/-- Below-cap host connection pieces remain safe during the long horizontal
leg and the complete lift. The first strictness is not needed for motion. -/
theorem low_gate_negative_and_lift {a b : Box} {c h Δ : ℝ} (hh : 0 ≤ h)
    (ha : c-h ≤ a.lo .z) (hb : b.hi .z ≤ c-h) :
    EndpointClear a b 0 (xyz (-Δ) 0 0) ∧
    EndpointClear a b (xyz (-Δ) 0 0) (xyz (-Δ) 0 (5*h)) := by
  constructor
  · apply endpoint_of_coordinate (u := 0) (v := xyz (-Δ) 0 0) (i := .z) rfl
    right
    change b.hi .z ≤ a.lo .z + 0
    linarith
  · refine ⟨.z, Or.inr ⟨?_, ?_⟩⟩ <;> dsimp [xyz] <;> linarith

#print axioms xTable_of_classification
#print axioms yTable_of_classification
#print axioms rootZ_local_frames_table
#print axioms yz_bridge_returns_table
#print axioms low_gate_negative_and_lift
end GlueMotion
end Conj1
