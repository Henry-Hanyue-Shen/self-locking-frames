import Mathlib
import Conj1.GlueMotionSchedule

/-! Literal global paths preserve z for X/Y/R, and never decrease z for
any role. These facts are used to discharge the actual low macro pieces. -/
namespace Conj1
namespace GlueMotion
open GlueGeom

private theorem segments_coord_nonnegative (i : Axis) (ss : List AxisSegment)
    (base : Point) (hb : 0 ≤ base i)
    (hd : ∀ s ∈ ss, 0 ≤ s.direction.vec i) :
    SegmentsSafe (fun u => 0 ≤ u i) base ss := by
  induction ss generalizing base with
  | nil => trivial
  | cons s ss ih =>
    have hs := hd s (List.mem_cons_self)
    constructor
    · intro t ht _
      change 0 ≤ base i + t * s.direction.vec i
      exact add_nonneg hb (mul_nonneg ht hs)
    · apply ih
      · change 0 ≤ base i + s.length * s.direction.vec i
        exact add_nonneg hb (mul_nonneg s.length_pos.le hs)
      · intro a ha
        exact hd a (List.mem_cons_of_mem s ha)

private theorem prefix_coord_nonnegative (i : Axis) (ss : List AxisSegment)
    (hd : ∀ s ∈ ss, 0 ≤ s.direction.vec i) : 0 ≤ prefixEnd ss i := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    change 0 ≤ s.length * s.direction.vec i + prefixEnd ss i
    exact add_nonneg (mul_nonneg s.length_pos.le (hd s List.mem_cons_self))
      (ih (fun a ha => hd a (List.mem_cons_of_mem s ha)))

private theorem path_coord_nonnegative (i : Axis) (path : AxisPath)
    (hd : ∀ s ∈ path.segments, 0 ≤ s.direction.vec i)
    (ht : 0 ≤ path.finalDirection.vec i) :
    ∀ u ∈ path.trace, 0 ≤ u i := by
  apply path_safe
  · exact le_rfl
  · exact segments_coord_nonnegative i _ 0 le_rfl hd
  · intro t h
    change 0 ≤ prefixEnd path.segments i + t * path.finalDirection.vec i
    exact add_nonneg (prefix_coord_nonnegative i _ hd) (mul_nonneg h ht)

private theorem segments_coord_zero (i : Axis) (ss : List AxisSegment)
    (base : Point) (hb : base i = 0)
    (hd : ∀ s ∈ ss, s.direction.vec i = 0) :
    SegmentsSafe (fun u => u i = 0) base ss := by
  induction ss generalizing base with
  | nil => trivial
  | cons s ss ih =>
    have hs := hd s (List.mem_cons_self)
    constructor
    · intro t _ _
      change base i + t * s.direction.vec i = 0
      simp [hb, hs]
    · apply ih
      · change base i + s.length * s.direction.vec i = 0
        simp [hb, hs]
      · intro a ha
        exact hd a (List.mem_cons_of_mem s ha)

private theorem prefix_coord_zero (i : Axis) (ss : List AxisSegment)
    (hd : ∀ s ∈ ss, s.direction.vec i = 0) : prefixEnd ss i = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    change s.length * s.direction.vec i + prefixEnd ss i = 0
    rw [hd s List.mem_cons_self, ih (fun a ha => hd a (List.mem_cons_of_mem s ha))]
    simp

private theorem path_coord_zero (i : Axis) (path : AxisPath)
    (hd : ∀ s ∈ path.segments, s.direction.vec i = 0)
    (ht : path.finalDirection.vec i = 0) :
    ∀ u ∈ path.trace, u i = 0 := by
  apply path_safe
  · rfl
  · exact segments_coord_zero i _ 0 rfl hd
  · intro t _
    change prefixEnd path.segments i + t * path.finalDirection.vec i = 0
    rw [prefix_coord_zero i _ hd, ht]
    simp

theorem panel_path_height_nonnegative (r : PanelRole) {h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) :
    ∀ u ∈ (panelPath r h Δ Θ hh hΔ hΘ).trace, 0 ≤ u .z := by
  apply path_coord_nonnegative .z
  · cases r <;> simp [panelPath, xPath, yPath, rootYPath, zPath, rootZPath,
      Dir.vec, Dir.axis, Dir.sign]
  · cases r <;> simp [panelPath, xPath, yPath, rootYPath, zPath, rootZPath,
      Dir.vec, Dir.axis, Dir.sign]

theorem horizontal_panel_path_height {r : PanelRole}
    (hr : r = .x ∨ r = .y ∨ r = .rootY) {h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) :
    ∀ u ∈ (panelPath r h Δ Θ hh hΔ hΘ).trace, u .z = 0 := by
  apply path_coord_zero .z
  · rcases hr with rfl | rfl | rfl <;>
      simp [panelPath, xPath, yPath, rootYPath, Dir.vec, Dir.axis, Dir.sign]
  · rcases hr with rfl | rfl | rfl <;>
      simp [panelPath, xPath, yPath, rootYPath, Dir.vec, Dir.axis, Dir.sign]

#print axioms panel_path_height_nonnegative
#print axioms horizontal_panel_path_height
end GlueMotion
end Conj1
