import Mathlib
import Conj1.GlueStaticNonedgesCapBounds
import Conj1.GlueStaticNonedgesSource
import Conj1.GlueMotionRealizeHostWindows
import Conj1.BlockMotionYCapPath

/-!
# Narrow actual Y-facing cap columns

All bounds concern the literal retained rectangles. The half-unit margin
is reserved for a whole reference displacement of 12h before applying Phi.
The ordinary YZ bridge is checked in final coordinates, exactly once.
-/

namespace Conj1
namespace GlueMotionB3

open BlockGeom BlockGeom.Caps GlueGeom

noncomputable section

theorem ordinary_y_column_inner (d : Data) (p : YPort d) {r : Rect}
    (hr : r ∈ yEarly d p ∨ r ∈ zEarlyY d p) :
    p.xi-1/2 ≤ r.lo 0 ∧ r.hi 0 ≤ p.xi+1/2 := by
  have hl := BlockMotion.y_cap_column_lower d p hr
  have hu := hr.elim (yEarly_column_bound d p) (zEarlyY_column_bound d p)
  constructor <;> linarith [d.hsmall]

theorem key_y_column_inner (d : Data) (p : YPort d) {r : Rect}
    (hr : r ∈ keyY d p) : p.xi-1/2 ≤ r.lo 0 ∧ r.hi 0 ≤ p.xi+1/2 := by
  simp only [keyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp [keyYArm, keyYBar, keyYLow, keyYHigh, rectangle] <;>
    linarith [d.hpos, d.hsmall]

theorem root_y_column_inner (d : Data) (p : YPort d) (framed : Bool) {r : Rect}
    (hr : r ∈ GlobalCaps.rootYArm d p :: GlobalCaps.hostRects d p framed) :
    p.xi-1/2 ≤ r.lo 0 ∧ r.hi 0 ≤ p.xi+1/2 := by
  rcases List.mem_cons.mp hr with rfl | hr
  · norm_num [GlobalCaps.rootYArm, rectangle] <;> linarith
  · cases framed
    · simp only [GlobalCaps.hostRects, Bool.false_eq_true, if_false,
        GlobalCaps.plainHostRects, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> constructor <;>
        norm_num [GlobalCaps.rootYBase, GlobalCaps.rootYLeft, GlobalCaps.rootYRight,
          GlobalCaps.rootYNeck, GlobalCaps.rootYPad, Gadgets.rawRect, Gadgets.uv] <;>
        linarith [d.hpos, d.hsmall]
    · simp only [GlobalCaps.hostRects, if_true, GlobalCaps.framedHostRects,
        Gadgets.Full.rootYZHostRects, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> norm_num [Gadgets.rawRect, Gadgets.uv, Gadgets.xyz] <;>
        linarith [d.hpos, d.hsmall]

theorem map_column_inner (L lam : ℝ) (hlam : 0 < lam) (xi : ℝ)
    (r : Rect) (hb : xi-1/2 ≤ r.lo 0 ∧ r.hi 0 ≤ xi+1/2) :
    leftStretch L lam (xi-1/2) ≤ (mapRect (xStretchPlaneAxes L lam hlam) r).lo 0 ∧
      (mapRect (xStretchPlaneAxes L lam hlam) r).hi 0 ≤ leftStretch L lam (xi+1/2) :=
  ⟨(leftStretch_strictMono hlam).monotone hb.1,
    (leftStretch_strictMono hlam).monotone hb.2⟩

/- -/
theorem bridge_y_column_inner (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (p : YPort d) (hcut : p.xi+1 ≤ L) {r : Rect}
    (hr : r ∈ (GlobalCaps.yzBridgeProfile L lam hlam d p).rectangles) :
    leftStretch L lam (p.xi-1/2) ≤ r.lo 0 ∧
      r.hi 0 ≤ leftStretch L lam (p.xi+1/2) := by
  have hl0 : 0 < lam := lt_trans zero_lt_one hlam
  have hhs : d.h ≤ lam*d.h := by nlinarith [d.hpos]
  have hsmall := mul_lt_mul_of_pos_left d.hsmall hl0
  have hs : 0 < lam*d.h := mul_pos hl0 d.hpos
  have hminus : leftStretch L lam (p.xi-1/2) = leftStretch L lam p.xi-lam/2 := by
    rw [leftStretch_of_le (show p.xi-1/2 ≤ L by linarith),
      leftStretch_of_le (show p.xi ≤ L by linarith)]
    ring
  have hplus : leftStretch L lam (p.xi+1/2) = leftStretch L lam p.xi+lam/2 := by
    rw [leftStretch_of_le (show p.xi+1/2 ≤ L by linarith),
      leftStretch_of_le (show p.xi ≤ L by linarith)]
    ring
  rw [hminus, hplus, GlobalCaps.yzBridgeProfile_rectangles] at *
  simp only [Gadgets.Full.bridgeYZZRects, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;>
    norm_num [GlobalCaps.yzOriginX, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz] <;>
    nlinarith [d.hpos, d.hsmall]

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

/-- All four Y-facing menu types, on the SAME final actual cap source. -/
theorem cap_y_column_inner (s : GlobalLayout frame) (z : V)
    (p : GlobalLayout.CapPort (s.capData z)) (hn : p.hostNormal = .y) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) :
    leftStretch (globalCut frame) (globalScale frame s.h) (p.hostSlot-1/2) ≤ r.lo 0 ∧
      r.hi 0 ≤ leftStretch (globalCut frame) (globalScale frame s.h) (p.hostSlot+1/2) := by
  cases p with
  | ordinary p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    cases p with
    | xEarlier p => cases hn
    | zEarlierX p => cases hn
    | yEarlier p =>
      exact map_column_inner _ _ _ _ a (ordinary_y_column_inner _ p (Or.inl ha))
    | zEarlierY p =>
      exact map_column_inner _ _ _ _ a (ordinary_y_column_inner _ p (Or.inr ha))
  | rootZ p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    cases p with
    | xHost p => cases hn
    | yHost p => exact map_column_inner _ _ _ _ a (key_y_column_inner _ p ha)
  | rootY p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact map_column_inner _ _ _ _ a (root_y_column_inner _ p.port p.framed ha)
  | bridgeX p => cases hn
  | bridgeY p =>
    exact bridge_y_column_inner _ _ _ _ p (s.every_yPort_left_of_cut z p) hr

/-- The complete final -Delta shift fits inside the spare half-unit on
both sides of the protected reference column. -/
theorem cap_y_column_sweep_bounds (s : GlobalLayout frame) (z : V)
    (p : GlobalLayout.CapPort (s.capData z)) (hn : p.hostNormal = .y) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) :
    leftStretch (globalCut frame) (globalScale frame s.h) (p.hostSlot-1) +
        globalDelta frame ≤ r.lo 0 ∧
      r.hi 0 + globalDelta frame ≤
        leftStretch (globalCut frame) (globalScale frame s.h) (p.hostSlot+1) := by
  have hb := cap_y_column_inner s z p hn hr
  have hcut : p.hostSlot+1 ≤ globalCut frame := by
    have hfar := s.capPort_hostSlot_before_min z p
    dsimp [globalCut]
    linarith
  have he := globalScale_times_delta frame s.hpos
  have hl : 0 < globalScale frame s.h :=
    lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)
  have hmargin := mul_pos hl (show 0 < (1/2:ℝ)-12*s.h by linarith [s.hsmall])
  rw [leftStretch_of_le (show p.hostSlot-1 ≤ globalCut frame by linarith),
    leftStretch_of_le (show p.hostSlot-1/2 ≤ globalCut frame by linarith),
    leftStretch_of_le (show p.hostSlot+1/2 ≤ globalCut frame by linarith),
    leftStretch_of_le hcut] at *
  constructor <;> nlinarith [hb.1, hb.2]

#print axioms cap_y_column_inner
#print axioms cap_y_column_sweep_bounds

end
end GlueMotionB3
end Conj1
