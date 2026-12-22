import Mathlib
import Conj1.GlueMotionRealizeLocal
import Conj1.GlueGeomCapsBridges
import Conj1.BlockMotionPorts
import Conj1.BlockMotionKey

/-! Literal X/Z releases, including the retained XZ bridge frame and the
selected-root receiver frame. All times below are real parameters. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom BlockGeom.Caps BlockMotion

set_option maxHeartbeats 2000000

theorem bridge_X_first (d : Data) (p : XPort d) (c t : ℝ)
    (ht : 0 ≤ t) (htop : t ≤ 12*d.h) {a b : Rect}
    (ha : a ∈ (CapHosts.bridgeX d c p).profile.rectangles)
    (hb : b ∈ (GlobalCaps.xzBridgeProfile d p).rectangles) :
    BoxSeparated (a.extrude .x p.a d.h d.hpos.le)
      (b.extrude .z c d.h d.hpos.le) (Dir.posY.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have hd := GlobalCaps.xzDepth_lt d p
  apply separated_of_six
  simp only [CapHosts.bridgeX, Gadgets.Full.bridgeXZXProfile_rectangles,
    Gadgets.Full.bridgeXZXRects, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [GlobalCaps.xzBridgeProfile_rectangles, Gadgets.Full.bridgeXZZRects,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Gadgets.rawRect, Gadgets.uv, Gadgets.xyz, Rect.extrude,
      Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    block_motion_linear_separation

theorem bridge_X_tail (d : Data) (p : XPort d) (c t : ℝ)
    (ht : 0 ≤ t) {a b : Rect}
    (ha : a ∈ (CapHosts.bridgeX d c p).profile.rectangles)
    (hb : b ∈ (GlobalCaps.xzBridgeProfile d p).rectangles) :
    BoxSeparated (a.extrude .x p.a d.h d.hpos.le)
      (b.extrude .z c d.h d.hpos.le)
      (Dir.posY.displacement (12*d.h) + Dir.posX.displacement t) := by
  have hh := d.hpos
  have hs := d.hsmall
  have hd := GlobalCaps.xzDepth_lt d p
  apply separated_of_six
  simp only [CapHosts.bridgeX, Gadgets.Full.bridgeXZXProfile_rectangles,
    Gadgets.Full.bridgeXZXRects, List.mem_cons, List.not_mem_nil, or_false] at ha
  simp only [GlobalCaps.xzBridgeProfile_rectangles, Gadgets.Full.bridgeXZZRects,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Gadgets.rawRect, Gadgets.uv, Gadgets.xyz, Rect.extrude,
      Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
    block_motion_linear_separation

theorem root_Z_X_lift (d : Data) (p : XPort d) (c t : ℝ)
    (ht : 0 ≤ t) (framed : Bool) {a b : Rect}
    (ha : a ∈ keyX d p)
    (hb : b ∈ (CapHosts.rootZ d c framed (.xHost p)).profile.rectangles) :
    BoxSeparated (a.extrude .z c d.h d.hpos.le)
      (b.extrude .x p.a d.h d.hpos.le) (Dir.posZ.displacement t) := by
  cases framed
  · change b ∈ (keyHostProfile p.eta c d.h d.hpos d.hsmall).rectangles at hb
    rw [keyHostProfile_rectangles] at hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    exact key_x_host_ray d p c t ht i ha
  · have hh := d.hpos
    have hs := d.hsmall
    have hd := p.arm_room
    apply separated_of_six
    simp only [keyX, List.mem_cons, List.not_mem_nil, or_false] at ha
    change b ∈ (Gadgets.Full.stdHostProfile (Gadgets.xyz p.a p.eta c)
      d.h d.hpos d.hsmall (-2) (by norm_num)).rectangles at hb
    simp only [Gadgets.Full.stdHostProfile_rectangles, Gadgets.Full.stdHostRects,
      List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [keyXArm, keyXBar, keyXLeft, keyXRight, rectangle,
        Gadgets.rawRect, Gadgets.uv, Gadgets.xyz, Rect.extrude,
        Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      block_motion_linear_separation

/-- After the exact 5h lift, every part of the own root receiver is below
the cap, including its permanent frame. The following x shift is arbitrary. -/
theorem root_Z_X_after_lift (d : Data) (p : XPort d) (c : ℝ)
    (framed : Bool) {a b : Rect}
    (hb : b ∈ (CapHosts.rootZ d c framed (.xHost p)).profile.rectangles)
    {u : Point} (hu : 5*d.h ≤ u .z) :
    BoxSeparated (a.extrude .z c d.h d.hpos.le)
      (b.extrude .x p.a d.h d.hpos.le) u := by
  refine ⟨.z, Or.inr ?_⟩
  have htop := (GlueMotion.actual_rootZ_X_host_window d c p framed hb).2
  change b.hi 1 ≤ c-d.h+u .z
  linarith

/-- A right-side moving X box sees the literal same displacement after the
partial left stretch. No rescaling of time is involved. -/
theorem X_clear_mapped_cap {L lam : ℝ} (hlam : 1 ≤ lam)
    (hlam0 : 0 < lam) {a b : Box} {u : Point}
    (ha : L ≤ a.lo .x) (hu : 0 ≤ u .x)
    (hc : BoxSeparated a b u) :
    BoxSeparated a (mapBox (xStretchAxes L lam hlam0) b) u := by
  obtain ⟨i, hi⟩ := hc
  refine ⟨i, ?_⟩
  cases i with
  | x =>
    change a.hi .x + u .x ≤ leftStretch L lam (b.lo .x) ∨
      leftStretch L lam (b.hi .x) ≤ a.lo .x + u .x
    rcases hi with hi | hi
    · have hL : L ≤ b.lo .x := by linarith [a.ordered .x]
      exact Or.inl (by simpa only [leftStretch_of_ge hL] using hi)
    · exact Or.inr ((leftStretch_le_self hlam).trans hi)
  | y => simpa only [mapBox, xStretchAxes] using hi
  | z => simpa only [mapBox, xStretchAxes] using hi

theorem clear_reverse {a b : Box} {u : Point} (h : BoxSeparated a b u) :
    BoxSeparated b a (-u) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  change b.hi i + -u i ≤ a.lo i ∨ a.hi i ≤ b.lo i + -u i
  rcases hi with hi | hi
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem mapped_cap_clear_X {L lam : ℝ} (hlam : 1 ≤ lam)
    (hlam0 : 0 < lam) {a b : Box} {u : Point}
    (hb : L ≤ b.lo .x) (hu : u .x ≤ 0)
    (hc : BoxSeparated a b u) :
    BoxSeparated (mapBox (xStretchAxes L lam hlam0) a) b u := by
  have h := X_clear_mapped_cap hlam hlam0 hb (by simpa using neg_nonneg.mpr hu)
    (clear_reverse hc)
  simpa only [neg_neg] using clear_reverse h

#print axioms bridge_X_first
#print axioms bridge_X_tail
#print axioms root_Z_X_lift
#print axioms root_Z_X_after_lift
#print axioms X_clear_mapped_cap
#print axioms mapped_cap_clear_X

end GlueMotionB3
end Conj1
