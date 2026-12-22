import Mathlib
import Conj1.GlueMotionB3YLocal
import Conj1.BlockMotionPorts

/-! Literal ordinary YZ ports, transported to final coordinates only on
their proven left affine region. The fixed host keeps all six rectangles. -/

namespace Conj1
namespace GlueMotionB3
open GlueGeom BlockGeom BlockGeom.Caps

theorem map_negative_clear (L lam : ℝ) (hlam : 0 < lam)
    (a b : Box) (ha : a.hi .x ≤ L) (t : ℝ) (ht : 0 ≤ t)
    (v : Point) (hv : v .x = 0)
    (hclear : BoxClear a b (Dir.negX.displacement (t/lam)+v)) :
    BoxClear (mapBox (xStretchAxes L lam hlam) a)
      (mapBox (xStretchAxes L lam hlam) b) (Dir.negX.displacement t+v) := by
  have hmap : BoxClear
      (mapBox (xStretchAxes L lam hlam)
        (a.translate (Dir.negX.displacement (t/lam)+v)))
      (mapBox (xStretchAxes L lam hlam) b) 0 := by
    obtain ⟨i, hi | hi⟩ := hclear
    · refine ⟨i, Or.inl ?_⟩
      simpa [mapBox, Box.translate] using (xStretchAxes L lam hlam i).monotone hi
    · refine ⟨i, Or.inr ?_⟩
      simpa [mapBox, Box.translate] using (xStretchAxes L lam hlam i).monotone hi
  rw [BlockMotion.affine_box_transport L lam hlam a ha t ht v hv] at hmap
  simpa [BoxClear, Box.translate] using hmap

theorem ordinary_Y_cap_first (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (p : YPort d) (c : ℝ) (hcut : p.xi+1 ≤ L)
    {a b : Rect}
    (ha : a ∈ (CapHosts.ordinary d c (.yEarlier p)).profile.rectangles)
    (hb : b ∈ yEarly d p) (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear
      ((mapRect (xStretchPlaneAxes L lam hlam) a).extrude .y p.b d.h d.hpos.le)
      ((mapRect (xStretchPlaneAxes L lam hlam) b).extrude .z c d.h d.hpos.le)
      (Dir.negX.displacement tau) := by
  have haw := GlueMotion.actual_ordinary_host_window d .yBeforeZ p.xi c ha
  have haleft : (a.extrude .y p.b d.h d.hpos.le).hi .x ≤ L :=
    haw.2.1.trans hcut
  change a ∈ (ordinaryHostProfile .yBeforeZ p.xi c d.h d.hpos d.hsmall).rectangles at ha
  rw [ordinaryHostProfile_rectangles] at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have hc := BlockMotion.y_before_z_first d p c (tau/lam)
    (div_nonneg ht hlam.le) i hb
  have hm := map_negative_clear L lam hlam _ _ haleft tau ht 0 (by rfl)
    (by simpa using hc)
  simpa only [mapBox_extrude_yz L lam hlam _ .y (by decide),
    mapBox_extrude_yz L lam hlam _ .z (by decide), add_zero] using hm

theorem ordinary_Y_cap_tail (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (p : YPort d) (c : ℝ) (hcut : p.xi+1 ≤ L)
    {a b : Rect}
    (ha : a ∈ (CapHosts.ordinary d c (.yEarlier p)).profile.rectangles)
    (hb : b ∈ yEarly d p) (tau : ℝ) :
    BoxClear
      ((mapRect (xStretchPlaneAxes L lam hlam) a).extrude .y p.b d.h d.hpos.le)
      ((mapRect (xStretchPlaneAxes L lam hlam) b).extrude .z c d.h d.hpos.le)
      (Dir.negX.displacement (lam*(12*d.h))+Dir.posY.displacement tau) := by
  have haw := GlueMotion.actual_ordinary_host_window d .yBeforeZ p.xi c ha
  have haleft : (a.extrude .y p.b d.h d.hpos.le).hi .x ≤ L :=
    haw.2.1.trans hcut
  change a ∈ (ordinaryHostProfile .yBeforeZ p.xi c d.h d.hpos d.hsmall).rectangles at ha
  rw [ordinaryHostProfile_rectangles] at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have hc := BlockMotion.y_before_z_second d p c tau i hb
  have hm := map_negative_clear L lam hlam _ _ haleft (lam*(12*d.h))
    (by have := d.hpos; positivity) (Dir.posY.displacement tau)
    (by simp [Dir.displacement, Dir.vec, Dir.axis])
    (by simpa [ne_of_gt hlam] using hc)
  simpa only [mapBox_extrude_yz L lam hlam _ .y (by decide),
    mapBox_extrude_yz L lam hlam _ .z (by decide)] using hm

theorem ordinary_cap_Y_first (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (p : YPort d) (c : ℝ) (hcut : p.xi+1 ≤ L)
    {a b : Rect} (ha : a ∈ zEarlyY d p)
    (hb : b ∈ (CapHosts.ordinary d c (.zEarlierY p)).profile.rectangles)
    (tau : ℝ) (ht : 0 ≤ tau) :
    BoxClear
      ((mapRect (xStretchPlaneAxes L lam hlam) a).extrude .z c d.h d.hpos.le)
      ((mapRect (xStretchPlaneAxes L lam hlam) b).extrude .y p.b d.h d.hpos.le)
      (Dir.negX.displacement tau) := by
  have haleft : (a.extrude .z c d.h d.hpos.le).hi .x ≤ L := by
    have hbnd := zEarlyY_column_bound d p ha
    change a.hi 0 ≤ L
    linarith [d.hpos, d.hsmall]
  change b ∈ (ordinaryHostProfile .zBeforeY p.xi c d.h d.hpos d.hsmall).rectangles at hb
  rw [ordinaryHostProfile_rectangles] at hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  have hc := BlockMotion.z_before_y_first d p c (tau/lam)
    (div_nonneg ht hlam.le) i ha
  have hm := map_negative_clear L lam hlam _ _ haleft tau ht 0 (by rfl)
    (by simpa using hc)
  simpa only [mapBox_extrude_yz L lam hlam _ .z (by decide),
    mapBox_extrude_yz L lam hlam _ .y (by decide), add_zero] using hm

theorem ordinary_cap_Y_after_x (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (p : YPort d) (c : ℝ) (hcut : p.xi+1 ≤ L)
    {a b : Rect} (ha : a ∈ zEarlyY d p)
    (hb : b ∈ (CapHosts.ordinary d c (.zEarlierY p)).profile.rectangles)
    (v : Point) (hv : v .x = 0) (hvz : 0 ≤ v .z) :
    BoxClear
      ((mapRect (xStretchPlaneAxes L lam hlam) a).extrude .z c d.h d.hpos.le)
      ((mapRect (xStretchPlaneAxes L lam hlam) b).extrude .y p.b d.h d.hpos.le)
      (Dir.negX.displacement (lam*(12*d.h))+v) := by
  have haleft : (a.extrude .z c d.h d.hpos.le).hi .x ≤ L := by
    have hbnd := zEarlyY_column_bound d p ha
    change a.hi 0 ≤ L
    linarith [d.hpos, d.hsmall]
  change b ∈ (ordinaryHostProfile .zBeforeY p.xi c d.h d.hpos d.hsmall).rectangles at hb
  rw [ordinaryHostProfile_rectangles] at hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  have hc := BlockMotion.z_before_y_lift_tail d p c
    (Dir.negX.displacement (12*d.h)+v)
    (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, hv])
    (by simpa [Dir.displacement, Dir.vec, Dir.axis] using hvz) i ha
  have hm := map_negative_clear L lam hlam _ _ haleft (lam*(12*d.h))
    (by have := d.hpos; positivity) v hv (by simpa [ne_of_gt hlam] using hc)
  simpa only [mapBox_extrude_yz L lam hlam _ .z (by decide),
    mapBox_extrude_yz L lam hlam _ .y (by decide)] using hm

#print axioms ordinary_Y_cap_first
#print axioms ordinary_Y_cap_tail
#print axioms ordinary_cap_Y_first
#print axioms ordinary_cap_Y_after_x

end GlueMotionB3
end Conj1
