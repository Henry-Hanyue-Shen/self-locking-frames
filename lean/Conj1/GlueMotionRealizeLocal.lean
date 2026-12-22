import Mathlib
import Conj1.GlueGeomCapHosts

/-! Bounds of the actual permanent host rectangles, including old frames.
The selected-root frame has top c+4h, so the finite +5h cap lift reaches
the exact weak boundary clearance used by GlueMotionWindows. -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom BlockGeom.Caps

def HostRectWindow (r : Rect) (slot c : ℝ) : Prop :=
  slot-1 ≤ r.lo 0 ∧ r.hi 0 ≤ slot+1 ∧ c-1 ≤ r.lo 1 ∧ r.hi 1 ≤ c+1

def MappedHostRectWindow (L lam : ℝ) (r : Rect) (slot c : ℝ) : Prop :=
  leftStretch L lam (slot-1) ≤ r.lo 0 ∧
    r.hi 0 ≤ leftStretch L lam (slot+1) ∧ c-1 ≤ r.lo 1 ∧ r.hi 1 ≤ c+1

theorem map_host_window {r : Rect} {slot c L lam : ℝ} (hlam : 0 < lam)
    (hr : HostRectWindow r slot c) :
    MappedHostRectWindow L lam (mapRect (xStretchPlaneAxes L lam hlam) r) slot c := by
  refine ⟨?_, ?_, hr.2.2.1, hr.2.2.2⟩
  · exact (leftStretch_strictMono hlam).monotone hr.1
  · exact (leftStretch_strictMono hlam).monotone hr.2.1

theorem actual_ordinary_host_window (d : Data) (kind : OrdinaryHostKind)
    (slot c : ℝ) {r : Rect}
    (hr : r ∈ (ordinaryHostProfile kind slot c d.h d.hpos d.hsmall).rectangles) :
    HostRectWindow r slot c := by
  rw [ordinaryHostProfile_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨hl, hu, zl, zu⟩ := ordinaryHostRect_bounds kind slot c d.h d.hpos d.hsmall i
  exact ⟨hl, hu, zl.le, zu.le⟩

theorem actual_unframed_host_window (d : Data) (slot c : ℝ) {r : Rect}
    (hr : r ∈ (keyHostProfile slot c d.h d.hpos d.hsmall).rectangles) :
    HostRectWindow r slot c ∧ r.hi 1 ≤ c+4*d.h := by
  rw [keyHostProfile_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨hl, hu, zl, zu⟩ := keyHostRect_bounds slot c d.h d.hpos d.hsmall i
  exact ⟨⟨hl.le, hu.le, zl, by linarith⟩, by linarith [d.hpos]⟩

theorem actual_framed_X_host_window (d : Data) (o : Point) {r : Rect}
    (hr : r ∈ (Gadgets.Full.stdHostProfile o d.h d.hpos d.hsmall
      (-2) (by norm_num)).rectangles) :
    HostRectWindow r (o .y) (o .z) ∧ r.hi 1 ≤ o .z+4*d.h := by
  simp only [Gadgets.Full.stdHostProfile_rectangles, Gadgets.Full.stdHostRects,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [HostRectWindow, Gadgets.rawRect, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith [d.hpos, d.hsmall]

theorem actual_framed_Y_host_window (d : Data) (o : Point) {r : Rect}
    (hr : r ∈ (Gadgets.Full.rootZYHostProfile o d.h d.hpos d.hsmall
      (-2) (by norm_num)).rectangles) :
    HostRectWindow r (o .x) (o .z) ∧ r.hi 1 ≤ o .z+4*d.h := by
  simp only [Gadgets.Full.rootZYHostProfile_rectangles, Gadgets.Full.rootZYHostRects,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [HostRectWindow, Gadgets.rawRect, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith [d.hpos, d.hsmall]

theorem actual_rootZ_X_host_window (d : Data) (c : ℝ) (p : XPort d)
    (framed : Bool) {r : Rect}
    (hr : r ∈ (CapHosts.rootZ d c framed (.xHost p)).profile.rectangles) :
    HostRectWindow r p.eta c ∧ r.hi 1 ≤ c+4*d.h := by
  cases framed
  · exact actual_unframed_host_window d p.eta c hr
  · exact actual_framed_X_host_window d (Gadgets.xyz p.a p.eta c) hr

theorem actual_rootZ_Y_host_window (d : Data) (c : ℝ) (p : YPort d)
    (framed : Bool) {r : Rect}
    (hr : r ∈ (CapHosts.rootZ d c framed (.yHost p)).profile.rectangles) :
    HostRectWindow r p.xi c ∧ r.hi 1 ≤ c+4*d.h := by
  cases framed
  · exact actual_unframed_host_window d p.xi c hr
  · exact actual_framed_Y_host_window d (Gadgets.xyz p.xi p.b c) hr

theorem stretched_profile_window (L lam : ℝ) (hlam : 0 < lam)
    (P : Profile) (slot c : ℝ)
    (hP : ∀ r ∈ P.rectangles, HostRectWindow r slot c) {r : Rect}
    (hr : r ∈ (stretchProfile L lam hlam P).rectangles) :
    MappedHostRectWindow L lam r slot c := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  exact map_host_window hlam (hP q hq)

/-- The root-Y source contains both its finite slot and its entire old
bottom connection, with no assumption that the receiving Z has left. -/
theorem actual_rootY_source_window (d : Data) (c : ℝ) (p : YPort d) {r : Rect}
    (hr : r ∈ (CapHosts.rootY d c p).profile.rectangles) :
    HostRectWindow r p.xi c := by
  simp only [CapHosts.rootY, Gadgets.Full.rootYZRootProfile_rectangles,
    Gadgets.Full.rootYZRootRects, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [HostRectWindow, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz] <;>
    (repeat' constructor) <;> linarith [d.hpos, d.hsmall]

/-- All eight XZ bridge X pieces, including the low gate connection and
the permanent wedge arm, stay in the same actual private window. -/
theorem actual_bridgeX_host_window (d : Data) (c : ℝ) (p : XPort d) {r : Rect}
    (hr : r ∈ (CapHosts.bridgeX d c p).profile.rectangles) :
    HostRectWindow r p.eta c := by
  simp only [CapHosts.bridgeX, Gadgets.Full.bridgeXZXProfile_rectangles,
    Gadgets.Full.bridgeXZXRects, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [HostRectWindow, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz] <;>
    (repeat' constructor) <;> linarith [d.hpos, d.hsmall]

/-- The thirteen-piece ordinary YZ host is already in FINAL coordinates.
Its actual frame width stays 2h; only its old widths use lam*h. -/
theorem actual_bridgeY_host_window (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (c : ℝ) (p : YPort d) (hcut : p.xi+1 ≤ L) {r : Rect}
    (hr : r ∈ (CapHosts.bridgeY L lam hlam d c p).profile.rectangles) :
    MappedHostRectWindow L lam r p.xi c := by
  have hp0 : p.xi ≤ L := by linarith
  have hpm : p.xi-1 ≤ L := by linarith
  have hprod : 0 < lam*(1-18*d.h) :=
    mul_pos (by linarith) (by linarith [d.hsmall])
  have hwide : 0 < (lam-1)*d.h := mul_pos (by linarith) d.hpos
  simp only [CapHosts.bridgeY, Gadgets.Full.bridgeYZYProfile_rectangles,
    Gadgets.Full.bridgeYZYRects, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [MappedHostRectWindow, Gadgets.rawRect, Gadgets.uv, CapHosts.yzOrigin,
      Gadgets.xyz, leftStretch_of_le hp0, leftStretch_of_le hpm, leftStretch_of_le hcut] <;>
    (repeat' constructor) <;> nlinarith [d.hpos, d.hsmall]

#print axioms actual_ordinary_host_window
#print axioms actual_framed_X_host_window
#print axioms actual_framed_Y_host_window
#print axioms actual_rootY_source_window
#print axioms actual_bridgeX_host_window
#print axioms actual_bridgeY_host_window
end GlueMotion
end Conj1
