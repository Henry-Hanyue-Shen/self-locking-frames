import Mathlib
import Conj1.BlockGeomHosts
import Conj1.BlockGeomWindows

/- -/

namespace Conj1
namespace BlockMotion

open BlockGeom

noncomputable section

theorem ordinary_patch_rect_bounds {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (k : OrdinaryHostKind) (row c : ℝ) {r : Rect}
    (hr : r ∈ (ordinaryHostProfile k row c h hh hs).rectangles) :
    row-1 ≤ r.lo 0 ∧ r.hi 0 ≤ row+1 ∧ c-1 ≤ r.lo 1 ∧ r.hi 1 ≤ c+1 := by
  rw [ordinaryHostProfile_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨h0, h1, h2, h3⟩ := ordinaryHostRect_bounds k row c h hh hs i
  exact ⟨h0, h1, h2.le, h3.le⟩

theorem root_patch_rect_bounds {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (present : Bool) (row c : ℝ) {r : Rect}
    (hr : r ∈ ((HostPatch.root present row c).profile hh hs).rectangles) :
    row-1 ≤ r.lo 0 ∧ r.hi 0 ≤ row+1 ∧ c-1 ≤ r.lo 1 ∧ r.hi 1 ≤ c := by
  cases present
  · have he : r = missingKeyPad row c := by
      simpa [HostPatch.profile, missingKeyProfile, GlueGeom.rectangleProfile] using hr
    subst r
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [missingKeyPad, rectangle] <;> linarith
  · change r ∈ (keyHostProfile row c h hh hs).rectangles at hr
    rw [keyHostProfile_rectangles] at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨h0, h1, h2, h3⟩ := keyHostRect_bounds row c h hh hs i
    exact ⟨h0.le, h1.le, h2, h3⟩

theorem xy_x_patch_height {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (first : Bool) (b z : ℝ) {r : Rect}
    (hr : r ∈ ((HostPatch.xyX first b z).profile hh hs).rectangles) :
    z-1 ≤ r.lo 1 ∧ r.hi 1 ≤ z+1 := by
  cases first
  · have hb := ordinary_patch_rect_bounds hh hs .zBeforeX b z hr
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  · change r ∈ (xyXSenderProfile b z h hh hs).rectangles at hr
    rw [xyXSenderProfile_rectangles] at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨_, _, hl, hu⟩ := xyXSenderRect_bounds b z h hh hs i
    constructor <;> linarith

theorem xy_y_port_height {d : XYBandData} (e : XYBandPort d) {r : Rect}
    (hr : r ∈ e.profile.rectangles) :
    e.height-1/10 ≤ r.lo 1 ∧ r.hi 1 ≤ e.height+1/10 := by
  unfold XYBandPort.profile at hr
  split at hr
  · rw [xyYReceiverProfile_rectangles] at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (xyYReceiverRect_bounds _ _ _ _ _ _ _ i).2.2
  · rw [xyYSenderProfile_rectangles] at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (xyYSenderRect_bounds _ _ _ _ _ _ _ i).2.2

section ActualMaterial

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem actual_xy_height (s : CapAssembly.Setup frame) (x y : V) :
    s.xyHeight x y = xyPairHeight (s.axisMin .z) (s.index x) (s.index y) := by
  simp [CapAssembly.Setup.xyHeight, xyPairHeight]

theorem actual_xy_heights_separated (s : CapAssembly.Setup frame) (x y w v : V)
    (hne : x ≠ w ∨ y ≠ v) :
    s.xyHeight x y+4 < s.xyHeight w v ∨ s.xyHeight w v+4 < s.xyHeight x y := by
  simp only [actual_xy_height]
  apply xyPairHeight_separated
  rcases hne with h | h
  · exact Or.inl (fun he => h (s.index.injective he))
  · exact Or.inr (fun he => h (s.index.injective he))

/-- Every permanent X patch is either safely below every Y support, or a
literal XY patch carrying its real neighbouring label.  Earlier-neighbour
receiver frames are deliberately included in the second branch. -/
theorem actual_x_patch_cases (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) {p : HostPatch s.h}
    (hp : p ∈ s.xPatches x hx) {r : Rect}
    (hr : r ∈ (p.profile s.hpos s.hsmall).rectangles) :
    r.hi 0 + 12*s.h ≤ s.axisMin .y-s.h ∨
      ∃ y : V, frame.graph.Adj x y ∧ (frame.rectangle y).normal = .y ∧
        r ∈ ((HostPatch.xyX (decide (s.rank x < s.rank y))
          (frame.rectangle y).support (s.xyHeight x y)).profile s.hpos s.hsmall).rectangles := by
  classical
  have hs := s.hsmall
  rcases List.mem_cons.mp hp with hp | hp
  · subst p
    left
    have hb := root_patch_rect_bounds s.hpos s.hsmall
      (decide (frame.graph.Adj s.key x)) (s.xPort s.key x hx).eta
      (frame.rectangle s.key).support hr
    linarith [hb.2.1, s.xRow_far_left s.key x hx]
  · rcases List.mem_append.mp hp with hp | hp
    · left
      obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hp
      unfold CapAssembly.Setup.xCapChoice at hz
      split at hz
      · rename_i hed
        have he := Option.some.inj hz
        subst p
        have hb := ordinary_patch_rect_bounds s.hpos s.hsmall
          (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX)
          (s.xPort z x hx).eta (frame.rectangle z).support hr
        linarith [hb.2.1, s.xRow_far_left z x hx]
      · contradiction
    · right
      obtain ⟨y, _, hy⟩ := List.mem_filterMap.mp hp
      unfold CapAssembly.Setup.xXYChoice at hy
      split at hy
      · rename_i hed
        have he := Option.some.inj hy
        subst p
        exact ⟨y, hed.1, hed.2, hr⟩
      · contradiction

theorem actual_y_port_cases (s : CapAssembly.Setup frame) (y : V)
    {e : XYBandPort (s.yBandData y)} (he : e ∈ s.yXYPorts y) :
    ∃ x : V, ∃ hx : (frame.rectangle x).normal = .x,
      frame.graph.Adj y x ∧ e = s.yXYPort y x hx := by
  classical
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp he
  unfold CapAssembly.Setup.yXYChoice at hx
  split at hx
  · rename_i hed
    have heq := Option.some.inj hx
    subst e
    exact ⟨x, hed.2, hed.1, rfl⟩
  · contradiction

/-- Full Y patch classification: root pads, ordinary ports, macro spine and
collar are behind every X support; the remaining material is one complete
XY port, including its long connector and old receiver frames. -/
theorem actual_y_patch_cases (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) {p : HostPatch s.h}
    (hp : p ∈ s.yPatches y hy) {r : Rect}
    (hr : r ∈ (p.profile s.hpos s.hsmall).rectangles) :
    r.hi 0 ≤ s.axisMin .x-s.h ∨
      ∃ x : V, ∃ hx : (frame.rectangle x).normal = .x,
        frame.graph.Adj y x ∧ r ∈ (s.yXYPort y x hx).profile.rectangles := by
  classical
  have hs := s.hsmall
  rcases List.mem_cons.mp hp with hp | hp
  · subst p
    left
    have hb := root_patch_rect_bounds s.hpos s.hsmall
      (decide (frame.graph.Adj s.key y)) (s.yPort s.key y hy).xi
      (frame.rectangle s.key).support hr
    linarith [hb.2.1, s.yColumn_far_left s.key y hy]
  · rcases List.mem_append.mp hp with hp | hp
    · left
      obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hp
      unfold CapAssembly.Setup.yCapChoice at hz
      split at hz
      · rename_i hed
        have he := Option.some.inj hz
        subst p
        have hb := ordinary_patch_rect_bounds s.hpos s.hsmall
          (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
          (s.yPort z y hy).xi (frame.rectangle z).support hr
        linarith [hb.2.1, s.yColumn_far_left z y hy]
      · contradiction
    · unfold CapAssembly.Setup.yMacroPatches at hp
      split_ifs at hp with hempty
      · simp at hp
      · have heq : p = HostPatch.xyMacro (s.yBandData y) rfl (s.yXYPorts y) := by
          simpa using hp
        subst p
        change r ∈ (xyYMacroProfile (s.yBandData y) (s.yXYPorts y)).rectangles at hr
        rw [xyYMacroProfile_rectangles] at hr
        rcases List.mem_append.mp hr with hr | hr
        · left
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;>
            dsimp [XYBandData.spine, XYBandData.collar, CapAssembly.Setup.yBandData, rectangle] <;>
            linarith
        · right
          obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
          obtain ⟨x, hx, hed, rfl⟩ := actual_y_port_cases s y he
          exact ⟨x, hx, hed, hr⟩

/-- Fixed X and Y ports of different endpoint pairs have disjoint z
projections.  This also covers a connector crossing many other X supports. -/
theorem actual_foreign_xy_heights (s : CapAssembly.Setup frame) (x v y w : V)
    (hw : (frame.rectangle w).normal = .x)
    {r q : Rect}
    (hr : r ∈ ((HostPatch.xyX (decide (s.rank x < s.rank v))
      (frame.rectangle v).support (s.xyHeight x v)).profile s.hpos s.hsmall).rectangles)
    (hq : q ∈ (s.yXYPort y w hw).profile.rectangles)
    (hne : x ≠ w ∨ v ≠ y) :
    r.hi 1 ≤ q.lo 1 ∨ q.hi 1 ≤ r.lo 1 := by
  have hrb := xy_x_patch_height s.hpos s.hsmall _ _ _ hr
  have hqb := xy_y_port_height (s.yXYPort y w hw) hq
  simp only [CapAssembly.Setup.yXYPort_height] at hqb
  rcases actual_xy_heights_separated s x v w y hne with hgap | hgap
  · left; linarith [hrb.2, hqb.1]
  · right; linarith [hqb.2, hrb.1]

end ActualMaterial

#print axioms actual_x_patch_cases
#print axioms actual_y_patch_cases
#print axioms actual_foreign_xy_heights

end
end BlockMotion
end Conj1
