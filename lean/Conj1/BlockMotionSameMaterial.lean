import Mathlib
import Conj1.BlockMotionXYMaterial
import Conj1.BlockMotionWindows
import Conj1.BlockGeomHostDisjoint

/-! Quantitative same-class separation of actual permanent material, and
the genuine Y macro's boundary fill. Only route properties remain external. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

noncomputable section

theorem root_patch_in_unit {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (present : Bool) (row c : ℝ) :
    ((HostPatch.root present row c).profile hh hs).carrier ⊆ (motionWindow row c).closed := by
  rintro u ⟨r, hr, hu⟩
  obtain ⟨h0, h1, h2, h3⟩ := root_patch_rect_bounds hh hs present row c hr
  intro i
  fin_cases i
  · change row-1 ≤ u 0 ∧ u 0 ≤ row+1
    exact ⟨h0.trans (hu 0).1, (hu 0).2.trans h1⟩
  · change c-1 ≤ u 1 ∧ u 1 ≤ c+1
    exact ⟨h2.trans (hu 1).1, by linarith [(hu 1).2]⟩

theorem cap_patch_in_unit {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (k : OrdinaryHostKind) (row c : ℝ) :
    ((HostPatch.cap k row c).profile hh hs).carrier ⊆ (motionWindow row c).closed := by
  rintro u ⟨r, hr, hu⟩
  obtain ⟨h0, h1, h2, h3⟩ := ordinary_patch_rect_bounds hh hs k row c hr
  intro i
  fin_cases i
  · change row-1 ≤ u 0 ∧ u 0 ≤ row+1
    exact ⟨h0.trans (hu 0).1, (hu 0).2.trans h1⟩
  · change c-1 ≤ u 1 ∧ u 1 ≤ c+1
    exact ⟨h2.trans (hu 1).1, (hu 1).2.trans h3⟩

theorem xy_x_patch_in_unit {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (first : Bool) (b z : ℝ) :
    ((HostPatch.xyX first b z).profile hh hs).carrier ⊆ (motionWindow b z).closed := by
  cases first
  · exact cap_patch_in_unit hh hs .zBeforeX b z
  · rintro u ⟨r, hr, hu⟩
    change r ∈ (xyXSenderProfile b z h hh hs).rectangles at hr
    rw [xyXSenderProfile_rectangles] at hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨h0, h1, h2, h3⟩ := xyXSenderRect_bounds b z h hh hs i
    intro j
    fin_cases j
    · change b-1 ≤ u 0 ∧ u 0 ≤ b+1
      exact ⟨h0.trans (hu 0).1, (hu 0).2.trans h1⟩
    · change z-1 ≤ u 1 ∧ u 1 ≤ z+1
      constructor <;> linarith [(hu 1).1, (hu 1).2]

theorem unit_window_horizontal_gap {a b c d : ℝ} {u v : PlanePoint}
    (hu : u ∈ (motionWindow a c).closed) (hv : v ∈ (motionWindow b d).closed)
    (hgap : a+4 < b ∨ b+4 < a) : u 0+1 ≤ v 0 ∨ v 0+1 ≤ u 0 := by
  have hu0 := hu 0
  have hv0 := hv 0
  change a-1 ≤ u 0 ∧ u 0 ≤ a+1 at hu0
  change b-1 ≤ v 0 ∧ v 0 ≤ b+1 at hv0
  rcases hgap with hgap | hgap
  · left; linarith [hu0.2, hv0.1]
  · right; linarith [hv0.2, hu0.1]

theorem unit_window_height_ne {a b c d : ℝ} {u v : PlanePoint}
    (hu : u ∈ (motionWindow a c).closed) (hv : v ∈ (motionWindow b d).closed)
    (hgap : c+4 < d ∨ d+4 < c) : u 1 ≠ v 1 := by
  have hu1 := hu 1
  have hv1 := hv 1
  change c-1 ≤ u 1 ∧ u 1 ≤ c+1 at hu1
  change d-1 ≤ v 1 ∧ v 1 ≤ d+1 at hv1
  intro he
  rcases hgap with hgap | hgap <;> linarith [hu1.1, hu1.2, hv1.1, hv1.2]

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def xUnitRegion (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) : Set PlanePoint :=
  {u | (∃ z, (frame.rectangle z).normal = .z ∧
    u ∈ (motionWindow (s.xPort z x hx).eta (frame.rectangle z).support).closed) ∨
    ∃ y, u ∈ (motionWindow (frame.rectangle y).support (s.xyHeight x y)).closed}

/-- The route exclusion region uses only genuine Y-normal XY labels.  The
older, larger region remains useful for the fixed/fixed gap theorem. -/
def xActualUnitRegion (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) : Set PlanePoint :=
  {u | (∃ z, (frame.rectangle z).normal = .z ∧
    u ∈ (motionWindow (s.xPort z x hx).eta (frame.rectangle z).support).closed) ∨
    ∃ y, (frame.rectangle y).normal = .y ∧
      u ∈ (motionWindow (frame.rectangle y).support (s.xyHeight x y)).closed}

theorem xActualUnitRegion_subset_unitRegion (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) :
    xActualUnitRegion s x hx ⊆ xUnitRegion s x hx := by
  intro u hu
  rcases hu with hu | ⟨y, _, hu⟩
  · exact Or.inl hu
  · exact Or.inr ⟨y, hu⟩

def yUnitRegion (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) : Set PlanePoint :=
  {u | (∃ z, (frame.rectangle z).normal = .z ∧
    u ∈ (motionWindow (s.yPort z y hy).xi (frame.rectangle z).support).closed) ∨
    u ∈ s.yMacroRegion y}

theorem actual_xPatch_in_unitRegion (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (p : HostPatch s.h)
    (hp : p ∈ s.xPatches x hx) :
    (p.profile s.hpos s.hsmall).carrier ⊆ xUnitRegion s x hx := by
  classical
  simp only [CapAssembly.Setup.xPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · intro u hu
    exact Or.inl ⟨s.key, s.key_normal, root_patch_in_unit s.hpos s.hsmall _ _ _ hu⟩
  · obtain ⟨z, _, hc⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xCapChoice at hc
    split at hc
    · rename_i hz
      have he := Option.some.inj hc
      subst p
      intro u hu
      exact Or.inl ⟨z, hz.2.1, cap_patch_in_unit s.hpos s.hsmall _ _ _ hu⟩
    · simp at hc
  · obtain ⟨y, _, hc⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xXYChoice at hc
    split at hc
    · have he := Option.some.inj hc
      subst p
      intro u hu
      exact Or.inr ⟨y, xy_x_patch_in_unit s.hpos s.hsmall _ _ _ hu⟩
    · simp at hc

theorem actual_xPatch_in_actualUnitRegion (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) (p : HostPatch s.h)
    (hp : p ∈ s.xPatches x hx) :
    (p.profile s.hpos s.hsmall).carrier ⊆ xActualUnitRegion s x hx := by
  classical
  simp only [CapAssembly.Setup.xPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · intro u hu
    exact Or.inl ⟨s.key, s.key_normal, root_patch_in_unit s.hpos s.hsmall _ _ _ hu⟩
  · obtain ⟨z, _, hc⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xCapChoice at hc
    split at hc
    · rename_i hz
      have he := Option.some.inj hc
      subst p
      intro u hu
      exact Or.inl ⟨z, hz.2.1, cap_patch_in_unit s.hpos s.hsmall _ _ _ hu⟩
    · simp at hc
  · obtain ⟨y, _, hc⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xXYChoice at hc
    split at hc
    · rename_i hy
      have he := Option.some.inj hc
      subst p
      intro u hu
      exact Or.inr ⟨y, hy.2, xy_x_patch_in_unit s.hpos s.hsmall _ _ _ hu⟩
    · simp at hc

theorem actual_yPatch_in_unitRegion (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (p : HostPatch s.h)
    (hp : p ∈ s.yPatches y hy) :
    (p.profile s.hpos s.hsmall).carrier ⊆ yUnitRegion s y hy := by
  classical
  simp only [CapAssembly.Setup.yPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · intro u hu
    exact Or.inl ⟨s.key, s.key_normal, root_patch_in_unit s.hpos s.hsmall _ _ _ hu⟩
  · obtain ⟨z, _, hc⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.yCapChoice at hc
    split at hc
    · rename_i hz
      have he := Option.some.inj hc
      subst p
      intro u hu
      exact Or.inl ⟨z, hz.2.1, cap_patch_in_unit s.hpos s.hsmall _ _ _ hu⟩
    · simp at hc
  · unfold CapAssembly.Setup.yMacroPatches at hp
    split at hp
    · simp at hp
    · have he := List.mem_singleton.mp hp
      subst p
      intro u hu
      exact Or.inr (s.yMacro_in_region y hu)

theorem xy_unit_cap_height_ne (s : CapAssembly.Setup frame) (x y z : V)
    (hz : (frame.rectangle z).normal = .z) (row : ℝ) {u v : PlanePoint}
    (hu : u ∈ (motionWindow (frame.rectangle y).support (s.xyHeight x y)).closed)
    (hv : v ∈ (motionWindow row (frame.rectangle z).support).closed) : u 1 ≠ v 1 := by
  apply unit_window_height_ne hu hv
  left
  have hb := xyPairHeight_below_caps (s.axisMin .z) (s.index x) (s.index y)
  rw [← actual_xy_height s x y] at hb
  linarith [s.min_le_support .z z hz]

theorem xUnitRegions_same_height_gap (s : CapAssembly.Setup frame) (x w : V)
    (hx : (frame.rectangle x).normal = .x) (hw : (frame.rectangle w).normal = .x)
    (hne : x ≠ w) {u v : PlanePoint} (hu : u ∈ xUnitRegion s x hx)
    (hv : v ∈ xUnitRegion s w hw) (he : u 1 = v 1) :
    u 0+1 ≤ v 0 ∨ v 0+1 ≤ u 0 := by
  rcases hu with ⟨z, hz, hu⟩ | ⟨y, hu⟩
  · rcases hv with ⟨z', hz', hv⟩ | ⟨y', hv⟩
    · exact unit_window_horizontal_gap hu hv (s.xRows_separated z z' x w hx hw (Or.inr hne))
    · exact (xy_unit_cap_height_ne s w y' z hz _ hv hu he.symm).elim
  · rcases hv with ⟨z', hz', hv⟩ | ⟨y', hv⟩
    · exact (xy_unit_cap_height_ne s x y z' hz' _ hu hv he).elim
    · exact (unit_window_height_ne hu hv
        (actual_xy_heights_separated s x y w y' (Or.inl hne)) he).elim

theorem macro_unit_cap_height_ne (s : CapAssembly.Setup frame) (y z : V)
    (hz : (frame.rectangle z).normal = .z) (row : ℝ) {u v : PlanePoint}
    (hu : u ∈ s.yMacroRegion y)
    (hv : v ∈ (motionWindow row (frame.rectangle z).support).closed) : u 1 ≠ v 1 := by
  have hlow := (hv 1).1
  change (frame.rectangle z).support-1 ≤ v 1 at hlow
  have hhigh := s.yMacroRegion_below_caps y hu
  intro he
  linarith [s.min_le_support .z z hz]

theorem macro_distinct_height_ne (s : CapAssembly.Setup frame) (y w : V)
    (hne : y ≠ w) {u v : PlanePoint} (hu : u ∈ s.yMacroRegion y)
    (hv : v ∈ s.yMacroRegion w) : u 1 ≠ v 1 := by
  have hi : s.index y ≠ s.index w := fun h => hne (s.index.injective h)
  intro he
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hgap : (s.yBandData y).B+10*(Fintype.card V)+2 < (s.yBandData w).B+7 :=
      xyBandBase_separated (s.axisMin .z) (Fintype.card V) (Fintype.card V)
        (s.index y) (s.index w) hlt
    linarith [hu.2.2.2, hv.2.2.1]
  · have hgap : (s.yBandData w).B+10*(Fintype.card V)+2 < (s.yBandData y).B+7 :=
      xyBandBase_separated (s.axisMin .z) (Fintype.card V) (Fintype.card V)
        (s.index w) (s.index y) hlt
    linarith [hv.2.2.2, hu.2.2.1]

theorem yUnitRegions_same_height_gap (s : CapAssembly.Setup frame) (y w : V)
    (hy : (frame.rectangle y).normal = .y) (hw : (frame.rectangle w).normal = .y)
    (hne : y ≠ w) {u v : PlanePoint} (hu : u ∈ yUnitRegion s y hy)
    (hv : v ∈ yUnitRegion s w hw) (he : u 1 = v 1) :
    u 0+1 ≤ v 0 ∨ v 0+1 ≤ u 0 := by
  rcases hu with ⟨z, hz, hu⟩ | hu
  · rcases hv with ⟨z', hz', hv⟩ | hv
    · exact unit_window_horizontal_gap hu hv (s.yColumns_separated z z' y w hy hw (Or.inr hne))
    · exact (macro_unit_cap_height_ne s w z hz _ hv hu he.symm).elim
  · rcases hv with ⟨z', hz', hv⟩ | hv
    · exact (macro_unit_cap_height_ne s y z' hz' _ hu hv he).elim
    · exact (macro_distinct_height_ne s y w hne hu hv he).elim

/-- Exact port heights, rather than the coarser macro bounding rectangle,
put all permanent Y macro material inside its actual vertical spine span. -/
theorem xy_macro_spine_height (d : XYBandData) (ports : List (XYBandPort d))
    {u : PlanePoint} (hu : u ∈ (xyYMacroProfile d ports).carrier) :
    d.B+8-1/20 ≤ u 1 ∧ u 1 ≤ d.B+10*d.p+1 := by
  obtain ⟨r, hr, hu⟩ := hu
  rw [xyYMacroProfile_rectangles] at hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hu 1
    · have hz := hu 1
      change d.B+8-1/20 ≤ u 1 ∧ u 1 ≤ d.B+8+1/20 at hz
      have hp : (1 : ℝ) ≤ d.p := by exact_mod_cast (show 1 ≤ d.p from d.ppos)
      exact ⟨hz.1, by linarith [hz.2]⟩
  · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    have hb := xy_y_port_height e hr
    have he := e.height_bounds
    constructor <;> linarith [hb.1, hb.2, he.1, he.2, (hu 1).1, (hu 1).2]

theorem xy_macro_boundary_fill (d : XYBandData) (ports : List (XYBandPort d))
    {u : PlanePoint} (hu : u ∈ (xyYMacroProfile d ports).carrier) :
    ![d.L, u 1] ∈ (xyYMacroProfile d ports).carrier := by
  have hz := xy_macro_spine_height d ports hu
  refine ⟨d.spine, ?_, ?_⟩
  · simp [xyYMacroProfile_rectangles]
  · intro i
    fin_cases i
    · change d.L ≤ d.L ∧ d.L ≤ d.L+1/10
      constructor <;> linarith
    · exact hz

theorem actual_y_patch_left_or_fill (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (p : HostPatch s.h)
    (hp : p ∈ s.yPatches y hy) {u : PlanePoint}
    (hu : u ∈ (p.profile s.hpos s.hsmall).carrier) :
    u 0 < s.axisMin .x-2 ∨
      ![s.axisMin .x-2, u 1] ∈ (p.profile s.hpos s.hsmall).carrier := by
  classical
  simp only [CapAssembly.Setup.yPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · left
    have hb := root_patch_in_unit s.hpos s.hsmall
      (decide (frame.graph.Adj s.key y)) (s.yPort s.key y hy).xi
      (frame.rectangle s.key).support hu
    have h0 := (hb 0).2
    change u 0 ≤ (s.yPort s.key y hy).xi+1 at h0
    linarith [s.yColumn_far_left s.key y hy]
  · obtain ⟨z, _, hc⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.yCapChoice at hc
    split at hc
    · have he := Option.some.inj hc
      subst p
      left
      have hb := cap_patch_in_unit s.hpos s.hsmall
        (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
        (s.yPort z y hy).xi (frame.rectangle z).support hu
      have h0 := (hb 0).2
      change u 0 ≤ (s.yPort z y hy).xi+1 at h0
      linarith [s.yColumn_far_left z y hy]
    · simp at hc
  · unfold CapAssembly.Setup.yMacroPatches at hp
    split at hp
    · simp at hp
    · have he := List.mem_singleton.mp hp
      subst p
      right
      exact xy_macro_boundary_fill (s.yBandData y) (s.yXYPorts y) hu

theorem actual_y_boundary_fill (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) (route : Profile)
    (hg : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hleft : ∀ u ∈ route.carrier, u 0 ≤ s.axisMin .x-2)
    {u : PlanePoint} (hu : u ∈ (s.yPlate y hy route hg).profile.carrier)
    (huL : s.axisMin .x-2 ≤ u 0) :
    ![s.axisMin .x-2, u 1] ∈ (s.yPlate y hy route hg).profile.carrier := by
  obtain ⟨r, hr, hu⟩ := hu
  rcases (fullHostProfile_mem_rectangles s.hpos s.hsmall route (s.yPatches y hy) hg r).mp hr
      with hr | ⟨p, hp, hr⟩
  · have hur : u ∈ route.carrier := ⟨r, hr, hu⟩
    have he0 : s.axisMin .x-2 = u 0 := le_antisymm huL (hleft u hur)
    have he : ![s.axisMin .x-2, u 1] = u := by
      funext i
      fin_cases i
      · exact he0
      · rfl
    rw [he]
    refine ⟨r, ?_, hu⟩
    exact (fullHostProfile_mem_rectangles s.hpos s.hsmall route (s.yPatches y hy) hg r).mpr
      (Or.inl hr)
  · rcases actual_y_patch_left_or_fill s y hy p hp ⟨r, hr, hu⟩ with hleft | hfill
    · exact (not_lt_of_ge huL hleft).elim
    · obtain ⟨q, hq, huq⟩ := hfill
      refine ⟨q, ?_, huq⟩
      exact (fullHostProfile_mem_rectangles s.hpos s.hsmall route (s.yPatches y hy) hg q).mpr
        (Or.inr ⟨p, hp, hq⟩)

#print axioms xUnitRegions_same_height_gap
#print axioms yUnitRegions_same_height_gap
#print axioms actual_y_boundary_fill
#print axioms xActualUnitRegion_subset_unitRegion
#print axioms actual_xPatch_in_actualUnitRegion

end
end BlockMotion
end Conj1
