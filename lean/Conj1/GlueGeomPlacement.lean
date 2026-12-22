import Mathlib
import Conj1.Model
import Conj1.GlueGeomMenu
import Conj1.Gadgets
import Conj1.BlockGeomStretch

/- -/

namespace Conj1
namespace GlueGeom

/-- `reach` is the relative local arm endpoint, distinct from the global cut.
`origin` is a reference point except for bridgeYZ, where it is already final. -/
structure PluginSite where
  origin : Point
  reach : ℝ
  reach_lt : reach < -1
  cut : ℝ
  scale : ℝ
  scale_gt_one : 1 < scale

theorem PluginSite.scale_pos (s : PluginSite) : 0 < s.scale := by
  linarith [s.scale_gt_one]

theorem PluginSite.thickness_lt (s : PluginSite) {h : ℝ} (hh : 0 < h) : h < s.scale * h := by
  nlinarith [s.scale_gt_one]

noncomputable def rawPluginFirst (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Plate :=
  match k with
  | .rootZX => Gadgets.Full.capSlotPlate s.origin h hh hs s.reach s.reach_lt
  | .rootZY => Gadgets.Full.rootZYRootPlate s.origin h hh hs s.reach s.reach_lt
  | .rootYX => Gadgets.Full.rootYXRootPlate s.origin h hh hs s.reach s.reach_lt
  | .rootYZ => Gadgets.Full.rootYZRootPlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeXY => Gadgets.Full.bridgeXYXPlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeXZ => Gadgets.Full.bridgeXZXPlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeYZ => Gadgets.Full.bridgeYZZPlate s.origin h hh hs s.reach s.reach_lt
      (s.scale*h) s.scale (s.thickness_lt hh) s.scale_pos

noncomputable def rawPluginSecond (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Plate :=
  match k with
  | .rootZX => Gadgets.Full.stdHostPlate s.origin h hh hs s.reach s.reach_lt
  | .rootZY => Gadgets.Full.rootZYHostPlate s.origin h hh hs s.reach s.reach_lt
  | .rootYX => Gadgets.Full.rootYXHostPlate s.origin h hh hs s.reach s.reach_lt
  | .rootYZ => Gadgets.Full.rootYZHostPlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeXY => Gadgets.Full.bridgeXYYPlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeXZ => Gadgets.Full.bridgeXZZPlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeYZ => Gadgets.Full.bridgeYZYPlate s.origin h hh hs s.reach s.reach_lt
      (s.scale*h) s.scale (s.thickness_lt hh) s.scale_pos

noncomputable def rawPluginWedge (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Plate :=
  match k with
  | .rootZX => Gadgets.Full.stdWedgePlate s.origin h hh hs s.reach s.reach_lt
  | .rootZY => Gadgets.Full.rootZYWedgePlate s.origin h hh hs s.reach s.reach_lt
  | .rootYX => Gadgets.Full.rootYXWedgePlate s.origin h hh hs s.reach s.reach_lt
  | .rootYZ => Gadgets.Full.rootYZWedgePlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeXY => Gadgets.Full.bridgeXYWPlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeXZ => Gadgets.Full.bridgeXZWPlate s.origin h hh hs s.reach s.reach_lt
  | .bridgeYZ => Gadgets.Full.bridgeYZWPlate s.origin h hh hs s.reach s.reach_lt
      (s.scale*h) s.scale (s.thickness_lt hh) s.scale_pos

@[simp] theorem rawPluginFirst_normal (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginFirst k s h hh hs).normal = k.firstAxis := by cases k <;> rfl

@[simp] theorem rawPluginSecond_normal (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginSecond k s h hh hs).normal = k.secondAxis := by cases k <;> rfl

@[simp] theorem rawPluginWedge_normal (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginWedge k s h hh hs).normal = k.wedgeAxis := by cases k <;> rfl

@[simp] theorem rawPluginFirst_support (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginFirst k s h hh hs).support = s.origin k.firstAxis := by cases k <;> rfl

@[simp] theorem rawPluginSecond_support (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginSecond k s h hh hs).support = s.origin k.secondAxis := by cases k <;> rfl

@[simp] theorem rawPluginFirst_halfThickness (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginFirst k s h hh hs).halfThickness = h := by cases k <;> rfl

@[simp] theorem rawPluginSecond_halfThickness (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginSecond k s h hh hs).halfThickness = h := by cases k <;> rfl

@[simp] theorem rawPluginWedge_halfThickness (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginWedge k s h hh hs).halfThickness = h := by cases k <;> rfl

noncomputable def placePluginPart (k : PluginKind) (s : PluginSite) (p : Plate) : Plate :=
  if k = .bridgeYZ then p else BlockGeom.stretchPlate s.cut s.scale s.scale_pos p

noncomputable def placedPluginFirst (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Plate :=
  placePluginPart k s (rawPluginFirst k s h hh hs)

noncomputable def placedPluginSecond (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Plate :=
  placePluginPart k s (rawPluginSecond k s h hh hs)

noncomputable def placedPluginWedge (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Plate :=
  placePluginPart k s (rawPluginWedge k s h hh hs)

@[simp] theorem placePluginPart_normal (k : PluginKind) (s : PluginSite) (p : Plate) :
    (placePluginPart k s p).normal = p.normal := by
  unfold placePluginPart; split_ifs <;> rfl

@[simp] theorem placePluginPart_support (k : PluginKind) (s : PluginSite) (p : Plate) :
    (placePluginPart k s p).support = p.support := by
  unfold placePluginPart; split_ifs <;> rfl

@[simp] theorem placePluginPart_halfThickness (k : PluginKind) (s : PluginSite) (p : Plate) :
    (placePluginPart k s p).halfThickness = p.halfThickness := by
  unfold placePluginPart; split_ifs <;> rfl

theorem placedPlugin_supports_thickness (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (placedPluginFirst k s h hh hs).normal = k.firstAxis ∧
    (placedPluginFirst k s h hh hs).support = s.origin k.firstAxis ∧
    (placedPluginSecond k s h hh hs).normal = k.secondAxis ∧
    (placedPluginSecond k s h hh hs).support = s.origin k.secondAxis ∧
    (placedPluginFirst k s h hh hs).halfThickness = h ∧
    (placedPluginSecond k s h hh hs).halfThickness = h ∧
    (placedPluginWedge k s h hh hs).normal = k.wedgeAxis ∧
    (placedPluginWedge k s h hh hs).halfThickness = h := by
  simp [placedPluginFirst, placedPluginSecond, placedPluginWedge]

theorem rawPluginFirst_in_stretch (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hX : k.firstAxis = .x ∨ k.secondAxis = .x → s.cut ≤ s.origin .x - h) :
    BlockGeom.InStretchRegion s.cut (rawPluginFirst k s h hh hs) := by
  intro hn
  have he : k.firstAxis = .x := by simpa using hn
  simpa only [rawPluginFirst_support, rawPluginFirst_halfThickness, he] using hX (Or.inl he)

theorem rawPluginSecond_in_stretch (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hX : k.firstAxis = .x ∨ k.secondAxis = .x → s.cut ≤ s.origin .x - h) :
    BlockGeom.InStretchRegion s.cut (rawPluginSecond k s h hh hs) := by
  intro hn
  have he : k.secondAxis = .x := by simpa using hn
  simpa only [rawPluginSecond_support, rawPluginSecond_halfThickness, he] using hX (Or.inr he)

theorem rawPlugin_panel_mask (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    F (rawPluginFirst k s h hh hs) (rawPluginSecond k s h hh hs) = {k.firstFree} := by
  cases k with
  | rootZX =>
    apply (Gadgets.Full.capSlot_stdHost_window s.origin h hh hs s.reach s.reach_lt).exact_mask hh
    all_goals simp [rawPluginFirst, rawPluginSecond]
  | rootZY =>
    apply (Gadgets.Full.rootZYRoot_rootZYHost_window s.origin h hh hs s.reach s.reach_lt).exact_mask hh
    all_goals simp [rawPluginFirst, rawPluginSecond]
  | rootYX =>
    apply (Gadgets.Full.rootYXRoot_rootYXHost_window s.origin h hh hs s.reach s.reach_lt).exact_mask hh
    all_goals simp [rawPluginFirst, rawPluginSecond]
  | rootYZ =>
    apply (Gadgets.Full.rootYZRoot_rootYZHost_window s.origin h hh hs s.reach s.reach_lt).exact_mask hh
    all_goals simp [rawPluginFirst, rawPluginSecond]
  | bridgeXY =>
    apply (Gadgets.Full.bridgeXYX_bridgeXYY_window s.origin h hh hs s.reach s.reach_lt).exact_mask hh
    all_goals simp [rawPluginFirst, rawPluginSecond]
  | bridgeXZ =>
    apply (Gadgets.Full.bridgeXZX_bridgeXZZ_window s.origin h hh hs s.reach s.reach_lt).exact_mask hh
    all_goals simp [rawPluginFirst, rawPluginSecond]
  | bridgeYZ =>
    apply (Gadgets.Full.bridgeYZZ_bridgeYZY_window s.origin h hh hs s.reach s.reach_lt
      (s.scale*h) s.scale (s.thickness_lt hh) s.scale_pos).exact_mask hh
    all_goals simp [rawPluginFirst, rawPluginSecond]

theorem placedPlugin_panel_mask (k : PluginKind) (s : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hX : k.firstAxis = .x ∨ k.secondAxis = .x → s.cut ≤ s.origin .x - h) :
    F (placedPluginFirst k s h hh hs) (placedPluginSecond k s h hh hs) = {k.firstFree} := by
  unfold placedPluginFirst placedPluginSecond placePluginPart
  split_ifs
  · exact rawPlugin_panel_mask k s h hh hs
  · rw [BlockGeom.stretchPlate_F s.cut s.scale s.scale_pos _ _
      (rawPluginFirst_in_stretch k s h hh hs hX) (rawPluginSecond_in_stretch k s h hh hs hX)]
    exact rawPlugin_panel_mask k s h hh hs

#print axioms placedPlugin_supports_thickness
#print axioms placedPlugin_panel_mask

end GlueGeom
end Conj1

