import Mathlib
import Conj1.GlueGeomCapsCover
import Conj1.GlueGeomCapsIndexedMembership

/-!
# Root-Z local material covers inside the actual graph-selected final cap

The long local rectangle is genuinely covered by the overlapping arm and bar.
The cover is transported through the common partial stretch, then through
literal membership of the split rectangles in the complete final cap.
-/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

theorem openCover_stretchPlate (L lam : ℝ) (hlam : 0 < lam)
    {p q : Plate} (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (hcover : OpenBoxesCover p q) :
    OpenBoxesCover (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) := by
  intro a ha x hx
  rw [stretchPlate_boxes L lam hlam p hp] at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, rfl⟩ := (coordinateHomeomorph (xStretchAxes L lam hlam)).surjective x
  have hy := (mapBox_mem_openSet (xStretchAxes L lam hlam) b y).mp hx
  obtain ⟨c, hc, hyc⟩ := hcover b hb y hy
  refine ⟨mapBox (xStretchAxes L lam hlam) c, ?_, ?_⟩
  · rw [stretchPlate_boxes L lam hlam q hq]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · exact (mapBox_mem_openSet (xStretchAxes L lam hlam) c y).mpr hyc

theorem solid_subset_stretchPlate (L lam : ℝ) (hlam : 0 < lam)
    {p q : Plate} (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (hsub : p.solid ⊆ q.solid) :
    (stretchPlate L lam hlam p).solid ⊆ (stretchPlate L lam hlam q).solid := by
  rw [stretchPlate_solid L lam hlam p hp, stretchPlate_solid L lam hlam q hq]
  exact Set.image_mono hsub

namespace GlobalCaps

variable (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
  (ys : List (RootYPort d)) (xs : List (XPort d))
  (L lam : ℝ) (hlam : 1 < lam) (zs : List (YPort d))

theorem stretchedKeyPlate_boxesEmbed {p : KeyPort d} (hp : p ∈ ks) (c : ℝ) :
    BoxesEmbed (stretchPlate L lam (lt_trans zero_lt_one hlam) (keyPlate d [p] c))
      (finalPlate L lam hlam d os ks ys xs zs c) := by
  apply boxesEmbed_of_rectangles
    (p := stretchPlate L lam (lt_trans zero_lt_one hlam) (keyPlate d [p] c))
    (q := finalPlate L lam hlam d os ks ys xs zs c) rfl rfl rfl
  intro r hr
  rw [stretchPlate_profile_yz L lam (lt_trans zero_lt_one hlam) (keyPlate d [p] c)
    (by change Axis.z ≠ Axis.x; decide)] at hr
  change r ∈ ((keyProfile d [p]).rectangles.map
    (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)))) at hr
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  simp only [keyProfile_rectangles, keyRectangles, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact mappedCore_mem_finalProfile d os ks ys xs L lam hlam zs
  · exact keyRect_mem_finalProfile d os ks ys xs L lam hlam zs hp hq

theorem stretchedSlotXSource_openCover {p : XPort d} (hp : KeyPort.xHost p ∈ ks) (c : ℝ) :
    OpenBoxesCover (stretchPlate L lam (lt_trans zero_lt_one hlam) (slotXSource d p c))
      (finalPlate L lam hlam d os ks ys xs zs c) := by
  have hlocal := openCover_stretchPlate L lam (lt_trans zero_lt_one hlam)
    (p := slotXSource d p c) (q := keyPlate d [.xHost p] c)
    (by intro hn; change Axis.z = Axis.x at hn; cases hn)
    (by intro hn; change Axis.z = Axis.x at hn; cases hn)
    (slotXSource_openCover d p c)
  have hembed := stretchedKeyPlate_boxesEmbed d os ks ys xs L lam hlam zs hp c
  intro a ha x hx
  obtain ⟨b, hb, hxb⟩ := hlocal a ha x hx
  exact ⟨b, hembed b hb, hxb⟩

theorem stretchedSlotYSource_openCover {p : YPort d} (hp : KeyPort.yHost p ∈ ks) (c : ℝ) :
    OpenBoxesCover (stretchPlate L lam (lt_trans zero_lt_one hlam) (slotYSource d p c))
      (finalPlate L lam hlam d os ks ys xs zs c) := by
  have hlocal := openCover_stretchPlate L lam (lt_trans zero_lt_one hlam)
    (p := slotYSource d p c) (q := keyPlate d [.yHost p] c)
    (by intro hn; change Axis.z = Axis.x at hn; cases hn)
    (by intro hn; change Axis.z = Axis.x at hn; cases hn)
    (slotYSource_openCover d p c)
  have hembed := stretchedKeyPlate_boxesEmbed d os ks ys xs L lam hlam zs hp c
  intro a ha x hx
  obtain ⟨b, hb, hxb⟩ := hlocal a ha x hx
  exact ⟨b, hembed b hb, hxb⟩

theorem stretchedSlotXSource_solid_subset {p : XPort d} (hp : KeyPort.xHost p ∈ ks) (c : ℝ) :
    (stretchPlate L lam (lt_trans zero_lt_one hlam) (slotXSource d p c)).solid ⊆
      (finalPlate L lam hlam d os ks ys xs zs c).solid := by
  have hlocal := solid_subset_stretchPlate L lam (lt_trans zero_lt_one hlam)
    (p := slotXSource d p c) (q := keyPlate d [.xHost p] c)
    (by intro hn; change Axis.z = Axis.x at hn; cases hn)
    (by intro hn; change Axis.z = Axis.x at hn; cases hn)
    (slotXSource_solid_subset d p c)
  exact hlocal.trans (stretchedKeyPlate_boxesEmbed d os ks ys xs L lam hlam zs hp c).solid_subset

theorem stretchedSlotYSource_solid_subset {p : YPort d} (hp : KeyPort.yHost p ∈ ks) (c : ℝ) :
    (stretchPlate L lam (lt_trans zero_lt_one hlam) (slotYSource d p c)).solid ⊆
      (finalPlate L lam hlam d os ks ys xs zs c).solid := by
  have hlocal := solid_subset_stretchPlate L lam (lt_trans zero_lt_one hlam)
    (p := slotYSource d p c) (q := keyPlate d [.yHost p] c)
    (by intro hn; change Axis.z = Axis.x at hn; cases hn)
    (by intro hn; change Axis.z = Axis.x at hn; cases hn)
    (slotYSource_solid_subset d p c)
  exact hlocal.trans (stretchedKeyPlate_boxesEmbed d os ks ys xs L lam hlam zs hp c).solid_subset

end GlobalCaps

namespace GlobalLayout

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem slotXSource_openCover_capPlate (z v : V) {p : XPort (s.capData z)}
    (hp : s.capChoice z v = some (.rootZ (.xHost p))) :
    OpenBoxesCover (stretchPlate (globalCut frame) (globalScale frame s.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
      (GlobalCaps.slotXSource (s.capData z) p (frame.rectangle z).support)) (s.capPlate z) :=
  GlobalCaps.stretchedSlotXSource_openCover (s.capData z)
    (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
    (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
    (s.bridgeYPorts z) (s.rootZPort_mem_of_choice z v hp) (frame.rectangle z).support

theorem slotYSource_openCover_capPlate (z v : V) {p : YPort (s.capData z)}
    (hp : s.capChoice z v = some (.rootZ (.yHost p))) :
    OpenBoxesCover (stretchPlate (globalCut frame) (globalScale frame s.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
      (GlobalCaps.slotYSource (s.capData z) p (frame.rectangle z).support)) (s.capPlate z) :=
  GlobalCaps.stretchedSlotYSource_openCover (s.capData z)
    (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
    (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
    (s.bridgeYPorts z) (s.rootZPort_mem_of_choice z v hp) (frame.rectangle z).support

theorem slotXSource_solid_subset_capPlate (z v : V) {p : XPort (s.capData z)}
    (hp : s.capChoice z v = some (.rootZ (.xHost p))) :
    (stretchPlate (globalCut frame) (globalScale frame s.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
      (GlobalCaps.slotXSource (s.capData z) p (frame.rectangle z).support)).solid ⊆ (s.capPlate z).solid :=
  GlobalCaps.stretchedSlotXSource_solid_subset (s.capData z)
    (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
    (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
    (s.bridgeYPorts z) (s.rootZPort_mem_of_choice z v hp) (frame.rectangle z).support

theorem slotYSource_solid_subset_capPlate (z v : V) {p : YPort (s.capData z)}
    (hp : s.capChoice z v = some (.rootZ (.yHost p))) :
    (stretchPlate (globalCut frame) (globalScale frame s.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
      (GlobalCaps.slotYSource (s.capData z) p (frame.rectangle z).support)).solid ⊆ (s.capPlate z).solid :=
  GlobalCaps.stretchedSlotYSource_solid_subset (s.capData z)
    (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
    (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
    (s.bridgeYPorts z) (s.rootZPort_mem_of_choice z v hp) (frame.rectangle z).support

#print axioms slotXSource_openCover_capPlate
#print axioms slotYSource_openCover_capPlate
#print axioms slotXSource_solid_subset_capPlate
#print axioms slotYSource_solid_subset_capPlate

end GlobalLayout
end GlueGeom
end Conj1
