import Mathlib
import Conj1.GlueGeomCaps
import Conj1.BlockGeomStretch

/-!
# The literal cap construction after the common partial x stretch

Every core, arm, slot and retained frame rectangle is mapped.  No frame is
assumed fixed pointwise, and no output connectivity is assumed.  The legal
profile is supplied by BlockGeom's actual coordinate-homeomorphism constructor.
The ordinary YZ bridge, which is specified in final coordinates, is still an
additional plugin and is not implicitly included here.
-/

namespace Conj1
namespace GlueGeom
namespace GlobalCaps

open BlockGeom BlockGeom.Caps

theorem rectOverlap_map (e : Fin 2 → ℝ ≃o ℝ) {r s : Rect}
    (h : RectOverlap r s) : RectOverlap (mapRect e r) (mapRect e s) := by
  rw [rectOverlap_iff] at h ⊢
  intro j
  exact ⟨(e j).strictMono (h j).1, (e j).strictMono (h j).2⟩

theorem stretched_arm_core_overlap (e : Fin 2 → ℝ ≃o ℝ) (d : Data) (p : YPort d) :
    RectOverlap (mapRect e (core d)) (mapRect e (rootYArm d p)) :=
  rectOverlap_map e (rootYArm_core_overlap d p)

theorem stretched_arm_pad_overlap (e : Fin 2 → ℝ ≃o ℝ) (d : Data) (p : YPort d) :
    RectOverlap (mapRect e (rootYArm d p)) (mapRect e (rootYPad d p)) :=
  rectOverlap_map e (rootYArm_pad_overlap d p)

noncomputable def stretchedProfile (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) : Profile :=
  stretchProfile L lam hlam (profile d os ks ys)

@[simp] theorem stretchedProfile_rectangles (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) :
    (stretchedProfile L lam hlam d os ks ys).rectangles =
      (baseRects d os ks ++
        ys.flatMap (fun p => rootYArm d p.port :: hostRects d p.port p.framed)).map
          (mapRect (xStretchPlaneAxes L lam hlam)) := by
  simp [stretchedProfile, stretchProfile]

theorem stretchedProfile_carrier (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) :
    (stretchedProfile L lam hlam d os ks ys).carrier =
      coordinateHomeomorph (xStretchPlaneAxes L lam hlam) ''
        (profile d os ks ys).carrier :=
  mapProfile_carrier _ _

theorem stretched_rootY_column_bounds (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (p : YPort d) (framed : Bool) {r : Rect}
    (hr : r ∈ (stretchProfile L lam hlam (rootYProfile d p framed)).rectangles) :
    leftStretch L lam (p.xi-1) ≤ r.lo 0 ∧
      r.hi 0 ≤ leftStretch L lam (p.xi+1) ∧
      d.v ≤ r.lo 1 ∧ r.hi 1 ≤ p.b+4*d.h := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hlo, hhi, hb, ht⟩ := rootYProfile_column_bounds d p framed hq
  have hm := (leftStretch_strictMono (L := L) hlam).monotone
  simpa [mapRect, xStretchPlaneAxes] using
    (show leftStretch L lam (p.xi-1) ≤ leftStretch L lam (q.lo 0) ∧
      leftStretch L lam (q.hi 0) ≤ leftStretch L lam (p.xi+1) ∧
      d.v ≤ q.lo 1 ∧ q.hi 1 ≤ p.b+4*d.h from ⟨hm hlo, hm hhi, hb, ht⟩)

theorem stretchedProfile_bounds (L lam : ℝ) (hlam : 0 < lam) (hexpand : 1 ≤ lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) {r : Rect}
    (hr : r ∈ (stretchedProfile L lam hlam d os ks ys).rectangles) :
    r.hi 0 ≤ d.xmax+6*d.h ∧ r.hi 1 ≤ d.ymax+6*d.h := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hx, hy⟩ := profile_bounds d os ks ys hq
  constructor
  · change leftStretch L lam (q.hi 0) ≤ d.xmax+6*d.h
    exact (leftStretch_le_self hexpand).trans hx
  · change q.hi 1 ≤ d.ymax+6*d.h
    exact hy

theorem stretchedProfile_subset_mappedEnvelope (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (hx : d.u+1 ≤ d.rx) (hy : d.v+1 ≤ d.ry)
    (os : List (OrdinaryPort d)) (ks : List (KeyPort d)) (ys : List (RootYPort d)) :
    (stretchedProfile L lam hlam d os ks ys).carrier ⊆
      coordinateHomeomorph (xStretchPlaneAxes L lam hlam) '' crossEnvelope d := by
  rw [stretchedProfile_carrier]
  exact Set.image_mono (profile_subset_crossEnvelope d hx hy os ks ys)

noncomputable def stretchedPlate (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (c : ℝ) : Plate :=
  stretchPlate L lam hlam (plate d os ks ys c)

@[simp] theorem stretchedPlate_normal (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (c : ℝ) :
    (stretchedPlate L lam hlam d os ks ys c).normal = .z := rfl

@[simp] theorem stretchedPlate_support (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (c : ℝ) :
    (stretchedPlate L lam hlam d os ks ys c).support = c := rfl

@[simp] theorem stretchedPlate_thickness (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (c : ℝ) :
    (stretchedPlate L lam hlam d os ks ys c).halfThickness = d.h := rfl

@[simp] theorem stretchedPlate_profile (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (c : ℝ) :
    (stretchedPlate L lam hlam d os ks ys c).profile =
      stretchedProfile L lam hlam d os ks ys := by
  exact stretchPlate_profile_yz L lam hlam (plate d os ks ys c) (by
    change Axis.z ≠ Axis.x
    decide)

theorem stretchedPlate_boxes (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (c : ℝ) :
    (stretchedPlate L lam hlam d os ks ys c).boxes =
      (plate d os ks ys c).boxes.map (mapBox (xStretchAxes L lam hlam)) := by
  apply stretchPlate_boxes
  intro hn
  change Axis.z = Axis.x at hn
  cases hn

theorem stretchedPlate_solid (L lam : ℝ) (hlam : 0 < lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (c : ℝ) :
    (stretchedPlate L lam hlam d os ks ys c).solid =
      xStretch L lam hlam '' (plate d os ks ys c).solid := by
  apply stretchPlate_solid
  intro hn
  change Axis.z = Axis.x at hn
  cases hn

theorem stretchedPlate_upper_bounds (L lam : ℝ) (hlam : 0 < lam) (hexpand : 1 ≤ lam)
    (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
    (ys : List (RootYPort d)) (c : ℝ) :
    UpperBound (stretchedPlate L lam hlam d os ks ys c) .x (d.xmax+6*d.h) ∧
      UpperBound (stretchedPlate L lam hlam d os ks ys c) .y (d.ymax+6*d.h) := by
  obtain ⟨hx, hy⟩ := plate_upper_bounds d os ks ys c
  constructor
  · intro b hb
    rw [stretchedPlate_boxes] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    change leftStretch L lam (q.hi .x) ≤ d.xmax+6*d.h
    exact (leftStretch_le_self hexpand).trans (hx q hq)
  · intro b hb
    rw [stretchedPlate_boxes] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    change q.hi .y ≤ d.ymax+6*d.h
    exact hy q hq

#print axioms stretchedProfile
#print axioms stretched_arm_core_overlap
#print axioms stretchedPlate_solid
#print axioms stretchedPlate_upper_bounds

end GlobalCaps
end GlueGeom
end Conj1
