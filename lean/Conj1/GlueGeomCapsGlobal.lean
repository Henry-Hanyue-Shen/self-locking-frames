import Mathlib
import Conj1.GlueGeomCapsBridges
import Conj1.GlueGeomCapSeparation

/-!
# Complete actual cap material in the global depth envelope

Instantiates the arbitrary Data construction with U's sweep-sized macro
coordinates. Every ordinary/root-Z/root-Y/XZ-bridge/YZ-bridge rectangle lies
in the asserted global region by its computed coordinates. No material
containment or connectivity hypothesis is passed to the final constructor.
Graph incidence and menu selection are handled by the global assembly layer.
-/

namespace Conj1
namespace GlueGeom
namespace GlobalCaps

open BlockGeom BlockGeom.Caps

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem globalData_core_size (frame : EndpointFrame V) (k : ℕ) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    (globalCapData frame k h hh hs).u+1 ≤ (globalCapData frame k h hh hs).rx ∧
      (globalCapData frame k h hh hs).v+1 ≤ (globalCapData frame k h hh hs).ry := by
  dsimp [globalCapData]
  constructor <;> linarith [(globalWidth_large frame).1, globalDelta_one_le frame]

theorem globalPort_column_left (frame : EndpointFrame V) (k : ℕ) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (p : YPort (globalCapData frame k h hh hs)) :
    p.xi+1 ≤ globalCut frame := by
  have hp := p.column_high
  change p.xi+1 < globalCapOrigin frame k + globalWidth frame at hp
  exact hp.le.trans (globalCapOrigin_below_cut frame k)

theorem mapped_crossEnvelope_subset_globalRegion (frame : EndpointFrame V)
    (k : ℕ) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (lam : ℝ) (hlam : 0 < lam) :
    coordinateHomeomorph (xStretchPlaneAxes (globalCut frame) lam hlam) ''
      crossEnvelope (globalCapData frame k h hh hs) ⊆ globalCapRegion frame lam k := by
  rintro x ⟨y, hy, rfl⟩
  have hm := (leftStretch_strictMono (L := globalCut frame) hlam).monotone
  change leftStretch (globalCut frame) lam (globalCapOrigin frame k) ≤
      leftStretch (globalCut frame) lam (y 0) ∧
    globalCapOrigin frame k ≤ y 1 ∧
    (leftStretch (globalCut frame) lam (y 0) ≤
      leftStretch (globalCut frame) lam (globalCapOrigin frame k + globalWidth frame) ∨
      y 1 ≤ globalCapOrigin frame k + globalWidth frame)
  rcases hy with ⟨hlx, _, hly, huy⟩ | ⟨hlx, hux, hly, _⟩
  · exact ⟨hm hlx, hly, Or.inr huy⟩
  · exact ⟨hm hlx, hly, Or.inl (hm hux)⟩

theorem yzBridgeProfile_subset_globalRegion (frame : EndpointFrame V)
    (k : ℕ) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (lam : ℝ) (hlam : 1 < lam)
    (p : YPort (globalCapData frame k h hh hs)) :
    (yzBridgeProfile (globalCut frame) lam hlam _ p).carrier ⊆ globalCapRegion frame lam k := by
  rintro x ⟨r, hr, hxr⟩
  obtain ⟨hlx, hux, hly, _⟩ := yzBridgeProfile_column_bounds (globalCut frame) lam hlam
    _ p (globalPort_column_left frame k h hh hs p) hr
  have hm := (leftStretch_strictMono (L := globalCut frame)
    (lt_trans zero_lt_one hlam)).monotone
  have hp0 : globalCapOrigin frame k ≤ p.xi := by
    have hp := p.column_low
    change globalCapOrigin frame k+1 < p.xi at hp
    linarith
  have hp1 : p.xi+1 ≤ globalCapOrigin frame k+globalWidth frame := p.column_high.le
  have hv : globalCapOrigin frame k ≤ (globalCapData frame k h hh hs).ry-h := by
    dsimp [globalCapData]
    linarith [(globalWidth_large frame).1, globalDelta_one_le frame]
  refine ⟨(hm hp0).trans (hlx.trans (hxr 0).1), hv.trans (hly.trans (hxr 1).1), ?_⟩
  exact Or.inl ((hxr 0).2.trans (hux.trans (hm hp1)))

theorem finalProfile_subset_globalRegion (frame : EndpointFrame V)
    (k : ℕ) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (lam : ℝ) (hlam : 1 < lam)
    (os : List (OrdinaryPort (globalCapData frame k h hh hs)))
    (ks : List (KeyPort (globalCapData frame k h hh hs)))
    (ys : List (RootYPort (globalCapData frame k h hh hs)))
    (xs : List (XPort (globalCapData frame k h hh hs)))
    (zs : List (YPort (globalCapData frame k h hh hs))) :
    (finalProfile (globalCut frame) lam hlam _ os ks ys xs zs).carrier ⊆
      globalCapRegion frame lam k := by
  rw [finalProfile, mergeStarProfiles_carrier]
  rintro x (hx | ⟨q, hq, hx⟩)
  · change x ∈ (mapProfile (xStretchPlaneAxes (globalCut frame) lam (lt_trans zero_lt_one hlam))
      (referenceProfile _ os ks ys xs)).carrier at hx
    rw [mapProfile_carrier] at hx
    obtain ⟨hwidth, hheight⟩ := globalData_core_size frame k h hh hs
    have href := referenceProfile_subset_crossEnvelope _ hwidth hheight os ks ys xs
    exact mapped_crossEnvelope_subset_globalRegion frame k h hh hs lam
      (lt_trans zero_lt_one hlam) (Set.image_mono href hx)
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact yzBridgeProfile_subset_globalRegion frame k h hh hs lam hlam p hx

/-- Actual final Z plate, with the globally chosen expansion factor. -/
noncomputable def globalFinalPlate (frame : EndpointFrame V)
    (k : ℕ) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (os : List (OrdinaryPort (globalCapData frame k h hh hs)))
    (ks : List (KeyPort (globalCapData frame k h hh hs)))
    (ys : List (RootYPort (globalCapData frame k h hh hs)))
    (xs : List (XPort (globalCapData frame k h hh hs)))
    (zs : List (YPort (globalCapData frame k h hh hs))) (c : ℝ) : Plate :=
  finalPlate (globalCut frame) (globalScale frame h) (globalScale_gt_one frame hh hs)
    _ os ks ys xs zs c

@[simp] theorem globalFinalPlate_normal (frame : EndpointFrame V)
    (k : ℕ) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (os : List (OrdinaryPort (globalCapData frame k h hh hs)))
    (ks : List (KeyPort (globalCapData frame k h hh hs)))
    (ys : List (RootYPort (globalCapData frame k h hh hs)))
    (xs : List (XPort (globalCapData frame k h hh hs)))
    (zs : List (YPort (globalCapData frame k h hh hs))) (c : ℝ) :
    (globalFinalPlate frame k h hh hs os ks ys xs zs c).normal = .z := rfl

theorem globalFinalPlate_subset_globalRegion (frame : EndpointFrame V)
    (k : ℕ) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (os : List (OrdinaryPort (globalCapData frame k h hh hs)))
    (ks : List (KeyPort (globalCapData frame k h hh hs)))
    (ys : List (RootYPort (globalCapData frame k h hh hs)))
    (xs : List (XPort (globalCapData frame k h hh hs)))
    (zs : List (YPort (globalCapData frame k h hh hs))) (c : ℝ) :
    (globalFinalPlate frame k h hh hs os ks ys xs zs c).profile.carrier ⊆
      globalCapRegion frame (globalScale frame h) k :=
  finalProfile_subset_globalRegion frame k h hh hs (globalScale frame h)
    (globalScale_gt_one frame hh hs) os ks ys xs zs

theorem globalFinalPlate_upper_bounds (frame : EndpointFrame V)
    (k : ℕ) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (os : List (OrdinaryPort (globalCapData frame k h hh hs)))
    (ks : List (KeyPort (globalCapData frame k h hh hs)))
    (ys : List (RootYPort (globalCapData frame k h hh hs)))
    (xs : List (XPort (globalCapData frame k h hh hs)))
    (zs : List (YPort (globalCapData frame k h hh hs))) (c : ℝ) :
    UpperBound (globalFinalPlate frame k h hh hs os ks ys xs zs c) .x
        (globalSupportMax frame+6*h) ∧
      UpperBound (globalFinalPlate frame k h hh hs os ks ys xs zs c) .y
        (globalSupportMax frame+6*h) := by
  exact finalPlate_upper_bounds (globalCut frame) (globalScale frame h)
    (globalScale_gt_one frame hh hs) _ os ks ys xs zs
    (fun p _ => globalPort_column_left frame k h hh hs p) c

#print axioms finalProfile_subset_globalRegion
#print axioms globalFinalPlate
#print axioms globalFinalPlate_upper_bounds

end GlobalCaps
end GlueGeom
end Conj1

