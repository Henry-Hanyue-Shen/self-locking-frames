import Mathlib
import Conj1.GlueGeomCapsBridges

/-!
# Literal retained material of the complete cap

Reference pieces are mapped once. The final-coordinate ordinary YZ bridge
pieces are not mapped again. These are exact list membership statements,
not assumptions about containment or contact.
-/

namespace Conj1
namespace GlueGeom
namespace GlobalCaps

open BlockGeom BlockGeom.Caps

variable (d : Data) (os : List (OrdinaryPort d)) (ks : List (KeyPort d))
  (ys : List (RootYPort d)) (xs : List (XPort d))

theorem ordinaryRect_mem_profile {p : OrdinaryPort d} (hp : p ∈ os)
    {r : Rect} (hr : r ∈ p.rectangles) : r ∈ (profile d os ks ys).rectangles := by
  rw [profile_rectangles]
  apply List.mem_append.mpr
  left
  change r ∈ ordinaryRectangles d os ++ ks.flatMap KeyPort.rectangles
  apply List.mem_append.mpr
  left
  exact List.mem_cons_of_mem (core d) (List.mem_flatMap.mpr ⟨p, hp, hr⟩)

theorem keyRect_mem_profile {p : KeyPort d} (hp : p ∈ ks)
    {r : Rect} (hr : r ∈ p.rectangles) : r ∈ (profile d os ks ys).rectangles := by
  rw [profile_rectangles]
  apply List.mem_append.mpr
  left
  change r ∈ ordinaryRectangles d os ++ ks.flatMap KeyPort.rectangles
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hr⟩))

theorem rootYRect_mem_profile {p : RootYPort d} (hp : p ∈ ys)
    {r : Rect} (hr : r ∈ rootYArm d p.port :: hostRects d p.port p.framed) :
    r ∈ (profile d os ks ys).rectangles := by
  rw [profile_rectangles]
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hr⟩))

theorem baseRect_mem_reference {r : Rect} (hr : r ∈ (profile d os ks ys).rectangles) :
    r ∈ (referenceProfile d os ks ys xs).rectangles := by
  rw [referenceProfile_rectangles]
  exact List.mem_append.mpr (Or.inl hr)

theorem bridgeXRect_mem_reference {p : XPort d} (hp : p ∈ xs)
    {r : Rect} (hr : r ∈ (xzBridgeProfile d p).rectangles) :
    r ∈ (referenceProfile d os ks ys xs).rectangles := by
  rw [referenceProfile_rectangles]
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hr⟩))

variable (L lam : ℝ) (hlam : 1 < lam) (zs : List (YPort d))

theorem mappedRect_mem_finalProfile {r : Rect}
    (hr : r ∈ (referenceProfile d os ks ys xs).rectangles) :
    mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) r ∈
      (finalProfile L lam hlam d os ks ys xs zs).rectangles := by
  rw [finalProfile_rectangles]
  exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨r, hr, rfl⟩))

theorem mappedCore_mem_finalProfile :
    mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) (core d) ∈
      (finalProfile L lam hlam d os ks ys xs zs).rectangles :=
  mappedRect_mem_finalProfile d os ks ys xs L lam hlam zs (core_mem_reference d os ks ys xs)

theorem ordinaryRect_mem_finalProfile {p : OrdinaryPort d} (hp : p ∈ os)
    {r : Rect} (hr : r ∈ p.rectangles) :
    mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) r ∈
      (finalProfile L lam hlam d os ks ys xs zs).rectangles :=
  mappedRect_mem_finalProfile d os ks ys xs L lam hlam zs
    (baseRect_mem_reference d os ks ys xs (ordinaryRect_mem_profile d os ks ys hp hr))

theorem keyRect_mem_finalProfile {p : KeyPort d} (hp : p ∈ ks)
    {r : Rect} (hr : r ∈ p.rectangles) :
    mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) r ∈
      (finalProfile L lam hlam d os ks ys xs zs).rectangles :=
  mappedRect_mem_finalProfile d os ks ys xs L lam hlam zs
    (baseRect_mem_reference d os ks ys xs (keyRect_mem_profile d os ks ys hp hr))

theorem rootYRect_mem_finalProfile {p : RootYPort d} (hp : p ∈ ys)
    {r : Rect} (hr : r ∈ rootYArm d p.port :: hostRects d p.port p.framed) :
    mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) r ∈
      (finalProfile L lam hlam d os ks ys xs zs).rectangles :=
  mappedRect_mem_finalProfile d os ks ys xs L lam hlam zs
    (baseRect_mem_reference d os ks ys xs (rootYRect_mem_profile d os ks ys hp hr))

theorem rootYArm_mem_finalProfile {p : RootYPort d} (hp : p ∈ ys) :
    mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) (rootYArm d p.port) ∈
      (finalProfile L lam hlam d os ks ys xs zs).rectangles :=
  rootYRect_mem_finalProfile d os ks ys xs L lam hlam zs hp (by simp)

theorem rootYHostRect_mem_finalProfile {p : RootYPort d} (hp : p ∈ ys)
    {r : Rect} (hr : r ∈ hostRects d p.port p.framed) :
    mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) r ∈
      (finalProfile L lam hlam d os ks ys xs zs).rectangles :=
  rootYRect_mem_finalProfile d os ks ys xs L lam hlam zs hp (List.mem_cons_of_mem _ hr)

theorem bridgeXRect_mem_finalProfile {p : XPort d} (hp : p ∈ xs)
    {r : Rect} (hr : r ∈ (xzBridgeProfile d p).rectangles) :
    mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)) r ∈
      (finalProfile L lam hlam d os ks ys xs zs).rectangles :=
  mappedRect_mem_finalProfile d os ks ys xs L lam hlam zs
    (bridgeXRect_mem_reference d os ks ys xs hp hr)

theorem bridgeYRect_mem_finalProfile {p : YPort d} (hp : p ∈ zs)
    {r : Rect} (hr : r ∈ (yzBridgeProfile L lam hlam d p).rectangles) :
    r ∈ (finalProfile L lam hlam d os ks ys xs zs).rectangles := by
  rw [finalProfile_rectangles]
  exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨p, hp, hr⟩))

theorem rect_mem_finalPlate_boxes (c : ℝ) {r : Rect}
    (hr : r ∈ (finalProfile L lam hlam d os ks ys xs zs).rectangles) :
    r.extrude .z c d.h d.hpos.le ∈ (finalPlate L lam hlam d os ks ys xs zs c).boxes :=
  List.mem_map.mpr ⟨r, hr, rfl⟩

#print axioms ordinaryRect_mem_finalProfile
#print axioms keyRect_mem_finalProfile
#print axioms rootYHostRect_mem_finalProfile
#print axioms bridgeXRect_mem_finalProfile
#print axioms bridgeYRect_mem_finalProfile

end GlobalCaps
end GlueGeom
end Conj1
