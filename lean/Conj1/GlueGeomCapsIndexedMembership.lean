import Mathlib
import Conj1.GlueGeomCapsMembership
import Conj1.GlueGeomCapIndexed

/-!
# A graph-selected port is retained in that same final cap

The proof follows the actual capChoices/filterMap lists. It uses no existence,
material-containment or contact hypothesis, and retains earlier-neighbour
ports as well as later-neighbour ports.
-/

namespace Conj1
namespace GlueGeom
namespace GlobalLayout

open BlockGeom BlockGeom.Caps

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

noncomputable def CapPort.finalRectangles {d : Data} (L lam : ℝ) (hlam : 1 < lam) :
    CapPort d → List Rect
  | .ordinary p => p.rectangles.map (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)))
  | .rootZ p => p.rectangles.map (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)))
  | .rootY p => (GlobalCaps.rootYArm d p.port :: GlobalCaps.hostRects d p.port p.framed).map
      (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)))
  | .bridgeX p => (GlobalCaps.xzBridgeProfile d p).rectangles.map
      (mapRect (xStretchPlaneAxes L lam (lt_trans zero_lt_one hlam)))
  | .bridgeY p => (GlobalCaps.yzBridgeProfile L lam hlam d p).rectangles

theorem ordinaryPort_mem_of_choice (z v : V) {p : OrdinaryPort (s.capData z)}
    (hp : s.capChoice z v = some (.ordinary p)) : p ∈ s.ordinaryPorts z :=
  List.mem_filterMap.mpr ⟨.ordinary p, s.capChoice_mem z v hp, rfl⟩

theorem rootZPort_mem_of_choice (z v : V) {p : KeyPort (s.capData z)}
    (hp : s.capChoice z v = some (.rootZ p)) : p ∈ s.rootZPorts z :=
  List.mem_filterMap.mpr ⟨.rootZ p, s.capChoice_mem z v hp, rfl⟩

theorem rootYPort_mem_of_choice (z v : V) {p : GlobalCaps.RootYPort (s.capData z)}
    (hp : s.capChoice z v = some (.rootY p)) : p ∈ s.rootYPorts z :=
  List.mem_filterMap.mpr ⟨.rootY p, s.capChoice_mem z v hp, rfl⟩

theorem bridgeXPort_mem_of_choice (z v : V) {p : XPort (s.capData z)}
    (hp : s.capChoice z v = some (.bridgeX p)) : p ∈ s.bridgeXPorts z :=
  List.mem_filterMap.mpr ⟨.bridgeX p, s.capChoice_mem z v hp, rfl⟩

theorem bridgeYPort_mem_of_choice (z v : V) {p : YPort (s.capData z)}
    (hp : s.capChoice z v = some (.bridgeY p)) : p ∈ s.bridgeYPorts z :=
  List.mem_filterMap.mpr ⟨.bridgeY p, s.capChoice_mem z v hp, rfl⟩

/-- Exactly once-mapped reference material, or direct final YZ material. -/
theorem capChoice_finalRect_mem (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) :
    r ∈ (s.capPlate z).profile.rectangles := by
  cases p with
  | ordinary p =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact GlobalCaps.ordinaryRect_mem_finalProfile (s.capData z)
      (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z) (s.ordinaryPort_mem_of_choice z v hp) hq
  | rootZ p =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact GlobalCaps.keyRect_mem_finalProfile (s.capData z)
      (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z) (s.rootZPort_mem_of_choice z v hp) hq
  | rootY p =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact GlobalCaps.rootYRect_mem_finalProfile (s.capData z)
      (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z) (s.rootYPort_mem_of_choice z v hp) hq
  | bridgeX p =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact GlobalCaps.bridgeXRect_mem_finalProfile (s.capData z)
      (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z) (s.bridgeXPort_mem_of_choice z v hp) hq
  | bridgeY p =>
    exact GlobalCaps.bridgeYRect_mem_finalProfile (s.capData z)
      (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z) (s.bridgeYPort_mem_of_choice z v hp) hr

theorem capChoice_box_mem (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) :
    r.extrude .z (frame.rectangle z).support s.h s.hpos.le ∈ (s.capPlate z).boxes :=
  List.mem_map.mpr ⟨r, s.capChoice_finalRect_mem z v hp hr, rfl⟩

theorem capChoice_rect_subset (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) :
    r.closed ⊆ (s.capPlate z).profile.carrier :=
  rect_subset_profile (s.capChoice_finalRect_mem z v hp hr)

#print axioms capChoice_finalRect_mem
#print axioms capChoice_box_mem
#print axioms capChoice_rect_subset

end GlobalLayout
end GlueGeom
end Conj1
