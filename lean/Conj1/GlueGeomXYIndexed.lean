import Mathlib
import Conj1.GlueGeomCapIndexed
import Conj1.GlueGeomXYMacro
import Conj1.BlockGeomStretch

/-!
# Actual graph-selected low XY macros

Band and slot orders are independent finite combinatorial choices. The later
GateWord adapter must choose them compatibly with the boundary word. All
coordinates, support matching, positive gaps and finite port lists here are
explicit. Using card V slots avoids taking a positive cardinal of an empty
normal class. A macro is included in the final host list only when it has an
actual X neighbour; the empty macro is not silently added to an isolated class.
-/

namespace Conj1
namespace GlueGeom

open BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

structure XYLayout (s : GlobalLayout frame) where
  band : V ≃ Fin (Fintype.card V)
  slot : V → (V ≃ Fin (Fintype.card V))

namespace XYLayout

variable {s : GlobalLayout frame} (t : XYLayout s)

def bandData (y : V) : XYBandData where
  L := globalCut frame
  A := globalSupportMax frame
  B := xyBandBase (globalSupportMin frame) (Fintype.card V) (Fintype.card V) (t.band y)
  h := s.h
  p := Fintype.card V
  ppos := Fintype.card_pos
  hpos := s.hpos
  hsmall := s.hsmall
  left_room := by dsimp [globalCut]; linarith [globalSupportMin_le_max frame]

def port (y x : V) : XYMacro.Port (t.bandData y) where
  placement := {
    a := (frame.rectangle x).support
    index := t.slot y x
    a_bound := le_globalSupportMax frame x
    arm_room := by dsimp [bandData, globalCut]; linarith [globalSupportMin_le frame x]
    xFirst := by
      classical
      exact decide (s.orderData.order.idxOf x < s.orderData.order.idxOf y) }
  role := by
    classical
    exact if frame.graph.IsBridge s(x,y) then .bridge
      else if y ∈ s.orderData.roots.selected then .rootY else .ordinary

def ports (y : V) : List (XYMacro.Port (t.bandData y)) := by
  classical
  exact s.labels.filterMap (fun x =>
    if (frame.rectangle x).normal = .x ∧ frame.graph.Adj x y then some (t.port y x) else none)

theorem mem_ports (y : V) (p : XYMacro.Port (t.bandData y)) :
    p ∈ t.ports y ↔ ∃ x, (frame.rectangle x).normal = .x ∧
      frame.graph.Adj x y ∧ t.port y x = p := by
  classical
  constructor
  · intro hp
    obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp hp
    by_cases he : (frame.rectangle x).normal = .x ∧ frame.graph.Adj x y
    · have hxp : t.port y x = p := by simpa [he] using hx
      exact ⟨x, he.1, he.2, hxp⟩
    · simp [he] at hx
  · rintro ⟨x, hx, he, rfl⟩
    exact List.mem_filterMap.mpr ⟨x, s.mem_labels x, by simp [hx, he]⟩

theorem port_mem (y x : V) (hx : (frame.rectangle x).normal = .x)
    (he : frame.graph.Adj x y) : t.port y x ∈ t.ports y :=
  (t.mem_ports y _).mpr ⟨x, hx, he, rfl⟩

def hasMacro (_t : XYLayout s) (y : V) : Prop :=
  ∃ x, (frame.rectangle x).normal = .x ∧ frame.graph.Adj x y

def referenceProfile (y : V) : Profile := XYMacro.profile (t.bandData y) (t.ports y)

def finalProfile (y : V) : Profile :=
  stretchProfile (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) (t.referenceProfile y)

def finalGate (y : V) : Rect :=
  mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall])) (t.bandData y).gate

def plate (y : V) : Plate where
  normal := .y
  support := (frame.rectangle y).support
  halfThickness := s.h
  thickness_pos := s.hpos
  profile := t.finalProfile y

@[simp] theorem plate_normal (y : V) : (t.plate y).normal = .y := rfl
@[simp] theorem plate_support (y : V) : (t.plate y).support = (frame.rectangle y).support := rfl
@[simp] theorem plate_thickness (y : V) : (t.plate y).halfThickness = s.h := rfl

theorem finalProfile_rectangles (y : V) :
    (t.finalProfile y).rectangles =
      ([(t.bandData y).spine, (t.bandData y).collar] ++
        (t.ports y).flatMap (fun p => p.profile.rectangles)).map
          (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
            (by linarith [globalScale_gt_one frame s.hpos s.hsmall]))) := by
  simp only [finalProfile, referenceProfile, stretchProfile, mapProfile_rectangles,
    XYMacro.profile_rectangles]

theorem final_rect_bounds (y : V) {r : Rect} (hr : r ∈ (t.finalProfile y).rectangles) :
    r.hi 0 ≤ globalSupportMax frame + 6*s.h ∧
      (t.bandData y).B+7 ≤ r.lo 1 ∧ r.hi 1 ≤ (t.bandData y).B+10*Fintype.card V+2 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
  obtain ⟨_, hxu, hzl, hzu⟩ := XYMacro.profile_bounds (t.bandData y) (t.ports y) hq
  refine ⟨?_, ?_, ?_⟩
  · change leftStretch (globalCut frame) (globalScale frame s.h) (q.hi 0) ≤ _
    exact (leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le).trans hxu
  · exact hzl
  · exact hzu

theorem band_below_all_caps (y z : V) :
    (t.bandData y).B+10*Fintype.card V+2 < (frame.rectangle z).support-1000 := by
  have hb := xyBandBase_below_caps (globalSupportMin frame)
    (Fintype.card V) (Fintype.card V) (t.band y)
  change xyBandBase (globalSupportMin frame) (Fintype.card V) (Fintype.card V) (t.band y) +
    10*Fintype.card V+2 < _
  linarith [globalSupportMin_le frame z]

theorem band_separated {y z : V} (hyz : t.band y < t.band z) :
    (t.bandData y).B+10*Fintype.card V+2 < (t.bandData z).B+7 :=
  xyBandBase_separated (globalSupportMin frame)
    (Fintype.card V) (Fintype.card V) (t.band y) (t.band z) hyz

end XYLayout

#print axioms XYLayout.bandData
#print axioms XYLayout.plate
#print axioms XYLayout.final_rect_bounds
#print axioms XYLayout.band_below_all_caps

end
end GlueGeom
end Conj1
