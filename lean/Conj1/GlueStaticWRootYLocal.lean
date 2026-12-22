import Mathlib
import Conj1.GlueGeomXYHosts
import Conj1.GlueGeomRouteWindows
import Conj1.BlockTwoNormalCycleMaterial

/-!
# The actual root-Y slot and its complete X host

The strict inequalities concern interiors of constituent rectangles. In
particular, the initial positive face at y = b-h remains present. Both the
five-piece plain receiver and all ten rectangles of the framed receiver
are retained.
-/

namespace Conj1.GlueStaticW

open GlueGeom BlockGeom
open BlockTwoNormalCycle.Profiles

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

theorem rootY_port_open_height (y x : V)
    (hrole : (t.port y x).role = .rootY) {p : PlanePoint}
    (hp : p ∈ openMaterial (t.port y x).profile.rectangles)
    (hslab : (frame.rectangle x).support-s.h < p 0 ∧
      p 0 < (frame.rectangle x).support+s.h) :
    (t.port y x).placement.height+21*s.h < p 1 ∧
      p 1 < (t.port y x).placement.height+22*s.h := by
  obtain ⟨a, ha, hp⟩ := hp
  simp only [XYMacro.Port.profile, hrole,
    Gadgets.Full.rootYXRootProfile_rectangles, Gadgets.Full.rootYXRootRects,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  have hp0 := (rect_mem_interior a p).mp hp 0
  have hp1 := (rect_mem_interior a p).mp hp 1
  rcases ha with rfl | rfl | rfl
  · simpa only [Gadgets.rawRect, Gadgets.uv, XYMacro.Port.origin,
      Gadgets.xyz, Matrix.cons_val_one] using hp1
  · norm_num [Gadgets.rawRect, Gadgets.uv, XYMacro.Port.origin,
      Gadgets.xyz, XYLayout.port, XYLayout.bandData] at hp0
    exact (by linarith [hslab.1] : False).elim
  · norm_num [Gadgets.rawRect, Gadgets.uv, XYMacro.Port.origin,
      Gadgets.xyz, XYLayout.port, XYLayout.bandData] at hp0
    exact (by linarith [hslab.2] : False).elim

theorem rootY_gate_left (y x : V)
    (hrole : (t.port y x).role = .rootY) {p : PlanePoint}
    (hp : p ∈ (t.xHostReferenceGate y x).closed) :
    p 0 ≤ (frame.rectangle y).support-99/100 := by
  have hu := (hp 0).2
  change p 0 ≤ (t.xHostReferenceGate y x).hi 0 at hu
  simp only [XYLayout.xHostReferenceGate, hrole, XYHosts.leftGate,
    rectangle, Matrix.cons_val_zero] at hu
  linarith

/-- Every retained host constituent avoids the open forward strip of the
root's actual central slot, including the optional wedge frame. -/
theorem rootY_host_open_exclusion (y x : V)
    (hrole : (t.port y x).role = .rootY) {p : PlanePoint}
    (hp : p ∈ openMaterial (t.xHostPatch y x).profile.rectangles)
    (hy : (frame.rectangle y).support-s.h < p 0)
    (hz : (t.port y x).placement.height+21*s.h < p 1 ∧
      p 1 < (t.port y x).placement.height+22*s.h) : False := by
  classical
  obtain ⟨a, ha, hp⟩ := hp
  have hp0 := (rect_mem_interior a p).mp hp 0
  have hp1 := (rect_mem_interior a p).mp hp 1
  simp only [XYLayout.xHostPatch, hrole, XYHosts.root] at ha
  split_ifs at ha
  · simp only [Gadgets.Full.rootYXHostProfile_rectangles,
      Gadgets.Full.rootYXHostRects, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Gadgets.rawRect, Gadgets.uv, Gadgets.xyz] at hp0 hp1 <;>
      linarith [hz.1, hz.2, s.hpos, s.hsmall]
  · simp only [XYHosts.plainProfile_rectangles, XYHosts.plainRects,
      List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [XYHosts.plainBack, XYHosts.plainBottom, XYHosts.plainTop,
        XYHosts.plainNeck, XYHosts.plainPad, Gadgets.rawRect, Gadgets.uv] at hp0 hp1 <;>
      linarith [hz.1, hz.2, s.hpos, s.hsmall]

#print axioms rootY_port_open_height
#print axioms rootY_gate_left
#print axioms rootY_host_open_exclusion

end
end Conj1.GlueStaticW
