import Mathlib
import Conj1.GlueStaticWCore
import Conj1.BlockTwoNormalCycleMaterial

/-! The literal ordinary negative-X sender and its six-piece X receiver.
The long connector is retained. Only the sender's central horizontal bar
can lie to the right of a-h; the receiver has an open slot at that height.
These are constituent-interior statements, allowing boundary contact. -/

namespace Conj1.GlueStaticW

open GlueGeom BlockGeom
open BlockTwoNormalCycle.Profiles

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

theorem ordinary_y_port_open_height (y x : V)
    (hrole : (t.port y x).role = .ordinary)
    (hfirst : (t.port y x).placement.xFirst = false) {p : PlanePoint}
    (hp : p ∈ openMaterial (t.port y x).profile.rectangles)
    (hleft : (frame.rectangle x).support-s.h < p 0) :
    (t.port y x).placement.height-s.h < p 1 ∧
      p 1 < (t.port y x).placement.height+s.h := by
  obtain ⟨q, hq, hp⟩ := hp
  have hq' : q ∈ (xyYSenderProfile (t.bandData y).L (frame.rectangle x).support
      (t.port y x).placement.height s.h s.hpos s.hsmall
      (t.port y x).placement.arm_room).rectangles := by
    simpa only [XYMacro.Port.profile, hrole, XYBandPort.profile, hfirst,
      Bool.false_eq_true, if_false] using hq
  rw [xyYSenderProfile_rectangles] at hq'
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq'
  have hp0 := (rect_mem_interior _ _).mp hp 0
  have hp1 := (rect_mem_interior _ _).mp hp 1
  fin_cases i <;>
    norm_num [xyYSenderRect, xyYSenderCoordinates, BlockGeom.rectangle] at hp0 hp1 ⊢ <;>
    (repeat' constructor) <;> linarith [s.hsmall]

theorem ordinary_y_host_open_exclusion (y x : V)
    (hrole : (t.port y x).role = .ordinary)
    (hfirst : (t.port y x).placement.xFirst = false) {p : PlanePoint}
    (hp : p ∈ openMaterial (t.xHostPatch y x).profile.rectangles)
    (hy : (frame.rectangle y).support-s.h < p 0 ∧
      p 0 < (frame.rectangle y).support+s.h)
    (hz : (t.port y x).placement.height-s.h < p 1 ∧
      p 1 < (t.port y x).placement.height+s.h) : False := by
  obtain ⟨q, hq, hp⟩ := hp
  simp only [XYLayout.xHostPatch, hrole, XYHosts.ordinary, hfirst,
    Bool.false_eq_true, if_false, ordinaryHostProfile_rectangles] at hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
  have hp0 := (rect_mem_interior _ _).mp hp 0
  have hp1 := (rect_mem_interior _ _).mp hp 1
  fin_cases i <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, BlockGeom.rectangle] at hp0 hp1 <;>
    linarith [hy.1, hy.2, hz.1, hz.2, s.hsmall]

#print axioms ordinary_y_port_open_height
#print axioms ordinary_y_host_open_exclusion

end
end Conj1.GlueStaticW
