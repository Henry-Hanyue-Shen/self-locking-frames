import Mathlib
import Conj1.GlueMotionRealizeLocal
import Conj1.GlueGeomCapHostsIndexed

/-! Exhaustive private-window classification of U's actual graph-selected
cap-side host material. Every old frame and every ordinary bridge return
is retained; YZ final-coordinate pieces are not stretched a second time. -/
namespace Conj1
namespace GlueMotion
open GlueGeom BlockGeom BlockGeom.Caps

noncomputable section

def actualPortSlot {d : Data} : GlobalLayout.CapPort d → ℝ
  | .ordinary (.xEarlier p) | .ordinary (.zEarlierX p) | .rootZ (.xHost p) |
      .bridgeX p => p.eta
  | .ordinary (.yEarlier p) | .ordinary (.zEarlierY p) | .rootZ (.yHost p) |
      .bridgeY p => p.xi
  | .rootY p => p.port.xi

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem actual_choice_slot (z v : V) {p : GlobalLayout.CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) :
    actualPortSlot p = globalPrivateSlot frame (s.depth z).val (s.index v) := by
  classical
  unfold GlobalLayout.capChoice at hp
  split_ifs at hp <;>
    simp_all [actualPortSlot, GlobalLayout.xPort, GlobalLayout.yPort,
      globalXPort, globalYPort] <;> cases hp <;> rfl

def actualHostWindow (normal : Axis) (L lam : ℝ) (r : Rect) (slot c : ℝ) : Prop :=
  match normal with
  | .x => HostRectWindow r slot c
  | .y => MappedHostRectWindow L lam r slot c
  | .z => False

/-- No geometric envelope is a premise: this exhausts the actual patch's
rectangle list for every cap menu and every permanent-frame choice. -/
theorem actual_cap_patch_window (z v : V) (p : GlobalLayout.CapPort (s.capData z))
    {r : Rect} (hr : r ∈ (s.capHostPatch z v p).profile.rectangles) :
    actualHostWindow p.hostNormal (globalCut frame) (globalScale frame s.h)
      r (actualPortSlot p) (frame.rectangle z).support := by
  have hlam : 0 < globalScale frame s.h :=
    lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)
  cases p with
  | ordinary p =>
    cases p with
    | xEarlier p =>
      exact actual_ordinary_host_window (s.capData z) .xBeforeZ p.eta
        (frame.rectangle z).support hr
    | zEarlierX p =>
      exact actual_ordinary_host_window (s.capData z) .zBeforeX p.eta
        (frame.rectangle z).support hr
    | yEarlier p =>
      exact stretched_profile_window _ _ hlam _ p.xi (frame.rectangle z).support
        (fun r hr => actual_ordinary_host_window (s.capData z) .yBeforeZ p.xi
          (frame.rectangle z).support hr) hr
    | zEarlierY p =>
      exact stretched_profile_window _ _ hlam _ p.xi (frame.rectangle z).support
        (fun r hr => actual_ordinary_host_window (s.capData z) .zBeforeY p.xi
          (frame.rectangle z).support hr) hr
  | rootZ p =>
    cases p with
    | xHost p =>
      exact (actual_rootZ_X_host_window (s.capData z) (frame.rectangle z).support
        p (s.rootZHostFramed z v) hr).1
    | yHost p =>
      exact stretched_profile_window _ _ hlam _ p.xi (frame.rectangle z).support
        (fun r hr => (actual_rootZ_Y_host_window (s.capData z)
          (frame.rectangle z).support p (s.rootZHostFramed z v) hr).1) hr
  | rootY p =>
      exact stretched_profile_window _ _ hlam _ p.port.xi (frame.rectangle z).support
        (fun r hr => actual_rootY_source_window (s.capData z)
          (frame.rectangle z).support p.port hr) hr
  | bridgeX p =>
      exact actual_bridgeX_host_window (s.capData z) (frame.rectangle z).support p hr
  | bridgeY p =>
      exact actual_bridgeY_host_window _ _ (globalScale_gt_one frame s.hpos s.hsmall)
        (s.capData z) (frame.rectangle z).support p (s.every_yPort_left_of_cut z p) hr

theorem actual_selected_cap_patch_window (z v : V)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z v = some p)
    {r : Rect} (hr : r ∈ (s.capHostPatch z v p).profile.rectangles) :
    actualHostWindow (frame.rectangle v).normal (globalCut frame) (globalScale frame s.h)
      r (globalPrivateSlot frame (s.depth z).val (s.index v)) (frame.rectangle z).support := by
  have hw := actual_cap_patch_window s z v p hr
  rw [(s.capChoice_host_data z v hp).1, actual_choice_slot s z v hp] at hw
  exact hw

/-- Exact classification of ALL cap-host rectangles, independent of the
current remainder. The route is the only additional branch of capHostProfile. -/
theorem actual_cap_host_list_window (v : V) (q : CapHosts.Patch s.h)
    (hq : q ∈ s.capHostPatches v) {r : Rect} (hr : r ∈ q.profile.rectangles) :
    ∃ z, (frame.rectangle z).normal = .z ∧
      actualHostWindow (frame.rectangle v).normal (globalCut frame) (globalScale frame s.h)
        r (globalPrivateSlot frame (s.depth z).val (s.index v)) (frame.rectangle z).support := by
  obtain ⟨z, hz, p, hp, rfl⟩ := (s.mem_capHostPatches v q).mp hq
  exact ⟨z, hz, actual_selected_cap_patch_window s z v hp hr⟩

#print axioms actual_choice_slot
#print axioms actual_cap_patch_window
#print axioms actual_cap_host_list_window
end
end GlueMotion
end Conj1
