import Mathlib
import Conj1.GlueGeomCapHostsBounds
import Conj1.GlueGeomRouteWindows

/- -/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

namespace GlobalLayout

def CapPort.hostSlot {d : Data} : CapPort d → ℝ
  | .ordinary (.xEarlier p) | .ordinary (.zEarlierX p) | .rootZ (.xHost p) | .bridgeX p => p.eta
  | .ordinary (.yEarlier p) | .ordinary (.zEarlierY p) | .rootZ (.yHost p) | .bridgeY p => p.xi
  | .rootY p => p.port.xi

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem capChoice_hostSlot (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) : p.hostSlot = (s.xPort z v).eta := by
  classical
  unfold capChoice at hp
  split_ifs at hp <;>
    simp_all [CapPort.hostSlot, xPort, yPort, globalXPort, globalYPort]
  all_goals subst p <;>
    simp_all [CapPort.hostSlot, xPort, yPort, globalXPort, globalYPort]

theorem capHostPatch_in_box (z v : V) (p : CapPort (s.capData z)) :
    (s.capHostPatch z v p).profile.carrier ⊆
      (if p.hostNormal = .x then CapHosts.hostBox p.hostSlot (frame.rectangle z).support
       else mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
         (by linarith [globalScale_gt_one frame s.hpos s.hsmall]))
           (CapHosts.hostBox p.hostSlot (frame.rectangle z).support)).closed := by
  cases p with
  | ordinary p =>
    cases p with
    | xEarlier p =>
      exact CapHosts.ordinaryHost_in_box .xBeforeZ p.eta (frame.rectangle z).support
        s.h s.hpos s.hsmall
    | zEarlierX p =>
      exact CapHosts.ordinaryHost_in_box .zBeforeX p.eta (frame.rectangle z).support
        s.h s.hpos s.hsmall
    | yEarlier p =>
      exact CapHosts.stretchProfile_in_map_box _ _ _ _ _ _
        (CapHosts.ordinaryHost_in_box .yBeforeZ p.xi (frame.rectangle z).support
          s.h s.hpos s.hsmall)
    | zEarlierY p =>
      exact CapHosts.stretchProfile_in_map_box _ _ _ _ _ _
        (CapHosts.ordinaryHost_in_box .zBeforeY p.xi (frame.rectangle z).support
          s.h s.hpos s.hsmall)
  | rootZ p =>
    cases p with
    | xHost p =>
      change (if s.rootZHostFramed z v then
        Gadgets.Full.stdHostProfile (Gadgets.xyz p.a p.eta (frame.rectangle z).support)
          s.h s.hpos s.hsmall (-2) (by norm_num)
        else keyHostProfile p.eta (frame.rectangle z).support s.h s.hpos s.hsmall).carrier ⊆
          (CapHosts.hostBox p.eta (frame.rectangle z).support).closed
      cases hf : s.rootZHostFramed z v
      · simpa [hf] using CapHosts.keyHost_in_box p.eta (frame.rectangle z).support
          s.h s.hpos s.hsmall
      · simpa [hf] using CapHosts.stdHost_in_box p.a p.eta (frame.rectangle z).support
          s.h s.hpos s.hsmall (-2) (by norm_num)
    | yHost p =>
      change (stretchProfile (globalCut frame) (globalScale frame s.h)
        (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
        (if s.rootZHostFramed z v then
          Gadgets.Full.rootZYHostProfile (Gadgets.xyz p.xi p.b (frame.rectangle z).support)
            s.h s.hpos s.hsmall (-2) (by norm_num)
          else keyHostProfile p.xi (frame.rectangle z).support s.h s.hpos s.hsmall)).carrier ⊆
        (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
          (by linarith [globalScale_gt_one frame s.hpos s.hsmall]))
            (CapHosts.hostBox p.xi (frame.rectangle z).support)).closed
      apply CapHosts.stretchProfile_in_map_box
      cases hf : s.rootZHostFramed z v
      · simpa [hf] using CapHosts.keyHost_in_box p.xi (frame.rectangle z).support
          s.h s.hpos s.hsmall
      · simpa [hf] using CapHosts.rootZYHost_in_box p.xi p.b (frame.rectangle z).support
          s.h s.hpos s.hsmall (-2) (by norm_num)
  | rootY p =>
    exact CapHosts.stretchProfile_in_map_box _ _ _ _ _ _
      (CapHosts.rootYZRoot_in_box p.port.xi p.port.b (frame.rectangle z).support
        s.h s.hpos s.hsmall (-2) (by norm_num))
  | bridgeX p =>
    exact CapHosts.bridgeXZX_in_box p.a p.eta (frame.rectangle z).support
      s.h s.hpos s.hsmall (-2) (by norm_num)
  | bridgeY p =>
    exact CapHosts.bridgeY_in_map_box _ _ (globalScale_gt_one frame s.hpos s.hsmall)
      (s.capData z) (frame.rectangle z).support p (s.every_yPort_left_of_cut z p)

/-- Actual graph-selected patch inclusion in the exact parent's reference box. -/
theorem capChoice_patch_in_referenceBox (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) :
    (s.capHostPatch z v p).profile.carrier ⊆
      (if (frame.rectangle v).normal = .x then s.capReferenceBox z v
       else mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
         (by linarith [globalScale_gt_one frame s.hpos s.hsmall])) (s.capReferenceBox z v)).closed := by
  simpa only [(s.capChoice_host_data z v hp).1, s.capChoice_hostSlot z v hp,
    CapHosts.hostBox, capReferenceBox] using s.capHostPatch_in_box z v p

theorem capHostPatches_in_referenceBox (v : V) (q : CapHosts.Patch s.h)
    (hq : q ∈ s.capHostPatches v) :
    ∃ z, (frame.rectangle z).normal = .z ∧ frame.graph.Adj z v ∧
      q.profile.carrier ⊆
        (if (frame.rectangle v).normal = .x then s.capReferenceBox z v
         else mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
           (by linarith [globalScale_gt_one frame s.hpos s.hsmall])) (s.capReferenceBox z v)).closed := by
  obtain ⟨z, hz, p, hp, rfl⟩ := (s.mem_capHostPatches v q).mp hq
  refine ⟨z, hz, ?_, s.capChoice_patch_in_referenceBox z v hp⟩
  apply (s.capChoice_present z v hz).mp
  simp [hp]

#print axioms capChoice_patch_in_referenceBox
#print axioms capHostPatches_in_referenceBox

end GlobalLayout
end
end GlueGeom
end Conj1
