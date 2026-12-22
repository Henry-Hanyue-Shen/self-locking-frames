import Mathlib
import Conj1.GlueGeomCapHostsContacts
import Conj1.GlueGeomCapHostsIndexed
import Conj1.GlueGeomCapsIndexedMembership
import Conj1.GlueGeomContacts

/-! Positive faces of the actual graph-selected bridge upgrades. The cap
retains the complete bridge source, and the host uses its actual profile. -/

namespace Conj1
namespace GlueGeom
namespace GlobalLayout

open BlockGeom BlockGeom.Caps

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem bridgeXSource_embeds (z v : V) (p : XPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeX p)) :
    BoxesEmbed (stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (CapHosts.xzCapPlate (s.capData z) (frame.rectangle z).support p)) (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
  · rfl
  · rfl
  · rfl
  · intro a ha
    exact s.capChoice_finalRect_mem z v hp ha

theorem bridgeYSource_embeds (z v : V) (p : YPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeY p)) :
    BoxesEmbed (CapHosts.yzCapPlate (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z)
      (frame.rectangle z).support p) (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
  · rfl
  · rfl
  · rfl
  · intro a ha
    exact s.capChoice_finalRect_mem z v hp ha

theorem bridgeXPatch_face (z v : V) (p : XPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeX p)) :
    FaceContact (s.capPlate z) ((s.capHostPatch z v (.bridgeX p)).plate s.hpos) := by
  have hs : p.a = (frame.rectangle v).support := by
    simpa only [CapPort.hostSupport] using (s.capChoice_host_data z v hp).2
  have hcut : globalCut frame ≤ p.a-(s.capData z).h := by
    rw [hs]
    exact globalCut_before_original frame v s.hsmall
  have hf := CapHosts.xz_bridge_face_stretched (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
    (s.capData z) (frame.rectangle z).support p hcut
  exact faceContact_of_embeds (s.bridgeXSource_embeds z v p hp) (fun _ hb => hb) hf

theorem bridgeYPatch_face (z v : V) (p : YPort (s.capData z))
    (hp : s.capChoice z v = some (.bridgeY p)) :
    FaceContact (s.capPlate z) ((s.capHostPatch z v (.bridgeY p)).plate s.hpos) := by
  have hf := CapHosts.yz_bridge_face (globalCut frame) (globalScale frame s.h)
    (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) (frame.rectangle z).support p
  exact faceContact_of_embeds (s.bridgeYSource_embeds z v p hp) (fun _ hb => hb) hf

#print axioms bridgeXPatch_face
#print axioms bridgeYPatch_face

end
end GlobalLayout
end GlueGeom
end Conj1
