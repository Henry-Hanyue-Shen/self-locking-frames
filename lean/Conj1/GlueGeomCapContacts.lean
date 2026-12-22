import Mathlib
import Conj1.GlueGeomCapsIndexedMembership
import Conj1.GlueGeomCapHostsEmbed
import Conj1.BlockGeomCapContacts

/-!
# Positive faces of the actual global cap ports

The ordinary cases consume B's proved face witnesses. Every source rectangle
is retained in the one complete cap, and the complete host patch is retained
in the one complete original. Phi transports the actual positive-area face.
Absence of extra contacts and full-plate freedom are separate obligations.
-/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

namespace CapContacts

theorem ordinary_face (d : Data) (c : ℝ) (p : OrdinaryPort d) :
    FaceContact (ordinaryPlate d [p] c) ((CapHosts.ordinary d c p).plate d.hpos) := by
  have hcap (q : OrdinaryPort d) (a : Rect) (ha : a ∈ q.rectangles) :
      a.extrude .z c d.h d.hpos.le ∈ (ordinaryPlate d [q] c).boxes := by
    apply List.mem_map.mpr
    refine ⟨a, ?_, rfl⟩
    simp [ordinaryPlate, ordinaryProfile_rectangles, ordinaryRectangles, ha]
  have hhost (k : OrdinaryHostKind) (r : ℝ) (i : Fin 6) :
      ordinaryHostRect k r c d.h d.hpos d.hsmall i ∈
        (ordinaryHostProfile k r c d.h d.hpos d.hsmall).rectangles := by
    rw [ordinaryHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  cases p with
  | xEarlier p =>
    apply CapAssembly.Local.xEarly_face d p c
    · exact hcap (.xEarlier p) _ (by simp [OrdinaryPort.rectangles, xEarly])
    · exact List.mem_map.mpr ⟨_, hhost .xBeforeZ p.eta 0, rfl⟩
  | zEarlierX p =>
    apply CapAssembly.Local.zEarlyX_face d p c
    · exact hcap (.zEarlierX p) _ (by simp [OrdinaryPort.rectangles, zEarlyX])
    · exact List.mem_map.mpr ⟨_, hhost .zBeforeX p.eta 0, rfl⟩
  | yEarlier p =>
    apply CapAssembly.Local.yEarly_face d p c
    · exact hcap (.yEarlier p) _ (by simp [OrdinaryPort.rectangles, yEarly])
    · exact List.mem_map.mpr ⟨_, hhost .yBeforeZ p.xi 1, rfl⟩
  | zEarlierY p =>
    apply CapAssembly.Local.zEarlyY_face d p c
    · exact hcap (.zEarlierY p) _ (by simp [OrdinaryPort.rectangles, zEarlyY])
    · exact List.mem_map.mpr ⟨_, hhost .zBeforeY p.xi 0, rfl⟩

end CapContacts

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

namespace GlobalLayout

theorem ordinarySource_embeds (z : V) (p : OrdinaryPort (s.capData z))
    (hp : p ∈ s.ordinaryPorts z) :
    BoxesEmbed (stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (ordinaryPlate (s.capData z) [p] (frame.rectangle z).support)) (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
    (p := stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (ordinaryPlate (s.capData z) [p] (frame.rectangle z).support))
    (q := s.capPlate z) rfl rfl rfl
  intro a ha
  change a ∈ ((ordinaryProfile (s.capData z) [p]).rectangles.map
    (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])))) at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hb' : b = core (s.capData z) ∨ b ∈ p.rectangles := by
    simpa [ordinaryProfile_rectangles, ordinaryRectangles] using hb
  rcases hb' with rfl | hb'
  · exact GlobalCaps.mappedCore_mem_finalProfile (s.capData z) (s.ordinaryPorts z)
      (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z)
  · exact GlobalCaps.ordinaryRect_mem_finalProfile (s.capData z) (s.ordinaryPorts z)
      (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z) hp hb'

theorem ordinaryPatch_face (z v : V) (p : OrdinaryPort (s.capData z))
    (hp : s.capChoice z v = some (.ordinary p)) :
    FaceContact (s.capPlate z) ((s.capHostPatch z v (.ordinary p)).plate s.hpos) := by
  have hm : p ∈ s.ordinaryPorts z := by
    apply List.mem_filterMap.mpr
    exact ⟨.ordinary p, s.capChoice_mem z v hp, rfl⟩
  let cap := ordinaryPlate (s.capData z) [p] (frame.rectangle z).support
  let host := (CapHosts.ordinary (s.capData z) (frame.rectangle z).support p).plate s.hpos
  have hcap : InStretchRegion (globalCut frame) cap := by
    intro hn
    change Axis.z = Axis.x at hn
    cases hn
  have hhost : InStretchRegion (globalCut frame) host := by
    intro hn
    have hs : host.support = (frame.rectangle v).support := by
      have hd := (s.capChoice_host_data z v hp).2
      cases p <;> simpa [host, CapHosts.ordinary, GlobalLayout.CapPort.hostSupport] using hd
    change globalCut frame ≤ host.support-s.h
    rw [hs]
    dsimp [globalCut]
    linarith [globalSupportMin_le frame v, s.hsmall]
  have hf := (stretchPlate_faceContact_iff (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) cap host hcap hhost).mpr
      (CapContacts.ordinary_face (s.capData z) (frame.rectangle z).support p)
  apply faceContact_of_embeds (s.ordinarySource_embeds z p hm)
  · exact fun _ hb => hb
  · simpa only [GlobalLayout.capHostPatch, CapHosts.Patch.stretchY_plate] using hf

end GlobalLayout

namespace XYLayout.RoutedCores

variable {s} {t : XYLayout s} (r : t.RoutedCores)

theorem ordinary_cap_edge_face (z v : V) (hz : (frame.rectangle z).normal = .z)
    (p : OrdinaryPort (s.capData z)) (hp : s.capChoice z v = some (.ordinary p)) :
    FaceContact (r.originalPlate z) (r.originalPlate v) :=
  r.capHostPatch_contact z v hz hp (s.ordinaryPatch_face z v p hp)

end XYLayout.RoutedCores

#print axioms CapContacts.ordinary_face
#print axioms GlobalLayout.ordinarySource_embeds
#print axioms XYLayout.RoutedCores.ordinary_cap_edge_face

end
end GlueGeom
end Conj1
