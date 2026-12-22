import Mathlib
import Conj1.GlueGeomCapContacts

/-! Positive faces for both root normals, retaining the actual optional
frames. The unframed contact uses the original slot pieces only. -/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

namespace CapContacts

theorem rootZ_face (d : Data) (c : ℝ) (framed : Bool) (p : KeyPort d) :
    FaceContact (BlockGeom.Caps.keyPlate d [p] c)
      ((CapHosts.rootZ d c framed p).plate d.hpos) := by
  have hcap (q : KeyPort d) (a : Rect) (ha : a ∈ q.rectangles) :
      a.extrude .z c d.h d.hpos.le ∈ (BlockGeom.Caps.keyPlate d [q] c).boxes := by
    apply List.mem_map.mpr
    refine ⟨a, ?_, rfl⟩
    simp [BlockGeom.Caps.keyPlate, keyProfile_rectangles, keyRectangles, ha]
  have hplain (r : ℝ) : keyHostRect r c d.h d.hpos d.hsmall 1 ∈
      (keyHostProfile r c d.h d.hpos d.hsmall).rectangles := by
    rw [keyHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨1, rfl⟩
  cases p with
  | xHost p =>
    apply CapAssembly.Local.keyX_face d p c
    · exact hcap (.xHost p) _ (by simp [KeyPort.rectangles, keyX])
    · apply List.mem_map.mpr
      refine ⟨keyHostRect p.eta c d.h d.hpos d.hsmall 1, ?_, rfl⟩
      cases framed
      · exact hplain p.eta
      · simp [CapHosts.Patch.plate, CapHosts.rootZ, Gadgets.Full.stdHostProfile_rectangles,
          Gadgets.Full.stdHostRects, keyHostRect, keyHostCoordinates,
          rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz]
  | yHost p =>
    apply CapAssembly.Local.keyY_face d p c
    · exact hcap (.yHost p) _ (by simp [KeyPort.rectangles, keyY])
    · apply List.mem_map.mpr
      refine ⟨keyHostRect p.xi c d.h d.hpos d.hsmall 1, ?_, rfl⟩
      cases framed
      · exact hplain p.xi
      · simp [CapHosts.Patch.plate, CapHosts.rootZ, Gadgets.Full.rootZYHostProfile_rectangles,
          Gadgets.Full.rootZYHostRects, keyHostRect, keyHostCoordinates,
          rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz]

def rootYReceiverPlate (d : Data) (p : YPort d) (framed : Bool) (c : ℝ) : Plate :=
  plateFromProfile .z c d.h d.hpos (GlobalCaps.rootYProfile d p framed)

def rootYSenderBar (d : Data) (p : YPort d) (c : ℝ) : Rect :=
  Gadgets.rawRect p.xi c (21*d.h) (22*d.h) (-3*d.h) (6*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])

theorem rootY_face (d : Data) (c : ℝ) (framed : Bool) (p : YPort d) :
    FaceContact (rootYReceiverPlate d p framed c) ((CapHosts.rootY d c p).plate d.hpos) := by
  have hc : GlobalCaps.rootYLeft d p ∈ (GlobalCaps.rootYProfile d p framed).rectangles := by
    cases framed <;>
      simp [GlobalCaps.rootYProfile_rectangles, GlobalCaps.hostRects,
        GlobalCaps.plainHostRects, GlobalCaps.framedHostRects,
        Gadgets.Full.rootYZHostRects, GlobalCaps.rootYLeft, Gadgets.xyz]
  have hs : rootYSenderBar d p c ∈ (CapHosts.rootY d c p).profile.rectangles := by
    simp [CapHosts.rootY, Gadgets.Full.rootYZRootProfile_rectangles,
      Gadgets.Full.rootYZRootRects, rootYSenderBar, Gadgets.xyz]
  apply Gadgets.faceContact_of_boxes
    (p := rootYReceiverPlate d p framed c) (q := (CapHosts.rootY d c p).plate d.hpos)
    (b := (GlobalCaps.rootYLeft d p).extrude .z c d.h d.hpos.le)
    (c := (rootYSenderBar d p c).extrude .y p.b d.h d.hpos.le)
    (List.mem_map.mpr ⟨_, hc, rfl⟩) (List.mem_map.mpr ⟨_, hs, rfl⟩) .x
  · norm_num [GlobalCaps.rootYLeft, rootYSenderBar, Gadgets.rawRect, Gadgets.uv,
      Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [GlobalCaps.rootYLeft, rootYSenderBar, Gadgets.rawRect, Gadgets.uv,
          Rect.extrude, Axis.tangent] <;> (repeat' constructor) <;> linarith [d.hpos]

end CapContacts

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

namespace GlobalLayout

theorem rootZSource_embeds (z : V) (p : KeyPort (s.capData z))
    (hp : p ∈ s.rootZPorts z) :
    BoxesEmbed (stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (BlockGeom.Caps.keyPlate (s.capData z) [p] (frame.rectangle z).support)) (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
    (p := stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (BlockGeom.Caps.keyPlate (s.capData z) [p] (frame.rectangle z).support))
    (q := s.capPlate z) rfl rfl rfl
  intro a ha
  change a ∈ ((keyProfile (s.capData z) [p]).rectangles.map
    (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])))) at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have hb' : b = core (s.capData z) ∨ b ∈ p.rectangles := by
    simpa [keyProfile_rectangles, keyRectangles] using hb
  rcases hb' with rfl | hb'
  · exact GlobalCaps.mappedCore_mem_finalProfile (s.capData z) (s.ordinaryPorts z)
      (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z)
  · exact GlobalCaps.keyRect_mem_finalProfile (s.capData z) (s.ordinaryPorts z)
      (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
      (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
      (s.bridgeYPorts z) hp hb'

theorem rootZPatch_face (z v : V) (p : KeyPort (s.capData z))
    (hp : s.capChoice z v = some (.rootZ p)) :
    FaceContact (s.capPlate z) ((s.capHostPatch z v (.rootZ p)).plate s.hpos) := by
  have hm : p ∈ s.rootZPorts z := by
    apply List.mem_filterMap.mpr
    exact ⟨.rootZ p, s.capChoice_mem z v hp, rfl⟩
  let cap := BlockGeom.Caps.keyPlate (s.capData z) [p] (frame.rectangle z).support
  let host := (CapHosts.rootZ (s.capData z) (frame.rectangle z).support
    (s.rootZHostFramed z v) p).plate s.hpos
  have hcap : InStretchRegion (globalCut frame) cap := by
    intro hn
    change Axis.z = Axis.x at hn
    cases hn
  have hhost : InStretchRegion (globalCut frame) host := by
    intro hn
    have hs : host.support = (frame.rectangle v).support := by
      have hd := (s.capChoice_host_data z v hp).2
      cases p <;> simpa [host, CapHosts.rootZ, GlobalLayout.CapPort.hostSupport] using hd
    change globalCut frame ≤ host.support-s.h
    rw [hs]
    dsimp [globalCut]
    linarith [globalSupportMin_le frame v, s.hsmall]
  have hf := (stretchPlate_faceContact_iff (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) cap host hcap hhost).mpr
      (CapContacts.rootZ_face (s.capData z) (frame.rectangle z).support (s.rootZHostFramed z v) p)
  apply faceContact_of_embeds (s.rootZSource_embeds z p hm)
  · exact fun _ hb => hb
  · simpa only [GlobalLayout.capHostPatch, CapHosts.Patch.stretchY_plate] using hf

theorem rootYSource_embeds (z : V) (p : GlobalCaps.RootYPort (s.capData z))
    (hp : p ∈ s.rootYPorts z) :
    BoxesEmbed (stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (CapContacts.rootYReceiverPlate (s.capData z) p.port p.framed (frame.rectangle z).support))
      (s.capPlate z) := by
  apply boxesEmbed_of_rectangles
    (p := stretchPlate (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])
      (CapContacts.rootYReceiverPlate (s.capData z) p.port p.framed (frame.rectangle z).support))
    (q := s.capPlate z) rfl rfl rfl
  intro a ha
  change a ∈ ((GlobalCaps.rootYProfile (s.capData z) p.port p.framed).rectangles.map
    (mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
      (by linarith [globalScale_gt_one frame s.hpos s.hsmall])))) at ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  rw [GlobalCaps.rootYProfile_rectangles] at hb
  exact GlobalCaps.rootYRect_mem_finalProfile (s.capData z) (s.ordinaryPorts z)
    (s.rootZPorts z) (s.rootYPorts z) (s.bridgeXPorts z)
    (globalCut frame) (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
    (s.bridgeYPorts z) hp hb

theorem rootYPatch_face (z v : V) (p : GlobalCaps.RootYPort (s.capData z))
    (hp : s.capChoice z v = some (.rootY p)) :
    FaceContact (s.capPlate z) ((s.capHostPatch z v (.rootY p)).plate s.hpos) := by
  have hm : p ∈ s.rootYPorts z := by
    apply List.mem_filterMap.mpr
    exact ⟨.rootY p, s.capChoice_mem z v hp, rfl⟩
  let cap := CapContacts.rootYReceiverPlate (s.capData z) p.port p.framed (frame.rectangle z).support
  let host := (CapHosts.rootY (s.capData z) (frame.rectangle z).support p.port).plate s.hpos
  have hcap : InStretchRegion (globalCut frame) cap := by
    intro hn
    change Axis.z = Axis.x at hn
    cases hn
  have hhost : InStretchRegion (globalCut frame) host := by
    intro hn
    change Axis.y = Axis.x at hn
    cases hn
  have hf := (stretchPlate_faceContact_iff (globalCut frame) (globalScale frame s.h)
    (by linarith [globalScale_gt_one frame s.hpos s.hsmall]) cap host hcap hhost).mpr
      (CapContacts.rootY_face (s.capData z) (frame.rectangle z).support p.framed p.port)
  apply faceContact_of_embeds (s.rootYSource_embeds z p hm)
  · exact fun _ hb => hb
  · simpa only [GlobalLayout.capHostPatch, CapHosts.Patch.stretchY_plate] using hf

end GlobalLayout

namespace XYLayout.RoutedCores

variable {s} {t : XYLayout s} (r : t.RoutedCores)

theorem rootZ_cap_edge_face (z v : V) (hz : (frame.rectangle z).normal = .z)
    (p : KeyPort (s.capData z)) (hp : s.capChoice z v = some (.rootZ p)) :
    FaceContact (r.originalPlate z) (r.originalPlate v) :=
  r.capHostPatch_contact z v hz hp (s.rootZPatch_face z v p hp)

theorem rootY_cap_edge_face (z v : V) (hz : (frame.rectangle z).normal = .z)
    (p : GlobalCaps.RootYPort (s.capData z)) (hp : s.capChoice z v = some (.rootY p)) :
    FaceContact (r.originalPlate z) (r.originalPlate v) :=
  r.capHostPatch_contact z v hz hp (s.rootYPatch_face z v p hp)

end XYLayout.RoutedCores

#print axioms CapContacts.rootZ_face
#print axioms CapContacts.rootY_face
#print axioms GlobalLayout.rootZPatch_face
#print axioms GlobalLayout.rootYPatch_face

end
end GlueGeom
end Conj1
