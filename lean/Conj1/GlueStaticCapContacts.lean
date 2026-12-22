import Mathlib
import Conj1.GlueStaticCapPorts
import Conj1.GlueGeomCapsIndexedMembership
import Conj1.GlueGeomCapHostsEmbed

/-! Positive contacts on the SAME actual graph-selected final originals.
All cap menus, permanent frames and earlier-neighbour ports are retained. -/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps StaticCapPorts

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

namespace GlobalLayout

variable (s : GlobalLayout frame)

private theorem reference_host_region (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) (q : CapHosts.Patch s.h)
    (hq : q.support = p.hostSupport) :
    InStretchRegion (globalCut frame) (q.plate s.hpos) := by
  intro _
  change globalCut frame ≤ q.support - s.h
  rw [hq, (s.capChoice_host_data z v hp).2]
  exact globalCut_before_original frame v s.hsmall

private theorem mapped_capRect_embeds (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) (a : Rect)
    (ha : mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) a ∈
      p.finalRectangles (globalCut frame) (globalScale frame s.h)
        (globalScale_gt_one frame s.hpos s.hsmall)) :
    BoxesEmbed
      (stretchPlate (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
        (capRectPlate (s.capData z) (frame.rectangle z).support a)) (s.capPlate z) := by
  intro b hb
  rw [stretchPlate_boxes _ _ _ _ (by intro hx; cases hx), capRectPlate_boxes] at hb
  simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
  subst b
  rw [mapBox_extrude_yz _ _ _ _ .z (by decide)]
  exact s.capChoice_box_mem z v hp ha

private theorem mapped_cap_face (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) (a : Rect) (q : CapHosts.Patch s.h)
    (ha : mapRect (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) a ∈
      p.finalRectangles (globalCut frame) (globalScale frame s.h)
        (globalScale_gt_one frame s.hpos s.hsmall))
    (hq : q.support = p.hostSupport)
    (heq : s.capHostPatch z v p = q.stretchY (globalCut frame) (globalScale frame s.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)))
    (hc : FaceContact (capRectPlate (s.capData z) (frame.rectangle z).support a)
      (q.plate s.hpos)) :
    FaceContact (s.capPlate z) ((s.capHostPatch z v p).plate s.hpos) := by
  rw [heq, CapHosts.Patch.stretchY_plate]
  apply faceContact_of_embeds (s.mapped_capRect_embeds z v hp a ha) (fun _ hb => hb)
  exact (stretchPlate_faceContact_iff _ _ _ _ _
    (by intro hx; cases hx) (s.reference_host_region z v hp q hq)).mpr hc

/-- Every actual selected cap port meets its actual complete host patch in a
positive-area face. This has no route, collision or local-contact premise. -/
theorem capChoice_face (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) :
    FaceContact (s.capPlate z) ((s.capHostPatch z v p).plate s.hpos) := by
  cases p with
  | ordinary p =>
    apply s.mapped_cap_face z v hp (ordinaryContactRect (s.capData z) p)
      (CapHosts.ordinary (s.capData z) (frame.rectangle z).support p)
    · exact List.mem_map.mpr ⟨_, ordinaryContactRect_mem (s.capData z) p, rfl⟩
    · cases p <;> rfl
    · rfl
    · exact ordinary_face _ _ p
  | rootZ p =>
    apply s.mapped_cap_face z v hp (rootZContactRect (s.capData z) p)
      (CapHosts.rootZ (s.capData z) (frame.rectangle z).support (s.rootZHostFramed z v) p)
    · exact List.mem_map.mpr ⟨_, rootZContactRect_mem (s.capData z) p, rfl⟩
    · cases p <;> rfl
    · rfl
    · exact rootZ_face _ _ _ p
  | rootY p =>
    apply s.mapped_cap_face z v hp (GlobalCaps.rootYLeft (s.capData z) p.port)
      (CapHosts.rootY (s.capData z) (frame.rectangle z).support p.port)
    · apply List.mem_map.mpr
      exact ⟨_, List.mem_cons_of_mem _ (rootYContactRect_mem _ p.port p.framed), rfl⟩
    · rfl
    · rfl
    · exact rootY_face _ _ p.port
  | bridgeX p =>
    apply s.mapped_cap_face z v hp (xEarlyRight (s.capData z) p)
      (CapHosts.bridgeX (s.capData z) (frame.rectangle z).support p)
    · exact List.mem_map.mpr ⟨_, bridgeXContactRect_mem _ p, rfl⟩
    · rfl
    · rfl
    · exact bridgeX_face _ _ p
  | bridgeY p =>
    have hemb : BoxesEmbed
        (capRectPlate (s.capData z) (frame.rectangle z).support
          (bridgeYContactRect (globalCut frame) (globalScale frame s.h)
            (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z) p))
        (s.capPlate z) := by
      intro b hb
      rw [capRectPlate_boxes] at hb
      obtain rfl := List.mem_singleton.mp hb
      exact s.capChoice_box_mem z v hp (bridgeYContactRect_mem _ _ _ _ p)
    exact faceContact_of_embeds hemb (fun _ hb => hb) (bridgeY_face _ _ _ _ _ p)

end GlobalLayout

namespace XYLayout.RoutedCores

variable {s : GlobalLayout frame} {t : XYLayout s} (r : t.RoutedCores)

theorem cap_edge_face (z v : V) (hz : (frame.rectangle z).normal = .z)
    (he : frame.graph.Adj z v) : FaceContact (r.originalPlate z) (r.originalPlate v) := by
  have hpresent := (s.capChoice_present z v hz).mpr he
  cases hp : s.capChoice z v with
  | none => simp [hp] at hpresent
  | some p => exact r.capHostPatch_contact z v hz hp (s.capChoice_face z v hp)

theorem edge_face_of_cap_endpoint (u v : V) (he : frame.graph.Adj u v)
    (hz : (frame.rectangle u).normal = .z ∨ (frame.rectangle v).normal = .z) :
    FaceContact (r.originalPlate u) (r.originalPlate v) := by
  rcases hz with hu | hv
  · exact r.cap_edge_face u v hu he
  · exact faceContact_symm.mpr (r.cap_edge_face v u hv he.symm)

end XYLayout.RoutedCores

#print axioms GlobalLayout.capChoice_face
#print axioms XYLayout.RoutedCores.cap_edge_face
#print axioms XYLayout.RoutedCores.edge_face_of_cap_endpoint

end
end GlueGeom
end Conj1
