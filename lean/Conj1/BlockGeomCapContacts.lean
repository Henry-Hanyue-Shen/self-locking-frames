import Mathlib
import Conj1.BlockGeomCapAssembly
import Conj1.GlueGeomMaterial
import Conj1.BlockGeomHostPorts
import Conj1.GadgetsCore

/-!
# Strict non-touching of the actual caps

This conclusion is about the complete closed solids, including every core,
arm and retained edge port. No distinctness of support coordinates is used.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

namespace Local

/-- Six actual closed-box witnesses. Only their actual list membership is
supplied; positive tangent widths and equal face heights are proved here. -/
theorem xEarly_face {p q : Plate} (d : Caps.Data) (port : Caps.XPort d) (c : ℝ)
    (hcap : (Caps.xEarlyRight d port).extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : (ordinaryHostRect .xBeforeZ port.eta c d.h d.hpos d.hsmall 0).extrude
      .x port.a d.h d.hpos.le ∈ q.boxes) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply Gadgets.faceContact_of_boxes hhost hcap .x
  · norm_num [Caps.xEarlyRight, ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [Caps.xEarlyRight, ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith [d.hpos]

theorem zEarlyX_face {p q : Plate} (d : Caps.Data) (port : Caps.XPort d) (c : ℝ)
    (hcap : (Caps.zEarlyXShoulder d port).extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : (ordinaryHostRect .zBeforeX port.eta c d.h d.hpos d.hsmall 0).extrude
      .x port.a d.h d.hpos.le ∈ q.boxes) : FaceContact p q := by
  apply Gadgets.faceContact_of_boxes hcap hhost .x
  · norm_num [Caps.zEarlyXShoulder, ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [Caps.zEarlyXShoulder, ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith [d.hpos]

theorem yEarly_face {p q : Plate} (d : Caps.Data) (port : Caps.YPort d) (c : ℝ)
    (hcap : (Caps.yEarlyBar d port).extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : (ordinaryHostRect .yBeforeZ port.xi c d.h d.hpos d.hsmall 1).extrude
      .y port.b d.h d.hpos.le ∈ q.boxes) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply Gadgets.faceContact_of_boxes hhost hcap .x
  · norm_num [Caps.yEarlyBar, ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [Caps.yEarlyBar, ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith [d.hpos]

theorem zEarlyY_face {p q : Plate} (d : Caps.Data) (port : Caps.YPort d) (c : ℝ)
    (hcap : (Caps.zEarlyYHigh d port).extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : (ordinaryHostRect .zBeforeY port.xi c d.h d.hpos d.hsmall 0).extrude
      .y port.b d.h d.hpos.le ∈ q.boxes) : FaceContact p q := by
  apply faceContact_symm.mpr
  apply Gadgets.faceContact_of_boxes hhost hcap .y
  · norm_num [Caps.zEarlyYHigh, ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [Caps.zEarlyYHigh, ordinaryHostRect, ordinaryHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith [d.hpos]

theorem keyX_face {p q : Plate} (d : Caps.Data) (port : Caps.XPort d) (c : ℝ)
    (hcap : (Caps.keyXLeft d port).extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : (keyHostRect port.eta c d.h d.hpos d.hsmall 1).extrude
      .x port.a d.h d.hpos.le ∈ q.boxes) : FaceContact p q := by
  apply Gadgets.faceContact_of_boxes hcap hhost .x
  · norm_num [Caps.keyXLeft, keyHostRect, keyHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [Caps.keyXLeft, keyHostRect, keyHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith [d.hpos]

theorem keyY_face {p q : Plate} (d : Caps.Data) (port : Caps.YPort d) (c : ℝ)
    (hcap : (Caps.keyYLow d port).extrude .z c d.h d.hpos.le ∈ p.boxes)
    (hhost : (keyHostRect port.xi c d.h d.hpos d.hsmall 1).extrude
      .y port.b d.h d.hpos.le ∈ q.boxes) : FaceContact p q := by
  apply Gadgets.faceContact_of_boxes hcap hhost .y
  · norm_num [Caps.keyYLow, keyHostRect, keyHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> try { exact (ha rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [Caps.keyYLow, keyHostRect, keyHostCoordinates, rectangle, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith [d.hpos]

end Local

/-- The single real X-host box used by the selected cap's contact witness. -/
noncomputable def Setup.xContactBox (s : Setup frame) (z v : V)
    (hv : (frame.rectangle v).normal = .x) : Box :=
  (if z = s.key then
    keyHostRect (s.xPort z v hv).eta (frame.rectangle z).support s.h s.hpos s.hsmall 1
  else ordinaryHostRect (if s.rank v < s.rank z then .xBeforeZ else .zBeforeX)
    (s.xPort z v hv).eta (frame.rectangle z).support s.h s.hpos s.hsmall 0).extrude
      .x (frame.rectangle v).support s.h s.hpos.le

noncomputable def Setup.yContactBox (s : Setup frame) (z v : V)
    (hv : (frame.rectangle v).normal = .y) : Box :=
  (if z = s.key then
    keyHostRect (s.yPort z v hv).xi (frame.rectangle z).support s.h s.hpos s.hsmall 1
  else if s.rank v < s.rank z then
    ordinaryHostRect .yBeforeZ (s.yPort z v hv).xi (frame.rectangle z).support
      s.h s.hpos s.hsmall 1
  else ordinaryHostRect .zBeforeY (s.yPort z v hv).xi (frame.rectangle z).support
      s.h s.hpos s.hsmall 0).extrude .y (frame.rectangle v).support s.h s.hpos.le

/-- A real XZ edge has a positive-area face in the complete cap whenever the
explicit corresponding local host box is retained by the host assembly. -/
theorem Setup.xz_face_of_host_box (s : Setup frame) (z v : V)
    (hv : (frame.rectangle v).normal = .x)
    (ha : frame.graph.Adj z v) (q : Plate)
    (hhost : s.xContactBox z v hv ∈ q.boxes) : FaceContact (s.plate z) q := by
  classical
  by_cases hk : z = s.key
  · subst z
    have hm : Caps.keyXLeft (s.data s.key) (s.xPort s.key v hv) ∈
        (s.profile s.key).rectangles := by
      apply s.key_choice_rect_mem v
        (p := Caps.KeyPort.xHost (s.xPort s.key v hv))
      · simp [Setup.keyChoice, ha, hv]
      · simp [Caps.KeyPort.rectangles, Caps.keyX]
    apply Local.keyX_face (s.data s.key) (s.xPort s.key v hv)
      (frame.rectangle s.key).support
    · exact s.extrude_mem_boxes s.key hm
    · simpa [Setup.xContactBox] using hhost
  · by_cases hrank : s.rank v < s.rank z
    ·
      have hm : Caps.xEarlyRight (s.data z) (s.xPort z v hv) ∈
          (s.profile z).rectangles := by
        apply s.ordinary_choice_rect_mem z v hk
          (p := Caps.OrdinaryPort.xEarlier (s.xPort z v hv))
        · simp [Setup.ordinaryChoice, ha, hv, hrank]
        · simp [Caps.OrdinaryPort.rectangles, Caps.xEarly]
      apply Local.xEarly_face (s.data z) (s.xPort z v hv)
        (frame.rectangle z).support
      · exact s.extrude_mem_boxes z hm
      · simpa [Setup.xContactBox, hk, hrank] using hhost
    ·
      have hm : Caps.zEarlyXShoulder (s.data z) (s.xPort z v hv) ∈
          (s.profile z).rectangles := by
        apply s.ordinary_choice_rect_mem z v hk
          (p := Caps.OrdinaryPort.zEarlierX (s.xPort z v hv))
        · simp [Setup.ordinaryChoice, ha, hv, hrank]
        · simp [Caps.OrdinaryPort.rectangles, Caps.zEarlyX]
      apply Local.zEarlyX_face (s.data z) (s.xPort z v hv)
        (frame.rectangle z).support
      · exact s.extrude_mem_boxes z hm
      · simpa [Setup.xContactBox, hk, hrank] using hhost

/-- A real YZ edge has a positive-area face in the complete cap whenever the
explicit corresponding local host box is retained by the host assembly. -/
theorem Setup.yz_face_of_host_box (s : Setup frame) (z v : V)
    (hv : (frame.rectangle v).normal = .y)
    (ha : frame.graph.Adj z v) (q : Plate)
    (hhost : s.yContactBox z v hv ∈ q.boxes) : FaceContact (s.plate z) q := by
  classical
  by_cases hk : z = s.key
  · subst z
    have hm : Caps.keyYLow (s.data s.key) (s.yPort s.key v hv) ∈
        (s.profile s.key).rectangles := by
      apply s.key_choice_rect_mem v
        (p := Caps.KeyPort.yHost (s.yPort s.key v hv))
      · simp [Setup.keyChoice, ha, hv]
      · simp [Caps.KeyPort.rectangles, Caps.keyY]
    apply Local.keyY_face (s.data s.key) (s.yPort s.key v hv)
      (frame.rectangle s.key).support
    · exact s.extrude_mem_boxes s.key hm
    · simpa [Setup.yContactBox] using hhost
  · by_cases hrank : s.rank v < s.rank z
    ·
      have hm : Caps.yEarlyBar (s.data z) (s.yPort z v hv) ∈
          (s.profile z).rectangles := by
        apply s.ordinary_choice_rect_mem z v hk
          (p := Caps.OrdinaryPort.yEarlier (s.yPort z v hv))
        · simp [Setup.ordinaryChoice, ha, hv, hrank]
        · simp [Caps.OrdinaryPort.rectangles, Caps.yEarly]
      apply Local.yEarly_face (s.data z) (s.yPort z v hv)
        (frame.rectangle z).support
      · exact s.extrude_mem_boxes z hm
      · simpa [Setup.yContactBox, hk, hrank] using hhost
    ·
      have hm : Caps.zEarlyYHigh (s.data z) (s.yPort z v hv) ∈
          (s.profile z).rectangles := by
        apply s.ordinary_choice_rect_mem z v hk
          (p := Caps.OrdinaryPort.zEarlierY (s.yPort z v hv))
        · simp [Setup.ordinaryChoice, ha, hv, hrank]
        · simp [Caps.OrdinaryPort.rectangles, Caps.zEarlyY]
      apply Local.zEarlyY_face (s.data z) (s.yPort z v hv)
        (frame.rectangle z).support
      · exact s.extrude_mem_boxes z hm
      · simpa [Setup.yContactBox, hk, hrank] using hhost

theorem Setup.caps_not_touching (s : Setup frame) {z w : V} (hzw : z ≠ w) :
    ¬ Touching (s.plate z) (s.plate w) := by
  rintro ⟨x, hx, hy⟩
  have hp := ((GlueGeom.mem_solid_iff (s.plate z) x).mp hx).2.2
  have hq := ((GlueGeom.mem_solid_iff (s.plate w) x).mp hy).2.2
  exact Set.disjoint_left.mp (s.profile_disjoint hzw) hp hq

/-- For actual Z-normal inputs, strict cap noncontact also gives the required
same-class nonedge statement in the original frame. -/
theorem Setup.z_caps_nonedge (s : Setup frame) {z w : V}
    (hz : (frame.rectangle z).normal = .z) (hw : (frame.rectangle w).normal = .z)
    (hzw : z ≠ w) :
    ¬ frame.graph.Adj z w ∧ ¬ Touching (s.plate z) (s.plate w) := by
  refine ⟨?_, s.caps_not_touching hzw⟩
  intro ha
  exact ((frame.adjacency z w).mp ha).1 (hz.trans hw.symm)

#print axioms Setup.caps_not_touching
#print axioms Setup.z_caps_nonedge
#print axioms Setup.xz_face_of_host_box
#print axioms Setup.yz_face_of_host_box

end CapAssembly
end BlockGeom
end Conj1
