import Mathlib
import Conj1.BlockGeomHosts
import Conj1.BlockGeomCapContacts

/-!
# Positive face contacts in the actual complete block plates

Each witness is a retained rectangle of the graph-selected material list.
Neither whole-plate freedom nor absence of extra contacts is assumed here.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

theorem patch_extrude_mem_fullHost {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (normal : Axis) (support : ℝ) (route : Profile) (patches : List (HostPatch h))
    (hgate : ∀ p ∈ patches, p.gate.closed ⊆ route.carrier)
    {p : HostPatch h} (hp : p ∈ patches) {r : Rect}
    (hr : r ∈ (p.profile hh hs).rectangles) :
    r.extrude normal support h hh.le ∈
      (fullHostPlate hh hs normal support route patches hgate).boxes := by
  apply (fullHostPlate_mem_boxes hh hs normal support route patches hgate _).mpr
  exact ⟨r, Or.inr ⟨p, hp, hr⟩, rfl⟩

theorem xy_xFirst_face {p q : Plate} (L a b z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (hgap : L+1 < a)
    (hp : (xyXSenderRect b z h hh hs 0).extrude .x a h hh.le ∈ p.boxes)
    (hq : (xyYReceiverRect L a z h hh hs hgap 0).extrude .y b h hh.le ∈ q.boxes) :
    FaceContact p q := by
  apply faceContact_symm.mpr
  apply Gadgets.faceContact_of_boxes hq hp .x
  · norm_num [xyXSenderRect, xyXSenderCoordinates, xyYReceiverRect,
      xyYReceiverCoordinates, rectangle, Rect.extrude, Axis.tangent] <;> ring
  · intro d hd
    cases d <;> try { exact (hd rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [xyXSenderRect, xyXSenderCoordinates, xyYReceiverRect,
          xyYReceiverCoordinates, rectangle, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith

theorem xy_yFirst_face {p q : Plate} (L a b z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (hgap : L+1 < a)
    (hp : (ordinaryHostRect .zBeforeX b z h hh hs 0).extrude .x a h hh.le ∈ p.boxes)
    (hq : (xyYSenderRect L a z h hh hs hgap 0).extrude .y b h hh.le ∈ q.boxes) :
    FaceContact p q := by
  apply Gadgets.faceContact_of_boxes hp hq .y
  · norm_num [ordinaryHostRect, ordinaryHostCoordinates, xyYSenderRect,
      xyYSenderCoordinates, rectangle, Rect.extrude, Axis.tangent] <;> ring
  · intro d hd
    cases d <;> try { exact (hd rfl).elim }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [ordinaryHostRect, ordinaryHostCoordinates, xyYSenderRect,
          xyYSenderCoordinates, rectangle, Rect.extrude, Axis.tangent] <;>
        (repeat' constructor) <;> linarith

namespace CapAssembly

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem Setup.xContactBox_mem (s : Setup frame) (z x : V)
    (hx : (frame.rectangle x).normal = .x) (hz : (frame.rectangle z).normal = .z)
    (ha : frame.graph.Adj z x) (route : Profile)
    (hgate : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier) :
    s.xContactBox z x hx ∈ (s.xPlate x hx route hgate).boxes := by
  classical
  by_cases hk : z = s.key
  · subst z
    have hp : s.xRootPatch x hx ∈ s.xPatches x hx := by simp [Setup.xPatches]
    have hr : keyHostRect (s.xPort s.key x hx).eta (frame.rectangle s.key).support
        s.h s.hpos s.hsmall 1 ∈ ((s.xRootPatch x hx).profile s.hpos s.hsmall).rectangles := by
      simp only [Setup.xRootPatch, ha, decide_true, HostPatch.profile, keyHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨1, rfl⟩
    simpa [Setup.xContactBox, Setup.xPlate] using
      patch_extrude_mem_fullHost s.hpos s.hsmall .x (frame.rectangle x).support
        route (s.xPatches x hx) hgate hp hr
  · let p : HostPatch s.h := .cap
      (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX)
      (s.xPort z x hx).eta (frame.rectangle z).support
    have hp : p ∈ s.xPatches x hx := by
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      apply List.mem_filterMap.mpr
      exact ⟨z, s.mem_labels z, by simp [Setup.xCapChoice, ha.symm, hz, hk, p]⟩
    have hr : ordinaryHostRect
        (if s.rank x < s.rank z then .xBeforeZ else .zBeforeX)
        (s.xPort z x hx).eta (frame.rectangle z).support s.h s.hpos s.hsmall 0 ∈
        (p.profile s.hpos s.hsmall).rectangles := by
      simp only [p, HostPatch.profile, ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩
    simpa [Setup.xContactBox, hk, Setup.xPlate] using
      patch_extrude_mem_fullHost s.hpos s.hsmall .x (frame.rectangle x).support
        route (s.xPatches x hx) hgate hp hr

theorem Setup.yContactBox_mem (s : Setup frame) (z y : V)
    (hy : (frame.rectangle y).normal = .y) (hz : (frame.rectangle z).normal = .z)
    (ha : frame.graph.Adj z y) (route : Profile)
    (hgate : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier) :
    s.yContactBox z y hy ∈ (s.yPlate y hy route hgate).boxes := by
  classical
  by_cases hk : z = s.key
  · subst z
    have hp : s.yRootPatch y hy ∈ s.yPatches y hy := by simp [Setup.yPatches]
    have hr : keyHostRect (s.yPort s.key y hy).xi (frame.rectangle s.key).support
        s.h s.hpos s.hsmall 1 ∈ ((s.yRootPatch y hy).profile s.hpos s.hsmall).rectangles := by
      simp only [Setup.yRootPatch, ha, decide_true, HostPatch.profile, keyHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨1, rfl⟩
    simpa [Setup.yContactBox, Setup.yPlate] using
      patch_extrude_mem_fullHost s.hpos s.hsmall .y (frame.rectangle y).support
        route (s.yPatches y hy) hgate hp hr
  · let p : HostPatch s.h := .cap
      (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
      (s.yPort z y hy).xi (frame.rectangle z).support
    have hp : p ∈ s.yPatches y hy := by
      apply List.mem_cons_of_mem
      apply List.mem_append_left
      apply List.mem_filterMap.mpr
      exact ⟨z, s.mem_labels z, by simp [Setup.yCapChoice, ha.symm, hz, hk, p]⟩
    let i : Fin 6 := if s.rank y < s.rank z then 1 else 0
    have hr : ordinaryHostRect
        (if s.rank y < s.rank z then .yBeforeZ else .zBeforeY)
        (s.yPort z y hy).xi (frame.rectangle z).support s.h s.hpos s.hsmall i ∈
        (p.profile s.hpos s.hsmall).rectangles := by
      simp only [p, HostPatch.profile, ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨i, rfl⟩
    have hm := patch_extrude_mem_fullHost s.hpos s.hsmall .y (frame.rectangle y).support
      route (s.yPatches y hy) hgate hp hr
    by_cases ho : s.rank y < s.rank z <;>
      simpa [Setup.yContactBox, hk, ho, i, Setup.yPlate] using hm

theorem Setup.xz_face (s : Setup frame) (z x : V)
    (hx : (frame.rectangle x).normal = .x) (hz : (frame.rectangle z).normal = .z)
    (ha : frame.graph.Adj z x) (route : Profile)
    (hgate : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier) :
    FaceContact (s.plate z) (s.xPlate x hx route hgate) :=
  s.xz_face_of_host_box z x hx ha _ (s.xContactBox_mem z x hx hz ha route hgate)

theorem Setup.yz_face (s : Setup frame) (z y : V)
    (hy : (frame.rectangle y).normal = .y) (hz : (frame.rectangle z).normal = .z)
    (ha : frame.graph.Adj z y) (route : Profile)
    (hgate : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier) :
    FaceContact (s.plate z) (s.yPlate y hy route hgate) :=
  s.yz_face_of_host_box z y hy ha _ (s.yContactBox_mem z y hy hz ha route hgate)

theorem Setup.xXY_patch_mem (s : Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (ha : frame.graph.Adj x y) :
    HostPatch.xyX (decide (s.rank x < s.rank y)) (frame.rectangle y).support
      (s.xyHeight x y) ∈ s.xPatches x hx := by
  classical
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  exact List.mem_filterMap.mpr
    ⟨y, s.mem_labels y, by simp [Setup.xXYChoice, ha, hy]⟩

theorem Setup.yXYPort_mem (s : Setup frame) (y x : V)
    (hx : (frame.rectangle x).normal = .x) (ha : frame.graph.Adj x y) :
    s.yXYPort y x hx ∈ s.yXYPorts y := by
  classical
  exact List.mem_filterMap.mpr
    ⟨x, s.mem_labels x, by simp [Setup.yXYChoice, ha.symm, hx]⟩

theorem Setup.yXY_extrude_mem (s : Setup frame) (y x : V)
    (hy : (frame.rectangle y).normal = .y) (hx : (frame.rectangle x).normal = .x)
    (ha : frame.graph.Adj x y) (route : Profile)
    (hgate : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    {r : Rect} (hr : r ∈ (s.yXYPort y x hx).profile.rectangles) :
    r.extrude .y (frame.rectangle y).support s.h s.hpos.le ∈
      (s.yPlate y hy route hgate).boxes := by
  classical
  have he := s.yXYPort_mem y x hx ha
  have hne : s.yXYPorts y ≠ [] := by
    intro hnil
    simpa [hnil] using he
  let p : HostPatch s.h := .xyMacro (s.yBandData y) rfl (s.yXYPorts y)
  have hp : p ∈ s.yPatches y hy := by
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    simp [Setup.yMacroPatches, hne, p]
  have hrp : r ∈ (p.profile s.hpos s.hsmall).rectangles := by
    change r ∈ (xyYMacroProfile (s.yBandData y) (s.yXYPorts y)).rectangles
    rw [xyYMacroProfile_rectangles]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    exact ⟨(s.yXYPort y x hx).profile, List.mem_map.mpr ⟨_, he, rfl⟩, hr⟩
  exact patch_extrude_mem_fullHost s.hpos s.hsmall .y (frame.rectangle y).support
    route (s.yPatches y hy) hgate hp hrp

/-- Every real XY edge has an actual two-dimensional face in both complete
host profiles; the macro's old receiver pieces are retained. -/
theorem Setup.xy_face (s : Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (ha : frame.graph.Adj x y) (rx ry : Profile)
    (gx : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ rx.carrier)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ry.carrier) :
    FaceContact (s.xPlate x hx rx gx) (s.yPlate y hy ry gy) := by
  classical
  have hpatch := s.xXY_patch_mem x y hx hy ha
  have hgap := (s.yXYPort y x hx).arm_room
  by_cases ho : s.rank x < s.rank y
  · apply xy_xFirst_face (s.axisMin .x-2) (frame.rectangle x).support
      (frame.rectangle y).support (s.xyHeight x y) s.h s.hpos s.hsmall hgap
    · apply patch_extrude_mem_fullHost s.hpos s.hsmall .x (frame.rectangle x).support
        rx (s.xPatches x hx) gx hpatch
      simp only [ho, decide_true, HostPatch.profile, xyXSenderProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩
    · apply s.yXY_extrude_mem y x hy hx ha ry gy
      have hfirst : (s.yXYPort y x hx).xFirst = true := by simp [Setup.yXYPort, ho]
      simp only [XYBandPort.profile, hfirst, Bool.true_eq, if_true,
        xyYReceiverProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩
  · apply xy_yFirst_face (s.axisMin .x-2) (frame.rectangle x).support
      (frame.rectangle y).support (s.xyHeight x y) s.h s.hpos s.hsmall hgap
    · apply patch_extrude_mem_fullHost s.hpos s.hsmall .x (frame.rectangle x).support
        rx (s.xPatches x hx) gx hpatch
      simp only [ho, decide_false, HostPatch.profile, ordinaryHostProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩
    · apply s.yXY_extrude_mem y x hy hx ha ry gy
      have hfirst : (s.yXYPort y x hx).xFirst = false := by simp [Setup.yXYPort, ho]
      simp only [XYBandPort.profile, hfirst, Bool.false_eq_true, if_false,
        xyYSenderProfile_rectangles]
      exact List.mem_ofFn.mpr ⟨0, rfl⟩

end CapAssembly

#print axioms CapAssembly.Setup.xz_face
#print axioms CapAssembly.Setup.yz_face
#print axioms CapAssembly.Setup.xy_face

end
end BlockGeom
end Conj1
