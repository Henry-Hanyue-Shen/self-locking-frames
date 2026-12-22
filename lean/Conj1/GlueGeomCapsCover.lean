import Mathlib
import Conj1.BlockGeomCaps
import Conj1.GadgetsProfilesSlots
import Conj1.GadgetsProfilesRootZY
import Conj1.GlueGeomCover

/-!
# The long root-Z slot arm is covered by its actual split cap material

The source's long rectangle is not claimed to be a target-list member.
Its open box is covered by the strictly overlapping actual arm and bar;
the analogous closed cover transfers the contact patch. No relisting or
additional material is used.
-/

namespace Conj1
namespace GlueGeom
namespace GlobalCaps

open BlockGeom BlockGeom.Caps

noncomputable def slotXReach (d : Data) (p : XPort d) : ℝ := d.rx-d.h-p.a

theorem slotXReach_lt (d : Data) (p : XPort d) : slotXReach d p < -1 := by
  dsimp [slotXReach]
  linarith [p.arm_room, d.hpos]

noncomputable def slotXSource (d : Data) (p : XPort d) (c : ℝ) : Plate :=
  Gadgets.Full.capSlotPlate (Gadgets.xyz p.a p.eta c) d.h d.hpos d.hsmall
    (slotXReach d p) (slotXReach_lt d p)

noncomputable def slotXLong (d : Data) (p : XPort d) : Rect :=
  Gadgets.rawRect p.a p.eta (slotXReach d p) (6*d.h) (21*d.h) (22*d.h)
    (by linarith [slotXReach_lt d p, d.hpos]) (by linarith [d.hpos])

theorem slotXSource_boxes (d : Data) (p : XPort d) (c : ℝ) :
    (slotXSource d p c).boxes =
      [(slotXLong d p).extrude .z c d.h d.hpos.le,
       (keyXLeft d p).extrude .z c d.h d.hpos.le,
       (keyXRight d p).extrude .z c d.h d.hpos.le] := by
  simp only [slotXSource, Plate.boxes, Gadgets.Full.capSlotPlate,
    Gadgets.Full.capSlotProfile_rectangles, Gadgets.Full.capSlotRects,
    List.map_cons, List.map_nil]
  apply congrArg₂ List.cons
  · rfl
  · apply congrArg₂ List.cons
    · apply Gadgets.box_ext <;> funext a <;> cases a <;>
        norm_num [keyXLeft, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz,
          Rect.extrude, Axis.tangent] <;> ring
    · apply congrArg₂ List.cons
      · apply Gadgets.box_ext <;> funext a <;> cases a <;>
          norm_num [keyXRight, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz,
            Rect.extrude, Axis.tangent] <;> ring
      · rfl

theorem keyX_box_mem (d : Data) (p : XPort d) (c : ℝ) {r : Rect}
    (hr : r ∈ keyX d p) :
    r.extrude .z c d.h d.hpos.le ∈ (keyPlate d [.xHost p] c).boxes := by
  have hm : r ∈ (keyPlate d [.xHost p] c).profile.rectangles := by
    simpa [keyPlate, keyRectangles, KeyPort.rectangles] using
      List.mem_cons_of_mem (core d) hr
  exact List.mem_map.mpr ⟨r, hm, rfl⟩

private theorem slotX_split (d : Data) (p : XPort d) (c : ℝ) :
    let a := (slotXLong d p).extrude .z c d.h d.hpos.le
    let b := (keyXArm d p).extrude .z c d.h d.hpos.le
    let e := (keyXBar d p).extrude .z c d.h d.hpos.le
    b.lo .x ≤ a.lo .x ∧ a.hi .x ≤ e.hi .x ∧ e.lo .x < b.hi .x ∧
      (∀ j, j ≠ .x → b.lo j ≤ a.lo j ∧ a.hi j ≤ b.hi j) ∧
      (∀ j, j ≠ .x → e.lo j ≤ a.lo j ∧ a.hi j ≤ e.hi j) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [slotXLong, slotXReach, keyXArm, rectangle,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent] <;> linarith
  · norm_num [slotXLong, slotXReach, keyXBar, rectangle,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent]
  · norm_num [keyXArm, keyXBar, rectangle, Rect.extrude, Axis.tangent] <;>
      linarith [d.hpos]
  · intro j hj
    cases j <;> simp_all [slotXLong, keyXArm, rectangle,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent]
  · intro j hj
    cases j <;> simp_all [slotXLong, keyXBar, rectangle,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent]

theorem slotXLong_open_cover (d : Data) (p : XPort d) (c : ℝ) :
    ((slotXLong d p).extrude .z c d.h d.hpos.le).openSet ⊆
      ((keyXArm d p).extrude .z c d.h d.hpos.le).openSet ∪
      ((keyXBar d p).extrude .z c d.h d.hpos.le).openSet := by
  obtain ⟨hl, hr, hov, hb, he⟩ := slotX_split d p c
  exact open_box_subset_two _ _ _ .x hl hr hov hb he

theorem slotXLong_closed_cover (d : Data) (p : XPort d) (c : ℝ) :
    ((slotXLong d p).extrude .z c d.h d.hpos.le).closed ⊆
      ((keyXArm d p).extrude .z c d.h d.hpos.le).closed ∪
      ((keyXBar d p).extrude .z c d.h d.hpos.le).closed := by
  obtain ⟨hl, hr, hov, hb, he⟩ := slotX_split d p c
  exact closed_box_subset_two _ _ _ .x hl hr hov.le hb he

/-- The exact open-box hypothesis required to transfer local blockers. -/
theorem slotXSource_openCover (d : Data) (p : XPort d) (c : ℝ) :
    OpenBoxesCover (slotXSource d p c) (keyPlate d [.xHost p] c) := by
  intro a ha x hx
  rw [slotXSource_boxes] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rcases slotXLong_open_cover d p c hx with hx | hx
    · exact ⟨_, keyX_box_mem d p c (r := keyXArm d p) (by simp [keyX]), hx⟩
    · exact ⟨_, keyX_box_mem d p c (r := keyXBar d p) (by simp [keyX]), hx⟩
  · exact ⟨_, keyX_box_mem d p c (r := keyXLeft d p) (by simp [keyX]), hx⟩
  · exact ⟨_, keyX_box_mem d p c (r := keyXRight d p) (by simp [keyX]), hx⟩

/-- Closed-solid inclusion transfers the full face patch with no artificial seam. -/
theorem slotXSource_solid_subset (d : Data) (p : XPort d) (c : ℝ) :
    (slotXSource d p c).solid ⊆ (keyPlate d [.xHost p] c).solid := by
  rintro x ⟨a, ha, hx⟩
  rw [slotXSource_boxes] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rcases slotXLong_closed_cover d p c hx with hx | hx
    · exact ⟨_, keyX_box_mem d p c (r := keyXArm d p) (by simp [keyX]), hx⟩
    · exact ⟨_, keyX_box_mem d p c (r := keyXBar d p) (by simp [keyX]), hx⟩
  · exact ⟨_, keyX_box_mem d p c (r := keyXLeft d p) (by simp [keyX]), hx⟩
  · exact ⟨_, keyX_box_mem d p c (r := keyXRight d p) (by simp [keyX]), hx⟩

noncomputable def slotYReach (d : Data) (p : YPort d) : ℝ := d.ry-d.h-p.b

theorem slotYReach_lt (d : Data) (p : YPort d) : slotYReach d p < -1 := by
  dsimp [slotYReach]
  linarith [p.arm_room, d.hpos]

noncomputable def slotYSource (d : Data) (p : YPort d) (c : ℝ) : Plate :=
  Gadgets.Full.rootZYRootPlate (Gadgets.xyz p.xi p.b c) d.h d.hpos d.hsmall
    (slotYReach d p) (slotYReach_lt d p)

noncomputable def slotYLong (d : Data) (p : YPort d) : Rect :=
  Gadgets.rawRect p.xi p.b (21*d.h) (22*d.h) (slotYReach d p) (6*d.h)
    (by linarith [d.hpos]) (by linarith [slotYReach_lt d p, d.hpos])

theorem slotYSource_boxes (d : Data) (p : YPort d) (c : ℝ) :
    (slotYSource d p c).boxes =
      [(slotYLong d p).extrude .z c d.h d.hpos.le,
       (keyYLow d p).extrude .z c d.h d.hpos.le,
       (keyYHigh d p).extrude .z c d.h d.hpos.le] := by
  simp only [slotYSource, Plate.boxes, Gadgets.Full.rootZYRootPlate,
    Gadgets.Full.rootZYRootProfile_rectangles, Gadgets.Full.rootZYRootRects,
    List.map_cons, List.map_nil]
  apply congrArg₂ List.cons
  · rfl
  · apply congrArg₂ List.cons
    · apply Gadgets.box_ext <;> funext a <;> cases a <;>
        norm_num [keyYLow, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz,
          Rect.extrude, Axis.tangent] <;> ring
    · apply congrArg₂ List.cons
      · apply Gadgets.box_ext <;> funext a <;> cases a <;>
          norm_num [keyYHigh, rectangle, Gadgets.rawRect, Gadgets.uv, Gadgets.xyz,
            Rect.extrude, Axis.tangent] <;> ring
      · rfl

theorem keyY_box_mem (d : Data) (p : YPort d) (c : ℝ) {r : Rect}
    (hr : r ∈ keyY d p) :
    r.extrude .z c d.h d.hpos.le ∈ (keyPlate d [.yHost p] c).boxes := by
  have hm : r ∈ (keyPlate d [.yHost p] c).profile.rectangles := by
    simpa [keyPlate, keyRectangles, KeyPort.rectangles] using
      List.mem_cons_of_mem (core d) hr
  exact List.mem_map.mpr ⟨r, hm, rfl⟩

private theorem slotY_split (d : Data) (p : YPort d) (c : ℝ) :
    let a := (slotYLong d p).extrude .z c d.h d.hpos.le
    let b := (keyYArm d p).extrude .z c d.h d.hpos.le
    let e := (keyYBar d p).extrude .z c d.h d.hpos.le
    b.lo .y ≤ a.lo .y ∧ a.hi .y ≤ e.hi .y ∧ e.lo .y < b.hi .y ∧
      (∀ j, j ≠ .y → b.lo j ≤ a.lo j ∧ a.hi j ≤ b.hi j) ∧
      (∀ j, j ≠ .y → e.lo j ≤ a.lo j ∧ a.hi j ≤ e.hi j) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [slotYLong, slotYReach, keyYArm, rectangle,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent] <;> linarith
  · norm_num [slotYLong, slotYReach, keyYBar, rectangle,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent]
  · norm_num [keyYArm, keyYBar, rectangle, Rect.extrude, Axis.tangent] <;>
      linarith [d.hpos]
  · intro j hj
    cases j <;> simp_all [slotYLong, keyYArm, rectangle,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent]
  · intro j hj
    cases j <;> simp_all [slotYLong, keyYBar, rectangle,
      Gadgets.rawRect, Gadgets.uv, Rect.extrude, Axis.tangent]

theorem slotYLong_open_cover (d : Data) (p : YPort d) (c : ℝ) :
    ((slotYLong d p).extrude .z c d.h d.hpos.le).openSet ⊆
      ((keyYArm d p).extrude .z c d.h d.hpos.le).openSet ∪
      ((keyYBar d p).extrude .z c d.h d.hpos.le).openSet := by
  obtain ⟨hl, hr, hov, hb, he⟩ := slotY_split d p c
  exact open_box_subset_two _ _ _ .y hl hr hov hb he

theorem slotYLong_closed_cover (d : Data) (p : YPort d) (c : ℝ) :
    ((slotYLong d p).extrude .z c d.h d.hpos.le).closed ⊆
      ((keyYArm d p).extrude .z c d.h d.hpos.le).closed ∪
      ((keyYBar d p).extrude .z c d.h d.hpos.le).closed := by
  obtain ⟨hl, hr, hov, hb, he⟩ := slotY_split d p c
  exact closed_box_subset_two _ _ _ .y hl hr hov.le hb he

theorem slotYSource_openCover (d : Data) (p : YPort d) (c : ℝ) :
    OpenBoxesCover (slotYSource d p c) (keyPlate d [.yHost p] c) := by
  intro a ha x hx
  rw [slotYSource_boxes] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rcases slotYLong_open_cover d p c hx with hx | hx
    · exact ⟨_, keyY_box_mem d p c (r := keyYArm d p) (by simp [keyY]), hx⟩
    · exact ⟨_, keyY_box_mem d p c (r := keyYBar d p) (by simp [keyY]), hx⟩
  · exact ⟨_, keyY_box_mem d p c (r := keyYLow d p) (by simp [keyY]), hx⟩
  · exact ⟨_, keyY_box_mem d p c (r := keyYHigh d p) (by simp [keyY]), hx⟩

theorem slotYSource_solid_subset (d : Data) (p : YPort d) (c : ℝ) :
    (slotYSource d p c).solid ⊆ (keyPlate d [.yHost p] c).solid := by
  rintro x ⟨a, ha, hx⟩
  rw [slotYSource_boxes] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · rcases slotYLong_closed_cover d p c hx with hx | hx
    · exact ⟨_, keyY_box_mem d p c (r := keyYArm d p) (by simp [keyY]), hx⟩
    · exact ⟨_, keyY_box_mem d p c (r := keyYBar d p) (by simp [keyY]), hx⟩
  · exact ⟨_, keyY_box_mem d p c (r := keyYLow d p) (by simp [keyY]), hx⟩
  · exact ⟨_, keyY_box_mem d p c (r := keyYHigh d p) (by simp [keyY]), hx⟩

#print axioms slotXSource_openCover
#print axioms slotXSource_solid_subset
#print axioms slotYSource_openCover
#print axioms slotYSource_solid_subset

end GlobalCaps
end GlueGeom
end Conj1
