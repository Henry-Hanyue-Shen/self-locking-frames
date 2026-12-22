import Mathlib
import Conj1.BlockGeomProfileJoin
import Conj1.BlockGeomLayoutBoxes
import Conj1.GadgetsProfilesRootYX

/-!
# The unframed X receiver of a root-Y XY edge

These are exactly the first five rectangles of J's root-Y X-host template.
The two short lips join the back by positive-length seams. The negative
connector and the left pad overlap existing material with positive area.
No auxiliary seam rectangle is retained in the resulting profile.
-/

namespace Conj1
namespace GlueGeom
namespace XYHosts

open BlockGeom

noncomputable section

def plainBack (b z h : ℝ) (hh : 0 < h) : Rect :=
  Gadgets.rawRect b z (-2*h) (-h) (20*h) (23*h) (by linarith) (by linarith)

def plainBottom (b z h : ℝ) (hh : 0 < h) : Rect :=
  Gadgets.rawRect b z (-h) 0 (20*h) (21*h) (by linarith) (by linarith)

def plainTop (b z h : ℝ) (hh : 0 < h) : Rect :=
  Gadgets.rawRect b z (-h) 0 (22*h) (23*h) (by linarith) (by linarith)

def plainNeck (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Rect :=
  Gadgets.rawRect b z (-1/2) (-h) (20*h) (21*h) (by linarith) (by linarith)

def plainPad (b z : ℝ) : Rect :=
  Gadgets.rawRect b z (-1) (-9/20) (-1/10) (1/5) (by norm_num) (by norm_num)

def plainRects (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : List Rect :=
  [plainBack b z h hh, plainBottom b z h hh, plainTop b z h hh,
   plainNeck b z h hh hs, plainPad b z]

theorem plain_bottom_seam (b z h : ℝ) (hh : 0 < h) :
    RectSeam (plainBack b z h hh) (plainBottom b z h hh) 0 := by
  refine ⟨rfl, ?_⟩
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · norm_num [plainBack, plainBottom, Gadgets.rawRect, Gadgets.uv,
      max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem plain_top_seam (b z h : ℝ) (hh : 0 < h) :
    RectSeam (plainBack b z h hh) (plainTop b z h hh) 0 := by
  refine ⟨rfl, ?_⟩
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · norm_num [plainBack, plainTop, Gadgets.rawRect, Gadgets.uv,
      max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem plain_neck_overlap (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    RectOverlap (plainBack b z h hh) (plainNeck b z h hh hs) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [plainBack, plainNeck, Gadgets.rawRect, Gadgets.uv] <;> linarith

theorem plain_pad_overlap (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    RectOverlap (plainNeck b z h hh hs) (plainPad b z) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [plainNeck, plainPad, Gadgets.rawRect, Gadgets.uv] <;> linarith

theorem plain_chain (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    RectChain (plainRects b z h hh hs) := by
  have hfour : RectChain [plainBack b z h hh, plainBottom b z h hh,
      plainTop b z h hh, plainNeck b z h hh hs] := by
    apply RectChain.four
    · exact Or.inr (Or.inl ⟨0, plain_bottom_seam b z h hh⟩)
    · exact ⟨plainBack b z h hh, by simp,
        Or.inr (Or.inl ⟨0, plain_top_seam b z h hh⟩)⟩
    · exact ⟨plainBack b z h hh, by simp, Or.inl (plain_neck_overlap b z h hh hs)⟩
  simpa [plainRects] using RectChain.append hfour (plainPad b z)
    ⟨plainNeck b z h hh hs, by simp, Or.inl (plain_pad_overlap b z h hh hs)⟩

def plainProfile (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Profile :=
  profileOfChain (plainRects b z h hh hs) (plain_chain b z h hh hs)

@[simp] theorem plainProfile_rectangles (b z h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) :
    (plainProfile b z h hh hs).rectangles = plainRects b z h hh hs :=
  profileOfChain_rectangles _ _

/-- Neither the host normal coordinate nor the remote arm reach changes
these five actual rectangles. -/
theorem plainRects_eq_take (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (a reach : ℝ) (hr : reach < -1) :
    plainRects b z h hh hs =
      (Gadgets.Full.rootYXHostRects (Gadgets.xyz a b z) h hh hs reach hr).take 5 := by
  rfl

theorem plainProfile_rectangles_eq_take (b z h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (a reach : ℝ) (hr : reach < -1) :
    (plainProfile b z h hh hs).rectangles =
      (Gadgets.Full.rootYXHostRects (Gadgets.xyz a b z) h hh hs reach hr).take 5 := by
  rw [plainProfile_rectangles]
  exact plainRects_eq_take b z h hh hs a reach hr

def leftGate (b z : ℝ) : Rect :=
  rectangle (b-1-1/100) (b-1+1/100) (z-1/100) (z+1/100)
    (by linarith) (by linarith)

theorem plainPad_leftGate_overlap (b z : ℝ) :
    RectOverlap (plainPad b z) (leftGate b z) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [plainPad, leftGate, Gadgets.rawRect, Gadgets.uv, rectangle] <;> linarith

theorem plain_attached (b z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    ∃ r ∈ (plainProfile b z h hh hs).rectangles, RectOverlap r (leftGate b z) := by
  refine ⟨plainPad b z, ?_, plainPad_leftGate_overlap b z⟩
  rw [plainProfile_rectangles]
  simp [plainRects]

#print axioms plainProfile
#print axioms plainProfile_rectangles_eq_take
#print axioms plain_attached

end
end XYHosts
end GlueGeom
end Conj1
