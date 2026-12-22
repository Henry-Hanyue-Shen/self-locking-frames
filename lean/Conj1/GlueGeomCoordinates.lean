import Mathlib
import Conj1.Model
import Conj1.BlockGeomCaps

/-!
# Actual global support bounds, cap cores, and private slots

Unlike the single-block width, the round5 width must exceed the ENTIRE
tangential displacement. We choose W=100*(|V|+Delta+1), with the same safe
global displacement Delta in x and y. Min/max are taken over ALL input
supports. They are conservative bounds for each normal class, remain defined
when a class is empty, and make no assumption that supports are distinct.

The depth is an arbitrary natural index: cap depth is independent of the
global deletion order. Distinct depths give a margin exceeding Delta+2.
These are concrete coordinates, not assumed separated envelope data.
-/

namespace Conj1
namespace GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def allSupportValues (frame : EndpointFrame V) : Finset ℝ := by
  classical
  exact Finset.univ.image (fun v => (frame.rectangle v).support)

theorem support_mem_allSupportValues (frame : EndpointFrame V) (v : V) :
    (frame.rectangle v).support ∈ allSupportValues frame := by
  classical
  exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩

theorem allSupportValues_nonempty (frame : EndpointFrame V) : (allSupportValues frame).Nonempty :=
  ⟨_, support_mem_allSupportValues frame (Classical.arbitrary V)⟩

def globalSupportMin (frame : EndpointFrame V) : ℝ :=
  (allSupportValues frame).min' (allSupportValues_nonempty frame)

def globalSupportMax (frame : EndpointFrame V) : ℝ :=
  (allSupportValues frame).max' (allSupportValues_nonempty frame)

theorem globalSupportMin_le (frame : EndpointFrame V) (v : V) :
    globalSupportMin frame ≤ (frame.rectangle v).support :=
  Finset.min'_le _ _ (support_mem_allSupportValues frame v)

theorem le_globalSupportMax (frame : EndpointFrame V) (v : V) :
    (frame.rectangle v).support ≤ globalSupportMax frame :=
  Finset.le_max' _ _ (support_mem_allSupportValues frame v)

theorem globalSupportMin_le_max (frame : EndpointFrame V) :
    globalSupportMin frame ≤ globalSupportMax frame :=
  (globalSupportMin_le frame (Classical.arbitrary V)).trans
    (le_globalSupportMax frame (Classical.arbitrary V))

def globalDelta (frame : EndpointFrame V) : ℝ :=
  globalSupportMax frame - globalSupportMin frame + 1

theorem globalDelta_one_le (frame : EndpointFrame V) : 1 ≤ globalDelta frame := by
  dsimp [globalDelta]
  linarith [globalSupportMin_le_max frame]

theorem globalDelta_pos (frame : EndpointFrame V) : 0 < globalDelta frame := by
  linarith [globalDelta_one_le frame]

def globalCut (frame : EndpointFrame V) : ℝ := globalSupportMin frame - 2

def globalWidth (frame : EndpointFrame V) : ℝ :=
  100 * ((Fintype.card V : ℝ) + globalDelta frame + 1)

theorem globalWidth_large (frame : EndpointFrame V) :
    globalDelta frame + 2 < globalWidth frame ∧
      10 * (Fintype.card V : ℝ) + 1 < globalWidth frame := by
  have hN : (0 : ℝ) ≤ Fintype.card V := by positivity
  have hD := globalDelta_one_le frame
  dsimp [globalWidth]
  constructor <;> linarith

theorem globalWidth_pos (frame : EndpointFrame V) : 0 < globalWidth frame := by
  linarith [(globalWidth_large frame).1, globalDelta_pos frame]

def globalCapOrigin (frame : EndpointFrame V) (depth : ℕ) : ℝ :=
  BlockGeom.capOrigin (globalSupportMin frame) (globalWidth frame) depth

theorem globalCapOrigin_far (frame : EndpointFrame V) (depth : ℕ) :
    globalCapOrigin frame depth + globalWidth frame < globalSupportMin frame - 90 :=
  BlockGeom.capOrigin_far_left (globalWidth_pos frame) (by positivity)

/-- The exact extra margin needed for the full round5 cap paths. -/
theorem globalCapOrigin_gap (frame : EndpointFrame V) {k l : ℕ} (hkl : k < l) :
    globalCapOrigin frame l + globalWidth frame + globalDelta frame + 2 <
      globalCapOrigin frame k := by
  have hindex : (k : ℝ) + 1 ≤ (l : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hkl)
  have hw := globalWidth_pos frame
  have hlarge := (globalWidth_large frame).1
  have hmul := mul_le_mul_of_nonneg_left hindex hw.le
  dsimp [globalCapOrigin, BlockGeom.capOrigin]
  nlinarith

def globalCapData (frame : EndpointFrame V) (depth : ℕ) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) : BlockGeom.Caps.Data where
  u := globalCapOrigin frame depth
  v := globalCapOrigin frame depth
  rx := globalCapOrigin frame depth + globalWidth frame
  ry := globalCapOrigin frame depth + globalWidth frame
  xmax := globalSupportMax frame
  ymax := globalSupportMax frame
  h := h
  core_x := by linarith [globalWidth_pos frame]
  core_y := by linarith [globalWidth_pos frame]
  rx_bound := by linarith [globalCapOrigin_far frame depth, globalSupportMin_le_max frame]
  ry_bound := by linarith [globalCapOrigin_far frame depth, globalSupportMin_le_max frame]
  hpos := hh
  hsmall := hs

def globalPrivateSlot (frame : EndpointFrame V) (depth : ℕ)
    (i : Fin (Fintype.card V)) : ℝ := globalCapOrigin frame depth + 10 * ((i : ℝ) + 1)

theorem globalPrivateSlot_inside (frame : EndpointFrame V) (depth : ℕ)
    (i : Fin (Fintype.card V)) :
    globalCapOrigin frame depth + 1 < globalPrivateSlot frame depth i ∧
      globalPrivateSlot frame depth i + 1 < globalCapOrigin frame depth + globalWidth frame := by
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hi : (i : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr i.isLt)
  dsimp [globalPrivateSlot]
  constructor <;> linarith [(globalWidth_large frame).2]

theorem globalPrivateSlot_separated (frame : EndpointFrame V) (depth : ℕ)
    {i j : Fin (Fintype.card V)} (hij : i < j) :
    globalPrivateSlot frame depth i + 4 < globalPrivateSlot frame depth j := by
  have hi : (i : ℝ) + 1 ≤ (j : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hij)
  dsimp [globalPrivateSlot]
  linarith

/-- Actual X-support and private row, independent of any block decomposition. -/
def globalXPort (frame : EndpointFrame V) (depth : ℕ)
    (i : Fin (Fintype.card V)) (v : V) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    BlockGeom.Caps.XPort (globalCapData frame depth h hh hs) where
  a := (frame.rectangle v).support
  eta := globalPrivateSlot frame depth i
  support_bound := le_globalSupportMax frame v
  arm_room := by
    change globalCapOrigin frame depth + globalWidth frame + 1 < (frame.rectangle v).support
    linarith [globalCapOrigin_far frame depth, globalSupportMin_le frame v]
  row_low := (globalPrivateSlot_inside frame depth i).1
  row_high := (globalPrivateSlot_inside frame depth i).2

/-- Actual Y-support and private column; repeated support values are allowed. -/
def globalYPort (frame : EndpointFrame V) (depth : ℕ)
    (i : Fin (Fintype.card V)) (v : V) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    BlockGeom.Caps.YPort (globalCapData frame depth h hh hs) where
  b := (frame.rectangle v).support
  xi := globalPrivateSlot frame depth i
  support_bound := le_globalSupportMax frame v
  arm_room := by
    change globalCapOrigin frame depth + globalWidth frame + 1 < (frame.rectangle v).support
    linarith [globalCapOrigin_far frame depth, globalSupportMin_le frame v]
  column_low := (globalPrivateSlot_inside frame depth i).1
  column_high := (globalPrivateSlot_inside frame depth i).2

/-- The stretch is selected from the global long displacement AFTER h. -/
def globalScale (frame : EndpointFrame V) (h : ℝ) : ℝ := globalDelta frame / (12*h)

theorem globalScale_gt_one (frame : EndpointFrame V) {h : ℝ}
    (hh : 0 < h) (hs : h < 1/1000) : 1 < globalScale frame h := by
  rw [globalScale, lt_div_iff₀ (by positivity)]
  linarith [globalDelta_one_le frame]

theorem globalScale_times_delta (frame : EndpointFrame V) {h : ℝ} (hh : 0 < h) :
    globalScale frame h * (12*h) = globalDelta frame := by
  unfold globalScale
  exact div_mul_cancel₀ _ (by positivity)

theorem globalCut_before_original (frame : EndpointFrame V) (v : V) {h : ℝ}
    (hs : h < 1/1000) : globalCut frame ≤ (frame.rectangle v).support - h := by
  dsimp [globalCut]
  linarith [globalSupportMin_le frame v]

#print axioms globalCapData
#print axioms globalXPort
#print axioms globalYPort
#print axioms globalCapOrigin_gap

end
end GlueGeom
end Conj1
