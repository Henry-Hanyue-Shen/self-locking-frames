import Mathlib
import Conj1.GlueGeomRouteWindows

/- -/

namespace Conj1
namespace GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

namespace GlobalLayout

def withThickness (s : GlobalLayout frame) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) : GlobalLayout frame :=
  { s with h := h, hpos := hh, hsmall := hs }

variable (s : GlobalLayout frame) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)

@[simp] theorem withThickness_h : (s.withThickness h hh hs).h = h := rfl
@[simp] theorem withThickness_orderData :
    (s.withThickness h hh hs).orderData = s.orderData := rfl
@[simp] theorem withThickness_index : (s.withThickness h hh hs).index = s.index := rfl
@[simp] theorem withThickness_depth : (s.withThickness h hh hs).depth = s.depth := rfl
@[simp] theorem withThickness_labels : (s.withThickness h hh hs).labels = s.labels := rfl
@[simp] theorem withThickness_distinguishedRootHost (r v : V) :
    (s.withThickness h hh hs).distinguishedRootHost r v = s.distinguishedRootHost r v := rfl
@[simp] theorem withThickness_xPort_eta (z v : V) :
    ((s.withThickness h hh hs).xPort z v).eta = (s.xPort z v).eta := rfl
@[simp] theorem withThickness_yPort_xi (z v : V) :
    ((s.withThickness h hh hs).yPort z v).xi = (s.yPort z v).xi := rfl

/-- Eliminate the thickness-dependent CapPort before comparing the actual
gate. This is an ordinary Option Rect equality, without a heterogeneous cast. -/
theorem withThickness_capGate (z v : V) :
    ((s.withThickness h hh hs).capChoice z v).map
        ((s.withThickness h hh hs).capHostReferenceGate z) =
      (s.capChoice z v).map (s.capHostReferenceGate z) := by
  classical
  simp only [capChoice, withThickness, distinguishedRootHost]
  split_ifs <;> rfl

@[simp] theorem withThickness_capHostReferenceGates (v : V) :
    (s.withThickness h hh hs).capHostReferenceGates v = s.capHostReferenceGates v := by
  classical
  unfold capHostReferenceGates
  congr 1
  funext z
  split_ifs
  · exact s.withThickness_capGate h hh hs z v
  · rfl

@[simp] theorem withThickness_capReferenceBox (z v : V) :
    (s.withThickness h hh hs).capReferenceBox z v = s.capReferenceBox z v := rfl

@[simp] theorem withThickness_capReferenceWindow (z v : V) :
    (s.withThickness h hh hs).capReferenceWindow z v = s.capReferenceWindow z v := rfl

end GlobalLayout

private theorem rescale_map_filterMap {A B C : Type*} (f : B → C) (g : A → Option B)
    (xs : List A) : (xs.filterMap g).map f = xs.filterMap (fun a => (g a).map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hg : g a <;> simp [List.filterMap_cons, hg, ih]

namespace XYLayout

variable {s : GlobalLayout frame}

def withThickness (t : XYLayout s) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    XYLayout (s.withThickness h hh hs) where
  band := t.band
  slot := t.slot

variable (t : XYLayout s) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)

@[simp] theorem withThickness_band : (t.withThickness h hh hs).band = t.band := rfl
@[simp] theorem withThickness_slot : (t.withThickness h hh hs).slot = t.slot := rfl
@[simp] theorem withThickness_hasMacro (v : V) :
    (t.withThickness h hh hs).hasMacro v = t.hasMacro v := rfl
@[simp] theorem withThickness_bandGate (v : V) :
    ((t.withThickness h hh hs).bandData v).gate = (t.bandData v).gate := rfl
@[simp] theorem withThickness_port_height (y x : V) :
    ((t.withThickness h hh hs).port y x).placement.height =
      (t.port y x).placement.height := rfl
@[simp] theorem withThickness_xHostReferenceGate (y x : V) :
    (t.withThickness h hh hs).xHostReferenceGate y x = t.xHostReferenceGate y x := rfl

theorem withThickness_xHostPatches_gates (v : V) :
    ((t.withThickness h hh hs).xHostPatches v).map CapHosts.Patch.gate =
      (t.xHostPatches v).map CapHosts.Patch.gate := by
  classical
  unfold xHostPatches
  rw [rescale_map_filterMap, rescale_map_filterMap]
  congr 1
  funext y
  split_ifs <;> simp only [Option.map_some, Option.map_none, xHostPatch_gate,
    withThickness_xHostReferenceGate]

/-- Exact list equality, not merely equality of gate unions. -/
@[simp] theorem withThickness_referenceGates (v : V) :
    (t.withThickness h hh hs).referenceGates v = t.referenceGates v := by
  classical
  cases hv : (frame.rectangle v).normal <;>
    simp only [referenceGates, hv, GlobalLayout.withThickness_capHostReferenceGates,
      withThickness_xHostPatches_gates, withThickness_hasMacro, withThickness_bandGate]

@[simp] theorem withThickness_xyReferenceBox (y x : V) :
    (t.withThickness h hh hs).xyReferenceBox y x = t.xyReferenceBox y x := rfl
@[simp] theorem withThickness_xyReferenceWindow (y x : V) :
    (t.withThickness h hh hs).xyReferenceWindow y x = t.xyReferenceWindow y x := rfl
@[simp] theorem withThickness_macroReferenceBox (y : V) :
    (t.withThickness h hh hs).macroReferenceBox y = t.macroReferenceBox y := rfl

@[simp] theorem withThickness_referenceEnvelope (C : V → Profile) (v : V) :
    (t.withThickness h hh hs).referenceEnvelope C v = t.referenceEnvelope C v := rfl

variable {t}

/-- Preserve the same route restrictions. The only dependent field is cap;
it is transported using its selected gate, not an assumed CapPort equality. -/
theorem RouteWindows.withThickness {C : V → Profile} (hC : t.RouteWindows C) :
    (t.withThickness h hh hs).RouteWindows C := by
  refine ⟨hC.separate, ?_, ?_, ?_, hC.left⟩
  · intro z v w hz he hn p hp
    have hm : (s.capChoice z v).map (s.capHostReferenceGate z) =
        some ((s.withThickness h hh hs).capHostReferenceGate z p) := by
      rw [← s.withThickness_capGate h hh hs z v, hp]
      rfl
    cases ho : s.capChoice z v with
    | none => simp [ho] at hm
    | some q =>
      have hg : s.capHostReferenceGate z q =
          (s.withThickness h hh hs).capHostReferenceGate z p := by
        simpa only [ho, Option.map_some, Option.some.injEq] using hm
      simpa only [GlobalLayout.withThickness_capReferenceWindow, ← hg] using
        hC.cap z v w hz he hn q ho
  · intro y x w hy hx he hw
    simpa only [withThickness_xyReferenceWindow, withThickness_xHostReferenceGate] using
      hC.xy y x w hy hx he hw
  · intro y w hy hw hm
    simpa only [withThickness_macroReferenceBox, withThickness_bandGate] using
      hC.macro y w hy hw hm

namespace RoutedCores

variable (r : t.RoutedCores)

/-- Retain the actual reference Profiles; rebuild all final material later
through the existing constructors at the new thickness. -/
def withThickness : (t.withThickness h hh hs).RoutedCores where
  reference := r.reference
  gates := by
    intro v q hq
    exact r.gates v q (by simpa only [XYLayout.withThickness_referenceGates] using hq)

@[simp] theorem withThickness_reference :
    (r.withThickness h hh hs).reference = r.reference := rfl

theorem withThickness_routeWindows (hC : t.RouteWindows r.reference) :
    (t.withThickness h hh hs).RouteWindows (r.withThickness h hh hs).reference :=
  hC.withThickness h hh hs

@[simp] theorem withThickness_referenceEnvelope (v : V) :
    (t.withThickness h hh hs).referenceEnvelope (r.withThickness h hh hs).reference v =
      t.referenceEnvelope r.reference v := rfl

end RoutedCores
end XYLayout

/-- A concrete common positive thickness for any positive reference margin. -/
def thicknessBelow (rho : ℝ) : ℝ := min (1/2000) (rho/24)

theorem thicknessBelow_pos {rho : ℝ} (hr : 0 < rho) : 0 < thicknessBelow rho := by
  exact lt_min (by norm_num) (by positivity)

theorem thicknessBelow_small (rho : ℝ) : thicknessBelow rho < 1/1000 := by
  have hm : thicknessBelow rho ≤ 1/2000 := min_le_left _ _
  linarith

theorem twelve_thicknessBelow_lt {rho : ℝ} (hr : 0 < rho) :
    12 * thicknessBelow rho < rho := by
  have hm : thicknessBelow rho ≤ rho/24 := min_le_right _ _
  linarith

end

#print axioms GlobalLayout.withThickness_capGate
#print axioms XYLayout.withThickness_referenceGates
#print axioms XYLayout.RouteWindows.withThickness
#print axioms XYLayout.RoutedCores.withThickness
#print axioms twelve_thicknessBelow_lt

end GlueGeom
end Conj1
