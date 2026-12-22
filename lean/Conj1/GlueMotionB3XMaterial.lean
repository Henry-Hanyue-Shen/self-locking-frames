import Mathlib
import Conj1.GlueMotionB3XLocal
import Conj1.GlueMotionB3Windows
import Conj1.GlueMotionB3Material
import Conj1.GlueStaticNonedgesCapBounds
import Conj1.GlueMotionRealizeHostWindows
import Conj1.GlueMotionRealizeXYWindows

/-! Actual global X/cap material away from the one matching local port.
Routes are constrained only by the raw RouteWindows gates; the retained
fixed pieces are classified from their actual constructors. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom BlockGeom.Caps BlockMotion

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem cap_X_narrow_row (z : V) (p : GlobalLayout.CapPort (s.capData z))
    (hn : p.hostNormal = .x) {q : Rect}
    (hq : q ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) :
    p.hostSlot-1/10 ≤ q.lo 1 ∧ q.hi 1 ≤ p.hostSlot+1/10 := by
  have hh := (s.capData z).hpos
  have hs := (s.capData z).hsmall
  cases p with
  | ordinary p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    cases p with
    | xEarlier p =>
      change p.eta-1/10 ≤ a.lo 1 ∧ a.hi 1 ≤ p.eta+1/10
      simp only [OrdinaryPort.rectangles, xEarly, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        constructor <;> dsimp [xEarlyArm, xEarlyBar, xEarlyLeft, xEarlyRight,
          rectangle] <;> linarith [s.hpos, s.hsmall]
    | zEarlierX p =>
      change p.eta-1/10 ≤ a.lo 1 ∧ a.hi 1 ≤ p.eta+1/10
      simp only [OrdinaryPort.rectangles, zEarlyX, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl | rfl <;>
        constructor <;> dsimp [zEarlyXArm, zEarlyXTongue, zEarlyXShoulder,
          rectangle] <;> linarith [s.hpos, s.hsmall]
    | yEarlier p => cases hn
    | zEarlierY p => cases hn
  | rootZ p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    cases p with
    | xHost p =>
      change p.eta-1/10 ≤ a.lo 1 ∧ a.hi 1 ≤ p.eta+1/10
      simp only [KeyPort.rectangles, keyX, List.mem_cons, List.not_mem_nil,
        or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;>
        constructor <;> dsimp [keyXArm, keyXBar, keyXLeft, keyXRight,
          rectangle] <;> linarith [s.hpos, s.hsmall]
    | yHost p => cases hn
  | rootY p => cases hn
  | bridgeX p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    obtain ⟨_, _, hl, hu⟩ := GlobalCaps.xzBridgeProfile_row_bounds _ p ha
    change a.hi 1 ≤ p.eta+43*s.h at hu
    change p.eta-1/10 ≤ a.lo 1 ∧ a.hi 1 ≤ p.eta+1/10
    constructor <;> linarith [s.hsmall, s.hpos]
  | bridgeY p => cases hn

theorem cap_X_reference_gate_low (z : V) (p : GlobalLayout.CapPort (s.capData z))
    (hn : p.hostNormal = .x) {a : PlanePoint}
    (ha : a ∈ (s.capHostReferenceGate z p).closed) :
    a 1 ≤ (frame.rectangle z).support-s.h := by
  have hu := (ha 1).2
  cases p with
  | ordinary p =>
    cases p with
    | xEarlier p =>
      change a 1 ≤ (frame.rectangle z).support-1/25 at hu
      linarith [s.hsmall]
    | zEarlierX p =>
      change a 1 ≤ (frame.rectangle z).support-1/25 at hu
      linarith [s.hsmall]
    | yEarlier p => cases hn
    | zEarlierY p => cases hn
  | rootZ p =>
    cases p with
    | xHost p =>
      change a 1 ≤ (frame.rectangle z).support-99/100 at hu
      linarith [s.hsmall]
    | yHost p => cases hn
  | rootY p => cases hn
  | bridgeX p =>
    change a 1 ≤ (frame.rectangle z).support-1/25 at hu
    linarith [s.hsmall]
  | bridgeY p => cases hn

/- -/
theorem X_route_cap_classification (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (z v x : V) (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    (hn : p.hostNormal = .x) {q : Rect} (hq : q ∈ (R.reference x).rectangles) :
    RectOutsideWindow q p.hostSlot (frame.rectangle z).support ∨
      q.hi 1 ≤ (frame.rectangle z).support-s.h := by
  apply rect_outside_or_low q p.hostSlot (frame.rectangle z).support s.h s.hpos.le
    (lt_trans s.hsmall (by norm_num))
  intro a ha hw
  have hn' : (frame.rectangle x).normal = (frame.rectangle v).normal :=
    hx.trans (hn.symm.trans (s.capChoice_host_data z v hp).1)
  have hw' : a ∈ (s.capReferenceBox z v).closed := by
    rw [s.capChoice_hostSlot z v hp] at hw
    exact hw
  exact cap_X_reference_gate_low z p hn
    ((reference_route_cap_gate R hR z v x hz (cap_choice_adj s hz hp) hn'
      p hp hq a ha hw').2)

theorem X_route_cap_clear (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (z v x : V) (hz : (frame.rectangle z).normal = .z)
    (hx : (frame.rectangle x).normal = .x)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    (hn : p.hostNormal = .x) {a b : Rect}
    (ha : a ∈ (R.reference x).rectangles)
    (hb : b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    {u : Point} (huy : 0 ≤ u .y) (huy' : u .y ≤ 12*s.h)
    (huz : -(5*s.h) ≤ u .z) (huz' : u .z ≤ 0) :
    BoxClear (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le) u := by
  obtain ⟨bl, bu⟩ := cap_X_narrow_row z p hn hb
  rcases X_route_cap_classification R hR z v x hz hx p hp hn ha with
    (h | h | h | h) | h
  · refine ⟨.y, Or.inl ?_⟩
    change a.hi 0+u .y ≤ b.lo 1
    linarith [s.hsmall]
  · refine ⟨.y, Or.inr ?_⟩
    change b.hi 1 ≤ a.lo 0+u .y
    linarith
  · refine ⟨.z, Or.inl ?_⟩
    change a.hi 1+u .z ≤ (frame.rectangle z).support-s.h
    linarith [s.hsmall]
  · refine ⟨.z, Or.inr ?_⟩
    change (frame.rectangle z).support+s.h ≤ a.lo 1+u .z
    linarith [s.hsmall]
  · refine ⟨.z, Or.inl ?_⟩
    change a.hi 1+u .z ≤ (frame.rectangle z).support-s.h
    linarith

theorem X_Ycolumn_clear (x z : V) (p : GlobalLayout.CapPort (s.capData z))
    (hn : p.hostNormal = .y) (a : Rect) {b : Rect}
    (hb : b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    {u : Point} (hu : 0 ≤ u .x) :
    BoxClear (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le) u := by
  refine ⟨.x, Or.inr ?_⟩
  change b.hi 0 ≤ (frame.rectangle x).support-s.h+u .x
  have hcol := (s.capPort_column_bounds z p hn hb).2
  have hls := leftStretch_le_self (L := globalCut frame) (x := p.hostSlot+1)
    (globalScale_gt_one frame s.hpos s.hsmall).le
  linarith [s.capPort_hostSlot_before_min z p, globalSupportMin_le frame x, s.hsmall]

theorem X_XYpatch_cap_clear (y x z : V) {a b : Rect}
    (ha : a ∈ (t.xHostPatch y x).profile.rectangles)
    {u : Point} (hu : u .z ≤ 0) :
    BoxClear (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le) u := by
  have hatop := (GlueMotion.actual_xy_host_rect_window t y x ha).2.2.2
  have hb := (t.port y x).placement.height_bounds
  change (t.bandData y).B+10 ≤ (t.port y x).placement.height ∧
    (t.port y x).placement.height ≤ (t.bandData y).B+10*Fintype.card V at hb
  refine ⟨.z, Or.inl ?_⟩
  change a.hi 1+u .z ≤ (frame.rectangle z).support-s.h
  linarith [hb.2, t.band_below_all_caps y z, s.hsmall]

theorem X_foreign_cap_patch_clear (x z v k : V)
    (hx : (frame.rectangle x).normal = .x)
    (p : GlobalLayout.CapPort (s.capData z)) (hp : s.capChoice z v = some p)
    (hn : p.hostNormal = .x)
    (p' : GlobalLayout.CapPort (s.capData k)) (hp' : s.capChoice k x = some p')
    (hne : k ≠ z ∨ x ≠ v) {a b : Rect}
    (ha : a ∈ (s.capHostPatch k x p').profile.rectangles)
    (hb : b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall))
    {u : Point} (hlo : -(12*s.h) ≤ u .y) (hhi : u .y ≤ 12*s.h) :
    BoxClear (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
      (b.extrude .z (frame.rectangle z).support s.h s.hpos.le) u := by
  have hwa := GlueMotion.actual_selected_cap_patch_window s k x hp' ha
  rw [hx] at hwa
  change GlueMotion.HostRectWindow a
    (globalPrivateSlot frame (s.depth k).val (s.index x)) (frame.rectangle k).support at hwa
  have hwb := s.capPort_row_bounds z p hn hb
  rw [s.capChoice_hostSlot z v hp] at hwb
  exact private_row_clear s hne _ _ u ⟨hwa.1, hwa.2.1⟩ hwb hlo hhi

#print axioms cap_X_narrow_row
#print axioms X_route_cap_clear
#print axioms X_Ycolumn_clear
#print axioms X_XYpatch_cap_clear
#print axioms X_foreign_cap_patch_clear

end
end GlueMotionB3
end Conj1
