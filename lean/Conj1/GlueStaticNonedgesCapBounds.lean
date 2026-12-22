import Mathlib
import Conj1.GlueGeomCapsIndexedMembership
import Conj1.GlueGeomCapHostsBoundsIndexed
import Conj1.BlockGeomCapFootprints

/-! Narrow row/column bounds for every actual retained cap rectangle.
In particular the direct-final YZ bridge is not stretched twice. -/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

private theorem mapped_column_window (L lam : ℝ) (hlam : 0 < lam) (xi : ℝ)
    (r : Rect) (hb : xi-1 ≤ r.lo 0 ∧ r.hi 0 ≤ xi+1) :
    leftStretch L lam (xi-1) ≤ (mapRect (xStretchPlaneAxes L lam hlam) r).lo 0 ∧
      (mapRect (xStretchPlaneAxes L lam hlam) r).hi 0 ≤ leftStretch L lam (xi+1) :=
  ⟨(leftStretch_strictMono hlam).monotone hb.1,
    (leftStretch_strictMono hlam).monotone hb.2⟩

namespace GlobalLayout

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem capPort_row_bounds (z : V) (p : CapPort (s.capData z))
    (hn : p.hostNormal = .x) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) :
    p.hostSlot-1 ≤ r.lo 1 ∧ r.hi 1 ≤ p.hostSlot+1 := by
  cases p with
  | ordinary p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    cases p with
    | xEarlier p =>
      change p.eta-1 ≤ a.lo 1 ∧ a.hi 1 ≤ p.eta+1
      exact CapAssembly.Local.ordinaryX_row_window _ p (Or.inl ha)
    | zEarlierX p =>
      change p.eta-1 ≤ a.lo 1 ∧ a.hi 1 ≤ p.eta+1
      exact CapAssembly.Local.ordinaryX_row_window _ p (Or.inr ha)
    | yEarlier p => cases hn
    | zEarlierY p => cases hn
  | rootZ p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    cases p with
    | xHost p =>
      change p.eta-1 ≤ a.lo 1 ∧ a.hi 1 ≤ p.eta+1
      exact keyX_row_window _ p ha
    | yHost p => cases hn
  | rootY p => cases hn
  | bridgeX p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨_, _, hl, hu⟩ := GlobalCaps.xzBridgeProfile_row_bounds _ p ha
    change a.hi 1 ≤ p.eta+43*s.h at hu
    change p.eta-1 ≤ a.lo 1 ∧ a.hi 1 ≤ p.eta+1
    constructor <;> linarith [s.hsmall]
  | bridgeY p => cases hn

theorem capPort_column_bounds (z : V) (p : CapPort (s.capData z))
    (hn : p.hostNormal = .y) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) :
    leftStretch (globalCut frame) (globalScale frame s.h) (p.hostSlot-1) ≤ r.lo 0 ∧
      r.hi 0 ≤ leftStretch (globalCut frame) (globalScale frame s.h) (p.hostSlot+1) := by
  cases p with
  | ordinary p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    cases p with
    | xEarlier p => cases hn
    | zEarlierX p => cases hn
    | yEarlier p =>
      exact mapped_column_window _ _ _ _ a
        (CapAssembly.Local.ordinaryY_column_window _ p (Or.inl ha))
    | zEarlierY p =>
      exact mapped_column_window _ _ _ _ a
        (CapAssembly.Local.ordinaryY_column_window _ p (Or.inr ha))
  | rootZ p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    cases p with
    | xHost p => cases hn
    | yHost p => exact mapped_column_window _ _ _ _ a (keyY_column_window _ p ha)
  | rootY p =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    have ha' : a ∈ (GlobalCaps.rootYProfile (s.capData z) p.port p.framed).rectangles := by
      simpa only [GlobalCaps.rootYProfile_rectangles] using ha
    obtain ⟨hl, hu, _⟩ := GlobalCaps.rootYProfile_column_bounds _ p.port p.framed ha'
    exact mapped_column_window _ _ _ _ a ⟨hl, hu⟩
  | bridgeX p => cases hn
  | bridgeY p =>
    obtain ⟨hl, hu, _⟩ := GlobalCaps.yzBridgeProfile_column_bounds _ _ _ _ p
      (s.every_yPort_left_of_cut z p) hr
    refine ⟨?_, hu⟩
    apply le_trans _ hl
    exact (leftStretch_strictMono
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))).monotone
      (by change p.xi-1 ≤ p.xi; linarith)

theorem capPort_hostSlot_before_min (z : V) (p : CapPort (s.capData z)) :
    p.hostSlot+1 < globalSupportMin frame-90 := by
  have hf := globalCapOrigin_far frame (s.depth z).val
  cases p with
  | ordinary p =>
    cases p with
    | xEarlier p => exact p.row_high.trans hf
    | zEarlierX p => exact p.row_high.trans hf
    | yEarlier p => exact p.column_high.trans hf
    | zEarlierY p => exact p.column_high.trans hf
  | rootZ p =>
    cases p with
    | xHost p => exact p.row_high.trans hf
    | yHost p => exact p.column_high.trans hf
  | rootY p => exact p.port.column_high.trans hf
  | bridgeX p => exact p.row_high.trans hf
  | bridgeY p => exact p.column_high.trans hf

theorem capPort_normal_ne_z {d : Data} (p : CapPort d) : p.hostNormal ≠ .z := by
  cases p with
  | ordinary p => cases p <;> simp [CapPort.hostNormal]
  | rootZ p => cases p <;> simp [CapPort.hostNormal]
  | rootY p => simp [CapPort.hostNormal]
  | bridgeX p => simp [CapPort.hostNormal]
  | bridgeY p => simp [CapPort.hostNormal]

/-- Material entering any actual X slab comes from an X-facing cap port. -/
theorem capPort_x_entry (z : V) (p : CapPort (s.capData z)) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) {u : PlanePoint} (hu : u ∈ r.closed)
    (hx : globalSupportMin frame-s.h ≤ u 0) :
    p.hostNormal = .x ∧ p.hostSlot-1 ≤ u 1 ∧ u 1 ≤ p.hostSlot+1 := by
  have hn : p.hostNormal = .x := by
    cases hn : p.hostNormal with
    | x => rfl
    | y =>
      have hb := s.capPort_column_bounds z p hn hr
      have hup := (hu 0).2.trans hb.2
      have hls := leftStretch_le_self (L := globalCut frame) (x := p.hostSlot+1)
        (globalScale_gt_one frame s.hpos s.hsmall).le
      linarith [s.capPort_hostSlot_before_min z p, s.hsmall]
    | z => exact (capPort_normal_ne_z p hn).elim
  obtain ⟨hl, hu'⟩ := s.capPort_row_bounds z p hn hr
  exact ⟨hn, hl.trans (hu 1).1, (hu 1).2.trans hu'⟩

/-- Material entering any actual Y slab comes from a Y-facing cap port. -/
theorem capPort_y_entry (z : V) (p : CapPort (s.capData z)) {r : Rect}
    (hr : r ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
      (globalScale_gt_one frame s.hpos s.hsmall)) {u : PlanePoint} (hu : u ∈ r.closed)
    (hy : globalSupportMin frame-s.h ≤ u 1) :
    p.hostNormal = .y ∧
      leftStretch (globalCut frame) (globalScale frame s.h) (p.hostSlot-1) ≤ u 0 ∧
      u 0 ≤ leftStretch (globalCut frame) (globalScale frame s.h) (p.hostSlot+1) := by
  have hn : p.hostNormal = .y := by
    cases hn : p.hostNormal with
    | x =>
      have hb := s.capPort_row_bounds z p hn hr
      have hup := (hu 1).2.trans hb.2
      linarith [s.capPort_hostSlot_before_min z p, s.hsmall]
    | y => rfl
    | z => exact (capPort_normal_ne_z p hn).elim
  obtain ⟨hl, hu'⟩ := s.capPort_column_bounds z p hn hr
  exact ⟨hn, hl.trans (hu 0).1, (hu 0).2.trans hu'⟩

#print axioms capPort_row_bounds
#print axioms capPort_column_bounds
#print axioms capPort_x_entry
#print axioms capPort_y_entry

end GlobalLayout
end
end GlueGeom
end Conj1
