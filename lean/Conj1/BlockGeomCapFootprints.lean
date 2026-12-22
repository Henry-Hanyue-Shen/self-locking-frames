import Mathlib
import Conj1.BlockGeomCapAssembly

/-!
# Actual cap footprints in every original host slab

Includes all retained ordinary and key pieces. The conclusion identifies a
real graph neighbor; no virtual material or foreign-route premise is used.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

namespace Local

theorem ordinaryX_row_window (d : Caps.Data) (p : Caps.XPort d) {r : Rect}
    (hr : r ∈ Caps.xEarly d p ∨ r ∈ Caps.zEarlyX d p) :
    p.eta-1 ≤ r.lo 1 ∧ r.hi 1 ≤ p.eta+1 := by
  rcases hr with hr | hr
  · simp only [Caps.xEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
      dsimp [Caps.xEarlyArm, Caps.xEarlyBar, Caps.xEarlyLeft, Caps.xEarlyRight,
        rectangle] <;> linarith [d.hpos, d.hsmall]
  · simp only [Caps.zEarlyX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> constructor <;>
      dsimp [Caps.zEarlyXArm, Caps.zEarlyXTongue, Caps.zEarlyXShoulder,
        rectangle] <;> linarith [d.hpos, d.hsmall]

theorem ordinaryY_column_window (d : Caps.Data) (p : Caps.YPort d) {r : Rect}
    (hr : r ∈ Caps.yEarly d p ∨ r ∈ Caps.zEarlyY d p) :
    p.xi-1 ≤ r.lo 0 ∧ r.hi 0 ≤ p.xi+1 := by
  rcases hr with hr | hr
  · simp only [Caps.yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
      dsimp [Caps.yEarlyArm, Caps.yEarlyBar, Caps.yEarlyLow, Caps.yEarlyHigh,
        rectangle] <;> linarith [d.hpos, d.hsmall]
  · simp only [Caps.zEarlyY, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
      dsimp [Caps.zEarlyYArm, Caps.zEarlyYBar, Caps.zEarlyYLow, Caps.zEarlyYHigh,
        rectangle] <;> linarith [d.hpos, d.hsmall]

end Local

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Axis and real neighbor of each stored ordinary port. Rank determines
which of the two literal variants occurs, without changing this source. -/
theorem Setup.ordinaryPort_source (s : Setup frame) (z : V)
    (hz : (frame.rectangle z).normal = .z) (p : Caps.OrdinaryPort (s.data z))
    (hp : p ∈ s.ordinaryPorts z) :
    (∃ v, ∃ hv : (frame.rectangle v).normal = .x, frame.graph.Adj z v ∧
      (p = .xEarlier (s.xPort z v hv) ∨ p = .zEarlierX (s.xPort z v hv))) ∨
    (∃ v, ∃ hv : (frame.rectangle v).normal = .y, frame.graph.Adj z v ∧
      (p = .yEarlier (s.yPort z v hv) ∨ p = .zEarlierY (s.yPort z v hv))) := by
  classical
  obtain ⟨v, ha, hc⟩ := (s.mem_ordinaryPorts z hz p).mp hp
  by_cases hx : (frame.rectangle v).normal = .x
  · left
    refine ⟨v, hx, ha, ?_⟩
    by_cases hrank : s.rank v < s.rank z
    · left
      have he : some (Caps.OrdinaryPort.xEarlier (s.xPort z v hx)) = some p := by
        simpa [Setup.ordinaryChoice, ha, hx, hrank] using hc
      exact (Option.some.inj he).symm
    · right
      have he : some (Caps.OrdinaryPort.zEarlierX (s.xPort z v hx)) = some p := by
        simpa [Setup.ordinaryChoice, ha, hx, hrank] using hc
      exact (Option.some.inj he).symm
  · by_cases hy : (frame.rectangle v).normal = .y
    · right
      refine ⟨v, hy, ha, ?_⟩
      by_cases hrank : s.rank v < s.rank z
      · left
        have he : some (Caps.OrdinaryPort.yEarlier (s.yPort z v hy)) = some p := by
          simpa [Setup.ordinaryChoice, ha, hx, hy, hrank] using hc
        exact (Option.some.inj he).symm
      · right
        have he : some (Caps.OrdinaryPort.zEarlierY (s.yPort z v hy)) = some p := by
          simpa [Setup.ordinaryChoice, ha, hx, hy, hrank] using hc
        exact (Option.some.inj he).symm
    · simp [Setup.ordinaryChoice, ha, hx, hy] at hc

theorem Setup.x_slab_rows (s : Setup frame) (z : V)
    (hz : (frame.rectangle z).normal = .z) {u : PlanePoint}
    (hu : u ∈ (s.profile z).carrier) (hx : s.axisMin .x-s.h ≤ u 0) :
    ∃ v, ∃ hv : (frame.rectangle v).normal = .x, frame.graph.Adj z v ∧
      (s.xPort z v hv).eta-1 ≤ u 1 ∧ u 1 ≤ (s.xPort z v hv).eta+1 := by
  by_cases hk : z = s.key
  · subst z
    exact s.key_x_slab_rows hu hx
  · obtain ⟨r, hr, hur⟩ := hu
    rw [s.profile_rectangles, if_neg hk] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have hb : u 0 ≤ (s.data z).rx := (hur 0).2
      linarith [s.core_before_x z]
    · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      rcases s.ordinaryPort_source z hz p hp with
        ⟨v, hv, ha, hkind⟩ | ⟨v, hv, _, hkind⟩
      · have hrect : r ∈ Caps.xEarly (s.data z) (s.xPort z v hv) ∨
            r ∈ Caps.zEarlyX (s.data z) (s.xPort z v hv) := by
          rcases hkind with rfl | rfl
          · exact Or.inl hr
          · exact Or.inr hr
        have hb := Local.ordinaryX_row_window (s.data z) (s.xPort z v hv) hrect
        exact ⟨v, hv, ha, hb.1.trans (hur 1).1, (hur 1).2.trans hb.2⟩
      · have hrect : r ∈ Caps.yEarly (s.data z) (s.yPort z v hv) ∨
            r ∈ Caps.zEarlyY (s.data z) (s.yPort z v hv) := by
          rcases hkind with rfl | rfl
          · exact Or.inl hr
          · exact Or.inr hr
        have hb := Local.ordinaryY_column_window (s.data z) (s.yPort z v hv) hrect
        have hu0 := (hur 0).2.trans hb.2
        have hcol := (s.yPort z v hv).column_high
        linarith [s.core_before_x z]

theorem Setup.y_slab_columns (s : Setup frame) (z : V)
    (hz : (frame.rectangle z).normal = .z) {u : PlanePoint}
    (hu : u ∈ (s.profile z).carrier) (hy : s.axisMin .y-s.h ≤ u 1) :
    ∃ v, ∃ hv : (frame.rectangle v).normal = .y, frame.graph.Adj z v ∧
      (s.yPort z v hv).xi-1 ≤ u 0 ∧ u 0 ≤ (s.yPort z v hv).xi+1 := by
  by_cases hk : z = s.key
  · subst z
    exact s.key_y_slab_columns hu hy
  · obtain ⟨r, hr, hur⟩ := hu
    rw [s.profile_rectangles, if_neg hk] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · have hb : u 1 ≤ (s.data z).ry := (hur 1).2
      linarith [s.core_before_y z]
    · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
      rcases s.ordinaryPort_source z hz p hp with
        ⟨v, hv, _, hkind⟩ | ⟨v, hv, ha, hkind⟩
      · have hrect : r ∈ Caps.xEarly (s.data z) (s.xPort z v hv) ∨
            r ∈ Caps.zEarlyX (s.data z) (s.xPort z v hv) := by
          rcases hkind with rfl | rfl
          · exact Or.inl hr
          · exact Or.inr hr
        have hb := Local.ordinaryX_row_window (s.data z) (s.xPort z v hv) hrect
        have hu1 := (hur 1).2.trans hb.2
        have hrow := (s.xPort z v hv).row_high
        linarith [s.core_before_y z]
      · have hrect : r ∈ Caps.yEarly (s.data z) (s.yPort z v hv) ∨
            r ∈ Caps.zEarlyY (s.data z) (s.yPort z v hv) := by
          rcases hkind with rfl | rfl
          · exact Or.inl hr
          · exact Or.inr hr
        have hb := Local.ordinaryY_column_window (s.data z) (s.yPort z v hv) hrect
        exact ⟨v, hv, ha, hb.1.trans (hur 0).1, (hur 0).2.trans hb.2⟩

#print axioms Setup.ordinaryPort_source
#print axioms Setup.x_slab_rows
#print axioms Setup.y_slab_columns

end CapAssembly
end BlockGeom
end Conj1
