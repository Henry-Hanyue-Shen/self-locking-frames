import Mathlib
import Conj1.GlueMotionRealizeHeight
import Conj1.GlueGeomXYIndexed
import Conj1.GlueGeomMaterial

/-!
# Actual global XY macros: complete material height separation

The profile is U's real spine, collar and all graph-selected ordinary,
root-Y and bridge ports. No box is removed after its neighbour leaves.
These statements discharge the macro constituents, not the still separate
cap-host patches or route of the same Y original.
-/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} (t : XYLayout s)

theorem actual_macro_height (y : V) {x : Point} (hx : x ∈ (t.plate y).solid) :
    (t.bandData y).B+7 ≤ x .z ∧
      x .z ≤ (t.bandData y).B+10*Fintype.card V+2 := by
  have hp := ((mem_solid_iff (t.plate y) x).mp hx).2.2
  change Axis.y.project x ∈ (t.finalProfile y).carrier at hp
  obtain ⟨r, hr, hxr⟩ := hp
  obtain ⟨_, hlo, hhi⟩ := t.final_rect_bounds y hr
  have hi := hxr 1
  change r.lo 1 ≤ x .z ∧ x .z ≤ r.hi 1 at hi
  exact ⟨hlo.trans hi.1, hi.2.trans hhi⟩

theorem actual_macro_below_cap (y z : V) {x : Point}
    (hx : x ∈ (t.plate y).solid) :
    x .z < (frame.rectangle z).support-s.h := by
  have hm := (actual_macro_height t y hx).2
  have hb := t.band_below_all_caps y z
  linarith [s.hsmall]

theorem actual_macro_upper_x (y : V) :
    ∀ x ∈ (t.plate y).solid, x .x ≤ globalSupportMax frame+6*s.h := by
  intro x hx
  have hp := ((mem_solid_iff (t.plate y) x).mp hx).2.2
  change Axis.y.project x ∈ (t.finalProfile y).carrier at hp
  obtain ⟨r, hr, hxr⟩ := hp
  have hi := (hxr 0).2
  change x .x ≤ r.hi 0 at hi
  exact hi.trans (t.final_rect_bounds y hr).1

/-- Every complete Y/R macro path stays below EVERY actual cap, independent
of all x/y geometry, graph adjacency, cap depth, and deletion order. -/
theorem actual_macro_cap_path (y z : V) {r : PanelRole}
    (hr : r = .x ∨ r = .y ∨ r = .rootY) :
    ∀ u ∈ (panelPath r s.h (globalDelta frame) (globalDelta frame)
      s.hpos (globalDelta_pos frame) (globalDelta_pos frame)).trace,
      ¬ Collision (t.plate y) (s.capPlate z) u := by
  intro u hu hc
  have huz := horizontal_panel_path_height hr s.hpos
    (globalDelta_pos frame) (globalDelta_pos frame) u hu
  obtain ⟨x, hxp, hxq⟩ := collision_gives_solid_intersection hc
  have hm := actual_macro_below_cap t y z hxp
  have hc := ((mem_solid_iff (s.capPlate z) x).mp hxq).1
  change (frame.rectangle z).support-s.h ≤ x .z at hc
  change x .z-u .z < (frame.rectangle z).support-s.h at hm
  rw [huz, sub_zero] at hm
  exact (not_lt_of_ge hc) hm

/-- A moving cap never drops into a low macro, along finite stages or its
unbounded tail. This also includes a fixed pending-root Y macro. -/
theorem actual_cap_macro_path (z y : V) (r : PanelRole) :
    ∀ u ∈ (panelPath r s.h (globalDelta frame) (globalDelta frame)
      s.hpos (globalDelta_pos frame) (globalDelta_pos frame)).trace,
      ¬ Collision (s.capPlate z) (t.plate y) u := by
  intro u hu hc
  have huz := panel_path_height_nonnegative r s.hpos
    (globalDelta_pos frame) (globalDelta_pos frame) u hu
  obtain ⟨x, hxp, hxq⟩ := collision_gives_solid_intersection hc
  have hm := actual_macro_below_cap t y z hxq
  have hp := ((mem_solid_iff (s.capPlate z) (x-u)).mp hxp).1
  change (frame.rectangle z).support-s.h ≤ x .z-u .z at hp
  linarith

/-- Distinct Y macro bands remain disjoint during the entire horizontal
paths, even if their supporting Y coordinates coincide. -/
theorem actual_macro_macro_path {y w : V} (hyw : y ≠ w) {r : PanelRole}
    (hr : r = .x ∨ r = .y ∨ r = .rootY) :
    ∀ u ∈ (panelPath r s.h (globalDelta frame) (globalDelta frame)
      s.hpos (globalDelta_pos frame) (globalDelta_pos frame)).trace,
      ¬ Collision (t.plate y) (t.plate w) u := by
  intro u hu hc
  have huz := horizontal_panel_path_height hr s.hpos
    (globalDelta_pos frame) (globalDelta_pos frame) u hu
  obtain ⟨x, hxp, hxq⟩ := collision_gives_solid_intersection hc
  obtain ⟨hpl, hpu⟩ := actual_macro_height t y hxp
  obtain ⟨hql, hqu⟩ := actual_macro_height t w hxq
  change (t.bandData y).B+7 ≤ x .z-u .z at hpl
  change x .z-u .z ≤ (t.bandData y).B+10*Fintype.card V+2 at hpu
  rw [huz, sub_zero] at hpl hpu
  have hne : t.band y ≠ t.band w := fun he => hyw (t.band.injective he)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [t.band_separated hlt]
  · linarith [t.band_separated hgt]

#print axioms actual_macro_height
#print axioms actual_macro_cap_path
#print axioms actual_cap_macro_path
#print axioms actual_macro_macro_path
end
end GlueMotion
end Conj1
