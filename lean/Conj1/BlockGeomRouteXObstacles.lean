import Mathlib
import Conj1.BlockGeomRouteXGeometry

/-! Complete package separation and the unchanged Fable hOb inequalities. -/

namespace Conj1
namespace BlockGeom
namespace RouteX

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem mixed_packages_disjoint (s : CapAssembly.Setup frame)
    (p : ZLabel frame × XLabel frame) (q : YLabel frame × XLabel frame) (Y : ℝ) :
    Disjoint ((capTerminal s p).package (width (V := V)) Y)
      ((xyTerminal s q).package (width (V := V)) Y) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have hw := width_bounds (V := V)
  have hc := (capTerminal s p).package_horizontal hw.1 hw.2 hu
  have hr := s.xRow_far_left p.1.val p.2.val p.2.property
  change (capTerminal s p).row+2 < s.axisMin .y-80 at hr
  have hy := RouteLow.xy_package_right (s.axisMin .y) (s.axisMin .z)
    (frame.rectangle q.1.val).support (s.index q.2.val) (s.index q.1.val)
    (s.min_le_support .y q.1.val q.1.property) Y hv
  linarith [hc.2]

theorem packages_disjoint (s : CapAssembly.Setup frame) (p q : TerminalIndex frame)
    (hne : p ≠ q) (Y : ℝ) :
    Disjoint (package s Y p) (package s Y q) := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact cap_packages_disjoint s (fun he => hne (congrArg Sum.inl he)) Y
    | inr q => exact mixed_packages_disjoint s p q Y
  | inr p =>
    cases q with
    | inl q => exact (mixed_packages_disjoint s q p Y).symm
    | inr q => exact xy_packages_disjoint s (fun he => hne (congrArg Sum.inr he)) Y

/-- The two conjunctions below are literally Fable's hOb, with no weakening. -/
def ObstacleClear (d e : RoutingInput.Terminal) (w : ℝ) : Prop :=
  (e.bottom → d.gateX < e.pole-e.radius ∨ e.pole+e.radius < d.pole-w ∨
    d.level < e.level ∨
    (e.finite ∧ e.level+w+e.length < d.level-w ∧ d.pole+w < e.pole-e.radius)) ∧
  (¬ e.bottom →
    (d.pole+w < e.gateX ∨ d.level+w < e.level-e.radius ∨
      (e.finite ∧ e.gateX+e.length < d.pole-w)) ∧
    (d.gateX < e.gateX ∨ d.level+w < e.level-e.radius ∨
      e.level+e.radius < d.level-w ∨ (e.finite ∧ e.gateX+e.length < d.pole-w)))

theorem cap_obstacle_clear (s : CapAssembly.Setup frame)
    {p q : ZLabel frame × XLabel frame} (hne : p ≠ q) :
    ObstacleClear (terminal s (.inl p)) (terminal s (.inl q)) (width (V := V)) :=
  (capTerminal s p).numeric_obstacle_clear (capTerminal s q)
    (width_bounds (V := V)).1 (width_bounds (V := V)).2 (cap_rows_gap s hne)

theorem xy_obstacle_clear (s : CapAssembly.Setup frame)
    {p q : YLabel frame × XLabel frame} (hne : p ≠ q) :
    ObstacleClear (terminal s (.inr p)) (terminal s (.inr q)) (width (V := V)) := by
  have hw := width_bounds (V := V)
  have hp := RouteLow.pole_bounds (s.axisMin .y)
    (RouteLow.pairIndex_lt (s.index p.2.val) (s.index p.1.val))
  have hb := s.min_le_support .y q.1.val q.1.property
  refine ⟨False.elim, fun _ => ⟨Or.inl ?_, ?_⟩⟩
  · change (xyTerminal s p).pole+width (V := V) < (frame.rectangle q.1.val).support-2
    change s.axisMin .y-20 < (xyTerminal s p).pole ∧
      (xyTerminal s p).pole < s.axisMin .y-19 at hp
    linarith [hp.2]
  · have hn : RouteLow.pairIndex (s.index p.2.val) (s.index p.1.val) ≠
        RouteLow.pairIndex (s.index q.2.val) (s.index q.1.val) :=
      fun he => xy_index_ne s hne (RouteLow.pairIndex_injective he)
    rcases lt_or_gt_of_ne hn with h | h
    · apply Or.inr; apply Or.inl
      have hh := RouteLow.height_increases_ten (s.axisMin .z)
        (s.index p.2.val) (s.index p.1.val) (s.index q.2.val) (s.index q.1.val) h
      change (xyTerminal s p).level+10 ≤ (xyTerminal s q).level at hh
      change (xyTerminal s p).level+width (V := V) < (xyTerminal s q).level-2
      linarith [hw.2]
    · apply Or.inr; apply Or.inr; apply Or.inl
      have hh := RouteLow.height_increases_ten (s.axisMin .z)
        (s.index q.2.val) (s.index q.1.val) (s.index p.2.val) (s.index p.1.val) h
      change (xyTerminal s q).level+10 ≤ (xyTerminal s p).level at hh
      change (xyTerminal s q).level+2 < (xyTerminal s p).level-width (V := V)
      linarith [hw.2]

theorem mixed_numeric_bounds (s : CapAssembly.Setup frame)
    (p : ZLabel frame × XLabel frame) (q : YLabel frame × XLabel frame) :
    (capTerminal s p).pole+(capTerminal s p).radius <
        (xyTerminal s q).pole-width (V := V) ∧
    (capTerminal s p).gateX (width (V := V))+(capTerminal s p).length <
        (xyTerminal s q).pole-width (V := V) ∧
    (capTerminal s p).pole+width (V := V) < (xyTerminal s q).gateX ∧
    (capTerminal s p).gateX (width (V := V)) < (xyTerminal s q).gateX := by
  have hw := width_bounds (V := V)
  have hc := (capTerminal s p).horizontal_bounds hw.1 hw.2
  have hr := s.xRow_far_left p.1.val p.2.val p.2.property
  change (capTerminal s p).row+2 < s.axisMin .y-80 at hr
  have hx := RouteLow.pole_bounds (s.axisMin .y)
    (RouteLow.pairIndex_lt (s.index q.2.val) (s.index q.1.val))
  change s.axisMin .y-20 < (xyTerminal s q).pole ∧
    (xyTerminal s q).pole < s.axisMin .y-19 at hx
  have hb : s.axisMin .y-2 ≤ (xyTerminal s q).gateX := by
    change s.axisMin .y-2 ≤ (frame.rectangle q.1.val).support-2
    linarith [s.min_le_support .y q.1.val q.1.property]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith [hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hx.1]

theorem cap_xy_obstacle_clear (s : CapAssembly.Setup frame)
    (p : ZLabel frame × XLabel frame) (q : YLabel frame × XLabel frame) :
    ObstacleClear (terminal s (.inl p)) (terminal s (.inr q)) (width (V := V)) := by
  have h := mixed_numeric_bounds s p q
  exact ⟨False.elim, fun _ => ⟨Or.inl h.2.2.1, Or.inl h.2.2.2⟩⟩

theorem xy_cap_obstacle_clear (s : CapAssembly.Setup frame)
    (p : YLabel frame × XLabel frame) (q : ZLabel frame × XLabel frame) :
    ObstacleClear (terminal s (.inr p)) (terminal s (.inl q)) (width (V := V)) := by
  have h := mixed_numeric_bounds s q p
  refine ⟨fun _ => Or.inr (Or.inl h.1), ?_⟩
  intro hq
  exact ⟨Or.inr (Or.inr ⟨hq, h.2.1⟩),
    Or.inr (Or.inr (Or.inr ⟨hq, h.2.1⟩))⟩

theorem obstacle_clear (s : CapAssembly.Setup frame) (p q : TerminalIndex frame)
    (hne : p ≠ q) :
    ObstacleClear (terminal s p) (terminal s q) (width (V := V)) := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact cap_obstacle_clear s (fun he => hne (congrArg Sum.inl he))
    | inr q => exact cap_xy_obstacle_clear s p q
  | inr p =>
    cases q with
    | inl q => exact xy_cap_obstacle_clear s p q
    | inr q => exact xy_obstacle_clear s (fun he => hne (congrArg Sum.inr he))

#print axioms mixed_packages_disjoint
#print axioms packages_disjoint
#print axioms xy_obstacle_clear
#print axioms obstacle_clear

end
end RouteX
end BlockGeom
end Conj1
