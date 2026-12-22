import Mathlib
import Conj1.BlockGeomRouteYGeometry

/-! All actual Y terminal packages and the literal Fable obstacle inequalities. -/

namespace Conj1
namespace BlockGeom
namespace RouteY

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem mixed_packages_disjoint (s : CapAssembly.Setup frame)
    (p : ZLabel frame × YLabel frame) (q : YLabel frame) (Y : ℝ) :
    Disjoint ((capTerminal s p).package (width (V := V)) Y)
      ((macroTerminal s q).package (width (V := V)) Y) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have hw := width_bounds (V := V)
  have hc := (capTerminal s p).package_horizontal hw.1 hw.2 hu
  have hr := s.yColumn_far_left p.1.val p.2.val p.2.property
  change (capTerminal s p).row+2 < s.axisMin .x-80 at hr
  have hy := RouteLow.macro_package_right (s.axisMin .x) (s.axisMin .z)
    (s.index q.val) Y hv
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
    | inr q => exact macro_packages_disjoint s (fun he => hne (congrArg Sum.inr he)) Y

/-- Exactly the two conjunctions in RoutingInput.Family.obstacle_clear. -/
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
    {p q : ZLabel frame × YLabel frame} (hne : p ≠ q) :
    ObstacleClear (terminal s (.inl p)) (terminal s (.inl q)) (width (V := V)) := by
  have h := (capTerminal s p).numeric_obstacle_clear (capTerminal s q)
    (width_bounds (V := V)).1 (width_bounds (V := V)).2 (cap_rows_gap s hne)
  simpa only [ObstacleClear, terminal, pole, gateX, level, radius, length,
    RouteCaps.Terminal.finite, cap_isB, fin, core, isB] using h

theorem macro_obstacle_clear (s : CapAssembly.Setup frame)
    {p q : YLabel frame} (hne : p ≠ q) :
    ObstacleClear (terminal s (.inr p)) (terminal s (.inr q)) (width (V := V)) := by
  have hw := width_bounds (V := V)
  have hrad : (0 : ℝ) ≤ 10*(Fintype.card V : ℝ)+2 := by positivity
  refine ⟨False.elim, fun _ => ⟨Or.inl ?_, ?_⟩⟩
  · exact RouteLow.macro_pole_lt_gate (s.axisMin .x) (s.axisMin .z)
      (s.index p.val) (s.index q.val)
  · rcases lt_or_gt_of_ne (macro_index_ne s hne) with hpq | hqp
    · apply Or.inr; apply Or.inl
      have hg := RouteLow.macro_levels_separated (s.axisMin .x) (s.axisMin .z)
        (s.index p.val) (s.index q.val) hpq
      change (macroTerminal s p).level+(10*(Fintype.card V : ℝ)+2)+
        2*width (V := V) < (macroTerminal s q).level-(10*(Fintype.card V : ℝ)+2) at hg
      change (macroTerminal s p).level+width (V := V) <
        (macroTerminal s q).level-(10*(Fintype.card V : ℝ)+2)
      linarith [hw.1]
    · apply Or.inr; apply Or.inr; apply Or.inl
      have hg := RouteLow.macro_levels_separated (s.axisMin .x) (s.axisMin .z)
        (s.index q.val) (s.index p.val) hqp
      change (macroTerminal s q).level+(10*(Fintype.card V : ℝ)+2)+
        2*width (V := V) < (macroTerminal s p).level-(10*(Fintype.card V : ℝ)+2) at hg
      change (macroTerminal s q).level+(10*(Fintype.card V : ℝ)+2) <
        (macroTerminal s p).level-width (V := V)
      linarith [hw.1]

theorem mixed_numeric_bounds (s : CapAssembly.Setup frame)
    (p : ZLabel frame × YLabel frame) (q : YLabel frame) :
    (capTerminal s p).pole+(capTerminal s p).radius <
        (macroTerminal s q).pole-width (V := V) ∧
    (capTerminal s p).gateX (width (V := V))+(capTerminal s p).length <
        (macroTerminal s q).pole-width (V := V) ∧
    (capTerminal s p).pole+width (V := V) < (macroTerminal s q).gateX ∧
    (capTerminal s p).gateX (width (V := V)) < (macroTerminal s q).gateX := by
  have hw := width_bounds (V := V)
  have hc := (capTerminal s p).horizontal_bounds hw.1 hw.2
  have hr := s.yColumn_far_left p.1.val p.2.val p.2.property
  change (capTerminal s p).row+2 < s.axisMin .x-80 at hr
  have hx := RouteLow.pole_bounds (s.axisMin .x) (s.index q.val).isLt
  change s.axisMin .x-20 < (macroTerminal s q).pole ∧
    (macroTerminal s q).pole < s.axisMin .x-19 at hx
  have hb : (macroTerminal s q).gateX = s.axisMin .x-2-1/5 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith [hc.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hx.1]

theorem cap_macro_obstacle_clear (s : CapAssembly.Setup frame)
    (p : ZLabel frame × YLabel frame) (q : YLabel frame) :
    ObstacleClear (terminal s (.inl p)) (terminal s (.inr q)) (width (V := V)) := by
  have h := mixed_numeric_bounds s p q
  exact ⟨False.elim, fun _ => ⟨Or.inl h.2.2.1, Or.inl h.2.2.2⟩⟩

theorem macro_cap_obstacle_clear (s : CapAssembly.Setup frame)
    (p : YLabel frame) (q : ZLabel frame × YLabel frame) :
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
    | inr q => exact cap_macro_obstacle_clear s p q
  | inr p =>
    cases q with
    | inl q => exact macro_cap_obstacle_clear s p q
    | inr q => exact macro_obstacle_clear s (fun he => hne (congrArg Sum.inr he))

/-- A common right boundary keeps every actual Y route behind the X slab. -/
def rightBoundary (s : CapAssembly.Setup frame) : ℝ := s.axisMin .x-2-3/20

theorem gate_lt_rightBoundary (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    gateX s t < rightBoundary s := by
  cases t with
  | inl p =>
    have hw := width_bounds (V := V)
    have hc := (capTerminal s p).horizontal_bounds hw.1 hw.2
    have hr := s.yColumn_far_left p.1.val p.2.val p.2.property
    change (capTerminal s p).row+2 < s.axisMin .x-80 at hr
    change (capTerminal s p).gateX (width (V := V)) < s.axisMin .x-2-3/20
    linarith [hc.2.2.2.1]
  | inr q =>
    change s.axisMin .x-2-1/5 < s.axisMin .x-2-3/20
    linarith

theorem finite_lt_rightBoundary (s : CapAssembly.Setup frame) (t : TerminalIndex frame)
    (ht : ¬ core s t) : gateX s t+length s t < rightBoundary s := by
  cases t with
  | inl p =>
    have hw := width_bounds (V := V)
    have hc := (capTerminal s p).horizontal_bounds hw.1 hw.2
    have hr := s.yColumn_far_left p.1.val p.2.val p.2.property
    change (capTerminal s p).row+2 < s.axisMin .x-80 at hr
    change (capTerminal s p).gateX (width (V := V))+(capTerminal s p).length <
      s.axisMin .x-2-3/20
    linarith [hc.2.2.2.2.2]
  | inr q => exact False.elim (ht trivial)

#print axioms packages_disjoint
#print axioms obstacle_clear
#print axioms gate_lt_rightBoundary
#print axioms finite_lt_rightBoundary

end
end RouteY
end BlockGeom
end Conj1
