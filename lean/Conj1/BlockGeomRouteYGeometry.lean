import Mathlib
import Conj1.BlockGeomRouteYData
import Conj1.BlockGeomRouteMacro

/-! Pairwise numerical geometry for the actual cap/root/macro Y terminals. -/

namespace Conj1
namespace BlockGeom
namespace RouteY

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem pair_values_ne {A B : V → Prop} {p q : Subtype A × Subtype B}
    (hne : p ≠ q) : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
  by_cases h1 : p.1.val = q.1.val
  · right
    intro h2
    exact hne (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · exact Or.inl h1

theorem cap_rows_gap (s : CapAssembly.Setup frame) {p q : ZLabel frame × YLabel frame}
    (hne : p ≠ q) :
    (capTerminal s p).row+8 ≤ (capTerminal s q).row ∨
      (capTerminal s q).row+8 ≤ (capTerminal s p).row := by
  rcases s.yColumns_separated_ten p.1.val q.1.val p.2.val q.2.val
    p.2.property q.2.property (pair_values_ne hne) with h | h
  · left
    change (s.yPort p.1.val p.2.val p.2.property).xi+8 ≤
      (s.yPort q.1.val q.2.val q.2.property).xi
    linarith
  · right
    change (s.yPort q.1.val q.2.val q.2.property).xi+8 ≤
      (s.yPort p.1.val p.2.val p.2.property).xi
    linarith

theorem cap_poles_separated (s : CapAssembly.Setup frame)
    {p q : ZLabel frame × YLabel frame} (hne : p ≠ q) :
    (capTerminal s p).pole+2*width (V := V) < (capTerminal s q).pole ∨
      (capTerminal s q).pole+2*width (V := V) < (capTerminal s p).pole := by
  have hw := width_bounds (V := V)
  rcases cap_rows_gap s hne with h | h
  · exact Or.inl ((capTerminal s p).poles_ordered _ hw.1 hw.2 h).1
  · exact Or.inr ((capTerminal s q).poles_ordered _ hw.1 hw.2 h).1

theorem macro_index_ne (s : CapAssembly.Setup frame) {p q : YLabel frame}
    (hne : p ≠ q) : s.index p.val ≠ s.index q.val :=
  fun he => hne (Subtype.ext (s.index.injective he))

theorem macro_poles_separated (s : CapAssembly.Setup frame)
    {p q : YLabel frame} (hne : p ≠ q) :
    (macroTerminal s p).pole+2*width (V := V) < (macroTerminal s q).pole ∨
      (macroTerminal s q).pole+2*width (V := V) < (macroTerminal s p).pole :=
  RouteLow.macro_poles_separated (s.axisMin .x) (s.axisMin .z)
    (s.index p.val) (s.index q.val) (macro_index_ne s hne)

theorem cap_left_of_macro (s : CapAssembly.Setup frame)
    (p : ZLabel frame × YLabel frame) (q : YLabel frame) :
    (capTerminal s p).pole+2*width (V := V) < (macroTerminal s q).pole ∧
      (capTerminal s p).gateX (width (V := V)) <
        (macroTerminal s q).pole-width (V := V) := by
  have hw := width_bounds (V := V)
  have hc := (capTerminal s p).horizontal_bounds hw.1 hw.2
  have hr := s.yColumn_far_left p.1.val p.2.val p.2.property
  have hx := RouteLow.pole_bounds (s.axisMin .x) (s.index q.val).isLt
  change (capTerminal s p).row+2 < s.axisMin .x-80 at hr
  change s.axisMin .x-20 < (macroTerminal s q).pole ∧
    (macroTerminal s q).pole < s.axisMin .x-19 at hx
  constructor <;> linarith [hc.2.1, hc.2.2.2.1, hx.1]

theorem poles_separated (s : CapAssembly.Setup frame) (p q : TerminalIndex frame)
    (hne : p ≠ q) : pole s p+2*width (V := V) < pole s q ∨
      pole s q+2*width (V := V) < pole s p := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact cap_poles_separated s (fun he => hne (congrArg Sum.inl he))
    | inr q => exact Or.inl (cap_left_of_macro s p q).1
  | inr p =>
    cases q with
    | inl q => exact Or.inr (cap_left_of_macro s q p).1
    | inr q => exact macro_poles_separated s (fun he => hne (congrArg Sum.inr he))

theorem macro_cross (s : CapAssembly.Setup frame) (p q : YLabel frame)
    (hpq : (macroTerminal s p).pole < (macroTerminal s q).pole) :
    (macroTerminal s q).level+2*width (V := V) < (macroTerminal s p).level := by
  have hindex := (macro_order s p q).mp hpq
  have hgap := RouteLow.macro_levels_separated (s.axisMin .x) (s.axisMin .z)
    (s.index q.val) (s.index p.val) hindex
  have hrad : (0 : ℝ) ≤ 10*(Fintype.card V : ℝ)+2 := by positivity
  change (macroTerminal s q).level+(10*(Fintype.card V : ℝ)+2)+
    2*width (V := V) < (macroTerminal s p).level-(10*(Fintype.card V : ℝ)+2) at hgap
  linarith

/-- This stronger classification also holds when both terminals share a label. -/
theorem cross (s : CapAssembly.Setup frame) (p q : TerminalIndex frame)
    (hpq : pole s p < pole s q) :
    gateX s p < pole s q-width (V := V) ∨
      level s q+2*width (V := V) < level s p := by
  have hw := width_bounds (V := V)
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have hne : p ≠ q := by intro he; subst q; exact (lt_irrefl _ hpq)
      rcases cap_rows_gap s hne with h | h
      · exact Or.inl ((capTerminal s p).poles_ordered _ hw.1 hw.2 h).2
      · have hr := ((capTerminal s q).poles_ordered _ hw.1 hw.2 h).1
        change (capTerminal s p).pole < (capTerminal s q).pole at hpq
        exact False.elim (by linarith [hw.1])
    | inr q => exact Or.inl (cap_left_of_macro s p q).2
  | inr p =>
    cases q with
    | inl q =>
      have hr := (cap_left_of_macro s q p).1
      change (macroTerminal s p).pole < (capTerminal s q).pole at hpq
      exact False.elim (by linarith [hw.1])
    | inr q => exact Or.inr (macro_cross s p q hpq)

theorem cap_packages_disjoint (s : CapAssembly.Setup frame)
    {p q : ZLabel frame × YLabel frame} (hne : p ≠ q) (Y : ℝ) :
    Disjoint ((capTerminal s p).package (width (V := V)) Y)
      ((capTerminal s q).package (width (V := V)) Y) :=
  s.yCapTerminal_packages_disjoint p.1.val q.1.val p.2.val q.2.val
    p.2.property q.2.property (pair_values_ne hne)
    (width_bounds (V := V)).1 (width_bounds (V := V)).2

theorem macro_packages_disjoint (s : CapAssembly.Setup frame)
    {p q : YLabel frame} (hne : p ≠ q) (Y : ℝ) :
    Disjoint ((macroTerminal s p).package (width (V := V)) Y)
      ((macroTerminal s q).package (width (V := V)) Y) :=
  RouteLow.macro_packages_disjoint (s.axisMin .x) (s.axisMin .z)
    (s.index p.val) (s.index q.val) (macro_index_ne s hne) Y

#print axioms poles_separated
#print axioms cross
#print axioms cap_packages_disjoint
#print axioms macro_packages_disjoint

end
end RouteY
end BlockGeom
end Conj1
