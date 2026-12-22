import Mathlib
import Conj1.BlockGeomRouteXData
import Conj1.BlockGeomRoutingInput

/-! Pairwise numerical geometry for the complete actual X-terminal family. -/

namespace Conj1
namespace BlockGeom
namespace RouteX

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def terminal (s : CapAssembly.Setup frame) : TerminalIndex frame → RoutingInput.Terminal
  | .inl p =>
    let d := capTerminal s p
    ⟨d.isBottom, d.finite, d.pole, d.gateX (width (V := V)),
      d.level (width (V := V)), d.radius, d.length⟩
  | .inr p =>
    let d := xyTerminal s p
    ⟨False, d.finite, d.pole, d.gateX, d.level, d.radius, d.length⟩

@[simp] theorem terminal_pole (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    (terminal s t).pole = pole s t := by cases t <;> rfl

@[simp] theorem terminal_gateX (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    (terminal s t).gateX = gateX s t := by cases t <;> rfl

@[simp] theorem terminal_level (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    (terminal s t).level = level s t := by cases t <;> rfl

@[simp] theorem terminal_radius (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    (terminal s t).radius = radius s t := by cases t <;> rfl

@[simp] theorem terminal_length (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    (terminal s t).length = length s t := by cases t <;> rfl

@[simp] theorem terminal_bottom (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    (terminal s t).bottom ↔ isB s t := by
  cases t with
  | inl p => exact cap_isB s p
  | inr p => rfl

@[simp] theorem terminal_finite (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    (terminal s t).finite ↔ fin s t := by
  cases t with
  | inl p => exact not_congr (cap_isB s p)
  | inr p => simp [terminal, xyTerminal, RouteLow.xyTerminal, fin, isB]

@[simp] theorem terminal_package (s : CapAssembly.Setup frame) (Y : ℝ)
    (t : TerminalIndex frame) :
    (terminal s t).package (width (V := V)) Y = package s Y t := by
  cases t <;> rfl

theorem pair_values_ne {A B : V → Prop} {p q : Subtype A × Subtype B}
    (hne : p ≠ q) : p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val := by
  by_cases h1 : p.1.val = q.1.val
  · right
    intro h2
    exact hne (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
  · exact Or.inl h1

theorem xy_index_ne (s : CapAssembly.Setup frame) {p q : YLabel frame × XLabel frame}
    (hne : p ≠ q) :
    (s.index p.2.val, s.index p.1.val) ≠ (s.index q.2.val, s.index q.1.val) := by
  intro he
  apply hne
  exact Prod.ext (Subtype.ext (s.index.injective (congrArg Prod.snd he)))
    (Subtype.ext (s.index.injective (congrArg Prod.fst he)))

theorem cap_rows_gap (s : CapAssembly.Setup frame) {p q : ZLabel frame × XLabel frame}
    (hne : p ≠ q) :
    (capTerminal s p).row+8 ≤ (capTerminal s q).row ∨
      (capTerminal s q).row+8 ≤ (capTerminal s p).row := by
  rcases s.xRows_separated_ten p.1.val q.1.val p.2.val q.2.val
    p.2.property q.2.property (pair_values_ne hne) with h | h
  · left
    change (s.xPort p.1.val p.2.val p.2.property).eta+8 ≤
      (s.xPort q.1.val q.2.val q.2.property).eta
    linarith
  · right
    change (s.xPort q.1.val q.2.val q.2.property).eta+8 ≤
      (s.xPort p.1.val p.2.val p.2.property).eta
    linarith

theorem cap_poles_separated (s : CapAssembly.Setup frame)
    {p q : ZLabel frame × XLabel frame} (hne : p ≠ q) :
    (capTerminal s p).pole+2*width (V := V) < (capTerminal s q).pole ∨
      (capTerminal s q).pole+2*width (V := V) < (capTerminal s p).pole := by
  have hw := width_bounds (V := V)
  rcases cap_rows_gap s hne with h | h
  · exact Or.inl ((capTerminal s p).poles_ordered _ hw.1 hw.2 h).1
  · exact Or.inr ((capTerminal s q).poles_ordered _ hw.1 hw.2 h).1

theorem xy_poles_separated (s : CapAssembly.Setup frame)
    {p q : YLabel frame × XLabel frame} (hne : p ≠ q) :
    (xyTerminal s p).pole+2*width (V := V) < (xyTerminal s q).pole ∨
      (xyTerminal s q).pole+2*width (V := V) < (xyTerminal s p).pole := by
  have hn : RouteLow.pairIndex (s.index p.2.val) (s.index p.1.val) ≠
      RouteLow.pairIndex (s.index q.2.val) (s.index q.1.val) :=
    fun he => xy_index_ne s hne (RouteLow.pairIndex_injective he)
  rcases lt_or_gt_of_ne hn with h | h
  · exact Or.inr (RouteLow.poles_reverse_separated _ h)
  · exact Or.inl (RouteLow.poles_reverse_separated _ h)

theorem cap_left_of_xy (s : CapAssembly.Setup frame)
    (p : ZLabel frame × XLabel frame) (q : YLabel frame × XLabel frame) :
    (capTerminal s p).pole+2*width (V := V) < (xyTerminal s q).pole ∧
      (capTerminal s p).gateX (width (V := V)) <
        (xyTerminal s q).pole-width (V := V) := by
  have hw := width_bounds (V := V)
  have hc := (capTerminal s p).horizontal_bounds hw.1 hw.2
  have hr := s.xRow_far_left p.1.val p.2.val p.2.property
  have hx := RouteLow.pole_bounds (s.axisMin .y)
    (RouteLow.pairIndex_lt (s.index q.2.val) (s.index q.1.val))
  change (capTerminal s p).row+2 < s.axisMin .y-80 at hr
  change s.axisMin .y-20 < (xyTerminal s q).pole ∧
    (xyTerminal s q).pole < s.axisMin .y-19 at hx
  constructor <;> linarith [hc.2.1, hc.2.2.2.1, hx.1]

theorem poles_separated (s : CapAssembly.Setup frame) (p q : TerminalIndex frame)
    (hne : p ≠ q) : pole s p+2*width (V := V) < pole s q ∨
      pole s q+2*width (V := V) < pole s p := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact cap_poles_separated s (fun he => hne (congrArg Sum.inl he))
    | inr q => exact Or.inl (cap_left_of_xy s p q).1
  | inr p =>
    cases q with
    | inl q => exact Or.inr (cap_left_of_xy s q p).1
    | inr q => exact xy_poles_separated s (fun he => hne (congrArg Sum.inr he))

theorem xy_cross (s : CapAssembly.Setup frame) (p q : YLabel frame × XLabel frame)
    (hpq : (xyTerminal s p).pole < (xyTerminal s q).pole) :
    (xyTerminal s q).level+2*width (V := V) < (xyTerminal s p).level := by
  have hw := width_bounds (V := V)
  have hi : RouteLow.pairIndex (s.index q.2.val) (s.index q.1.val) <
      RouteLow.pairIndex (s.index p.2.val) (s.index p.1.val) := by
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.mp hn) with h | h
    · have hrev := RouteLow.poles_reverse_separated (s.axisMin .y)
        (N := Fintype.card V * Fintype.card V) h
      change (xyTerminal s q).pole+2*width (V := V) < (xyTerminal s p).pole at hrev
      linarith [hw.1]
    · have hpole : (xyTerminal s p).pole = (xyTerminal s q).pole :=
        congrArg (RouteLow.pole (s.axisMin .y) (Fintype.card V * Fintype.card V)) h
      linarith
  have hh := RouteLow.height_increases_ten (s.axisMin .z)
    (s.index q.2.val) (s.index q.1.val) (s.index p.2.val) (s.index p.1.val) hi
  change (xyTerminal s q).level+10 ≤ (xyTerminal s p).level at hh
  linarith [hw.2]

/-- The actual stronger cross condition holds even for equal labels. -/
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
    | inr q => exact Or.inl (cap_left_of_xy s p q).2
  | inr p =>
    cases q with
    | inl q =>
      have hr := (cap_left_of_xy s q p).1
      change (xyTerminal s p).pole < (capTerminal s q).pole at hpq
      exact False.elim (by linarith [hw.1])
    | inr q => exact Or.inr (xy_cross s p q hpq)

theorem cap_packages_disjoint (s : CapAssembly.Setup frame)
    {p q : ZLabel frame × XLabel frame} (hne : p ≠ q) (Y : ℝ) :
    Disjoint ((capTerminal s p).package (width (V := V)) Y)
      ((capTerminal s q).package (width (V := V)) Y) :=
  s.xCapTerminal_packages_disjoint p.1.val q.1.val p.2.val q.2.val
    p.2.property q.2.property (pair_values_ne hne)
    (width_bounds (V := V)).1 (width_bounds (V := V)).2

theorem xy_packages_disjoint (s : CapAssembly.Setup frame)
    {p q : YLabel frame × XLabel frame} (hne : p ≠ q) (Y : ℝ) :
    Disjoint ((xyTerminal s p).package (width (V := V)) Y)
      ((xyTerminal s q).package (width (V := V)) Y) :=
  RouteLow.xy_packages_disjoint (s.axisMin .y) (s.axisMin .z) _ _
    (s.index p.2.val) (s.index p.1.val) (s.index q.2.val) (s.index q.1.val)
    (s.min_le_support .y p.1.val p.1.property)
    (s.min_le_support .y q.1.val q.1.property) (xy_index_ne s hne) Y

#print axioms poles_separated
#print axioms cross
#print axioms cap_packages_disjoint
#print axioms xy_packages_disjoint

end
end RouteX
end BlockGeom
end Conj1
