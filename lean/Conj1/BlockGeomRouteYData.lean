import Mathlib
import Conj1.BlockGeomRouteCaps
import Conj1.BlockGeomRouteLow
import Conj1.BlockGeomRoutingInput

/-!+# Actual Y terminal data and the nested two-core word

Every Y label has one root-cap core and one macroAnchor core. Root poles increase
with the original index; all macroAnchor poles lie to their right and decrease
with that index. Ordinary cap terminals are finite noncores. The virtual
macroAnchor anchor exists even for a label with no XY edge; it adds no plate.
-/

namespace Conj1
namespace BlockGeom
namespace RouteY

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev YLabel (frame : EndpointFrame V) := {y : V // (frame.rectangle y).normal = .y}
abbrev ZLabel (frame : EndpointFrame V) := {z : V // (frame.rectangle z).normal = .z}
abbrev TerminalIndex (frame : EndpointFrame V) :=
  (ZLabel frame × YLabel frame) ⊕ YLabel frame

variable {frame : EndpointFrame V}

def label : TerminalIndex frame → YLabel frame
  | .inl p => p.2
  | .inr y => y

def width : ℝ := RouteLow.channelWidth (Fintype.card V * Fintype.card V)

theorem width_bounds : 0 < width (V := V) ∧ width (V := V) ≤ 1/1000 :=
  RouteLow.channelWidth_bounds _

def capTerminal (s : CapAssembly.Setup frame) (p : ZLabel frame × YLabel frame) :
    RouteCaps.Terminal := s.yCapTerminal p.1.val p.2.val p.2.property

def macroTerminal (s : CapAssembly.Setup frame) (y : YLabel frame) : RouteLow.Terminal :=
  RouteLow.macroTerminal (s.axisMin .x) (s.axisMin .z) (s.index y.val)

def isB (s : CapAssembly.Setup frame) : TerminalIndex frame → Prop
  | .inl p => p.1.val = s.key
  | .inr _ => False

def core (s : CapAssembly.Setup frame) : TerminalIndex frame → Prop
  | .inl p => p.1.val = s.key
  | .inr _ => True

def fin (s : CapAssembly.Setup frame) (t : TerminalIndex frame) : Prop := ¬ core s t

instance core_decidable (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    Decidable (core s t) := by
  classical
  unfold core
  split <;> infer_instance

def pole (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).pole
  | .inr y => (macroTerminal s y).pole

def gateX (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).gateX (width (V := V))
  | .inr y => (macroTerminal s y).gateX

def level (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).level (width (V := V))
  | .inr y => (macroTerminal s y).level

def radius (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).radius
  | .inr y => (macroTerminal s y).radius

def length (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).length
  | .inr y => (macroTerminal s y).length

def terminal (s : CapAssembly.Setup frame) (t : TerminalIndex frame) : RoutingInput.Terminal where
  bottom := isB s t
  finite := fin s t
  pole := pole s t
  gateX := gateX s t
  level := level s t
  radius := radius s t
  length := length s t

def package (s : CapAssembly.Setup frame) (Y : ℝ) : TerminalIndex frame → Set (ℝ × ℝ)
  | .inl p => (capTerminal s p).package (width (V := V)) Y
  | .inr y => (macroTerminal s y).package (width (V := V)) Y

def anchor (s : CapAssembly.Setup frame) (y : YLabel frame) : TerminalIndex frame :=
  .inl (⟨s.key, s.key_normal⟩, y)

def macroAnchor (y : YLabel frame) : TerminalIndex frame := .inr y

@[simp] theorem anchor_core (s : CapAssembly.Setup frame) (y : YLabel frame) :
    core s (anchor s y) := rfl

@[simp] theorem macro_core (s : CapAssembly.Setup frame) (y : YLabel frame) :
    core s (macroAnchor y) := trivial

@[simp] theorem anchor_label (s : CapAssembly.Setup frame) (y : YLabel frame) :
    label (anchor s y) = y := rfl

@[simp] theorem macro_label (y : YLabel frame) : label (macroAnchor y) = y := rfl

theorem core_cases (s : CapAssembly.Setup frame) {t : TerminalIndex frame}
    (ht : core s t) : t = anchor s (label t) ∨ t = macroAnchor (label t) := by
  cases t with
  | inl p =>
    left
    apply congrArg Sum.inl
    apply Prod.ext
    · exact Subtype.ext ht
    · rfl
  | inr y => exact Or.inr rfl

theorem core_fiber (s : CapAssembly.Setup frame) (y : YLabel frame)
    (t : TerminalIndex frame) :
    (core s t ∧ label t = y) ↔ t = anchor s y ∨ t = macroAnchor y := by
  constructor
  · rintro ⟨ht, he⟩
    simpa only [he] using core_cases s ht
  · rintro (rfl | rfl) <;> simp

theorem same_label_core (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    ∃ g, core s g ∧ label g = label t :=
  ⟨anchor s (label t), anchor_core s _, rfl⟩

theorem cap_isB (s : CapAssembly.Setup frame) (p : ZLabel frame × YLabel frame) :
    (capTerminal s p).isBottom ↔ isB s (.inl p) := by
  by_cases hp : p.1.val = s.key <;>
    simp [capTerminal, CapAssembly.Setup.yCapTerminal, RouteCaps.Terminal.isBottom, isB, hp]

theorem terminal_package (s : CapAssembly.Setup frame) (t : TerminalIndex frame) (Y : ℝ) :
    (terminal s t).package (width (V := V)) Y = package s Y t := by
  cases t with
  | inl p =>
    by_cases hp : p.1.val = s.key <;>
      simp [terminal, RoutingInput.Terminal.package, RoutingInput.Terminal.lead,
        RoutingInput.Terminal.obstacle, package, RouteCaps.Terminal.package,
        RouteCaps.Terminal.lead, RouteCaps.Terminal.obstacle,
        pole, gateX, level, radius, length, isB, fin, core, capTerminal,
        CapAssembly.Setup.yCapTerminal, RouteCaps.Terminal.isBottom,
        RouteCaps.Terminal.finite, hp]
  | inr y =>
    simp [terminal, RoutingInput.Terminal.package, RoutingInput.Terminal.lead,
      RoutingInput.Terminal.obstacle, package, RouteLow.Terminal.package,
      RouteLow.Terminal.lead, RouteLow.Terminal.obstacle,
      pole, gateX, level, radius, length, isB, fin, core,
      macroTerminal, RouteLow.macroTerminal]

theorem cap_before_macro (s : CapAssembly.Setup frame)
    (p : ZLabel frame × YLabel frame) (y : YLabel frame) :
    pole s (.inl p)+2*width (V := V) < pole s (macroAnchor y) := by
  have hw := width_bounds (V := V)
  have hp := (capTerminal s p).horizontal_bounds hw.1 hw.2
  have hrow := s.yColumn_far_left p.1.val p.2.val p.2.property
  have hmacro := (RouteLow.pole_bounds (s.axisMin .x) (s.index y.val).isLt).1
  change (capTerminal s p).pole+2*width (V := V) <
    RouteLow.pole (s.axisMin .x) (Fintype.card V) (s.index y.val).val
  change (s.yPort p.1.val p.2.val p.2.property).xi+2 < s.axisMin .x-80 at hrow
  change (capTerminal s p).row+2 < s.axisMin .x-80 at hrow
  linarith [hp.2.1, hw.2]

theorem anchor_before_macro (s : CapAssembly.Setup frame) (y z : YLabel frame) :
    pole s (anchor s y) < pole s (macroAnchor z) := by
  have h := cap_before_macro s (⟨s.key, s.key_normal⟩, y) z
  change pole s (anchor s y)+2*width (V := V) < pole s (macroAnchor z) at h
  linarith [(width_bounds (V := V)).1]

theorem anchor_pole (s : CapAssembly.Setup frame) (y : YLabel frame) :
    pole s (anchor s y) = (s.yPort s.key y.val y.property).xi := by
  simp [pole, anchor, capTerminal, CapAssembly.Setup.yCapTerminal, RouteCaps.Terminal.pole]

theorem anchor_order (s : CapAssembly.Setup frame) (a b : YLabel frame) :
    pole s (anchor s a) < pole s (anchor s b) ↔ s.index a.val < s.index b.val := by
  rw [anchor_pole, anchor_pole, s.yPort_column s.key a.val a.property,
    s.yPort_column s.key b.val b.property]
  constructor
  · intro h
    have hh : ((s.index a.val).val : ℝ) < (s.index b.val).val := by linarith
    change (s.index a.val).val < (s.index b.val).val
    exact_mod_cast hh
  · intro h
    have hval : (s.index a.val).val < (s.index b.val).val := h
    have hh : ((s.index a.val).val : ℝ) < (s.index b.val).val := by exact_mod_cast hval
    linarith

theorem macro_order (s : CapAssembly.Setup frame) (a b : YLabel frame) :
    pole s (macroAnchor a) < pole s (macroAnchor b) ↔ s.index b.val < s.index a.val := by
  change RouteLow.pole (s.axisMin .x) (Fintype.card V) (s.index a.val).val <
    RouteLow.pole (s.axisMin .x) (Fintype.card V) (s.index b.val).val ↔ _
  have hw := (RouteLow.channelWidth_bounds (Fintype.card V)).1
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.mp hn) with hab | hab
    · have hg := RouteLow.poles_reverse_separated (N := Fintype.card V) (s.axisMin .x) hab
      linarith
    · rw [hab] at h
      exact (lt_irrefl _ h)
  · intro h
    have hg := RouteLow.poles_reverse_separated (N := Fintype.card V) (s.axisMin .x) h
    linarith

/-- Two increasing occurrences of the same core label are necessarily its
root followed by its macroAnchor. This proves the core word from actual pole order. -/
theorem increasing_same_label (s : CapAssembly.Setup frame) {p q : TerminalIndex frame}
    (hp : core s p) (hq : core s q) (hlt : pole s p < pole s q)
    (he : label p = label q) : p = anchor s (label p) ∧ q = macroAnchor (label p) := by
  rcases core_cases s hp with hp | hp <;> rcases core_cases s hq with hq | hq
  · have heq : p = q := hp.trans ((congrArg (anchor s) he).trans hq.symm)
    exact False.elim ((ne_of_lt hlt) (congrArg (pole s) heq))
  · exact ⟨hp, hq.trans (congrArg macroAnchor he.symm)⟩
  · have hrev := anchor_before_macro s (label q) (label p)
    have hpp := congrArg (pole s) hp
    have hqq := congrArg (pole s) hq
    linarith
  · have heq : p = q := hp.trans ((congrArg macroAnchor he).trans hq.symm)
    exact False.elim ((ne_of_lt hlt) (congrArg (pole s) heq))

theorem core_word (s : CapAssembly.Setup frame) (i j k l : TerminalIndex frame)
    (hi : core s i) (hj : core s j) (hk : core s k) (hl : core s l)
    (hij : pole s i < pole s j) (hjk : pole s j < pole s k)
    (hkl : pole s k < pole s l)
    (hik : label i = label k) (hjl : label j = label l) : label i = label j := by
  obtain ⟨hia, hkm⟩ := increasing_same_label s hi hk (lt_trans hij hjk) hik
  obtain ⟨hja, hlm⟩ := increasing_same_label s hj hl (lt_trans hjk hkl) hjl
  have ha : pole s (anchor s (label i)) < pole s (anchor s (label j)) := by
    linarith [congrArg (pole s) hia, congrArg (pole s) hja]
  have hb : pole s (macroAnchor (label i)) < pole s (macroAnchor (label j)) := by
    linarith [congrArg (pole s) hkm, congrArg (pole s) hlm]
  have hab := (anchor_order s (label i) (label j)).mp ha
  have hba := (macro_order s (label i) (label j)).mp hb
  exact False.elim (lt_asymm hab hba)

theorem finite_box (s : CapAssembly.Setup frame) (t : TerminalIndex frame)
    (ht : ¬ core s t) :
    fin s t ∧ width (V := V) ≤ radius s t ∧ 0 ≤ length s t ∧
      ∃ g, core s g ∧ label g = label t := by
  refine ⟨ht, ?_, ?_, same_label_core s t⟩
  · have hw := (width_bounds (V := V)).2
    cases t with
    | inl p =>
      have hp : p.1.val ≠ s.key := ht
      simp only [radius, capTerminal, CapAssembly.Setup.yCapTerminal,
        if_neg hp, RouteCaps.Terminal.radius]
      linarith
    | inr y => exact False.elim (ht trivial)
  · cases t with
    | inl p =>
      have hp : p.1.val ≠ s.key := ht
      simp [length, capTerminal, CapAssembly.Setup.yCapTerminal,
        hp, RouteCaps.Terminal.length]
    | inr y => exact False.elim (ht trivial)

theorem bottom_gate (s : CapAssembly.Setup frame) (t : TerminalIndex frame)
    (ht : isB s t) : gateX s t = pole s t + width (V := V) := by
  cases t with
  | inl p =>
    have hp : p.1.val = s.key := ht
    simp [gateX, pole, capTerminal, CapAssembly.Setup.yCapTerminal, hp,
      RouteCaps.Terminal.gateX, RouteCaps.Terminal.pole]
  | inr y => exact False.elim ht

theorem left_gate (s : CapAssembly.Setup frame) (t : TerminalIndex frame)
    (ht : ¬ isB s t) : pole s t + width (V := V) < gateX s t := by
  have hw := (width_bounds (V := V)).2
  cases t with
  | inl p =>
    have hp : p.1.val ≠ s.key := ht
    simp only [gateX, pole, capTerminal, CapAssembly.Setup.yCapTerminal, if_neg hp,
      RouteCaps.Terminal.gateX, RouteCaps.Terminal.pole]
    linarith
  | inr y =>
    have hp := (RouteLow.pole_bounds (s.axisMin .x) (s.index y.val).isLt).2
    change RouteLow.pole (s.axisMin .x) (Fintype.card V) (s.index y.val).val +
      width (V := V) < s.axisMin .x-2-1/5
    linarith

theorem gate_after_pole (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    pole s t + width (V := V) ≤ gateX s t := by
  by_cases ht : isB s t
  · exact (bottom_gate s t ht).ge
  · exact (left_gate s t ht).le

#print axioms core_fiber
#print axioms terminal_package
#print axioms cap_before_macro
#print axioms anchor_order
#print axioms macro_order
#print axioms core_word
#print axioms finite_box
#print axioms gate_after_pole

end
end RouteY
end BlockGeom
end Conj1

