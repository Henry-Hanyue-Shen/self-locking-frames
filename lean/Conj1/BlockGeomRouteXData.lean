import Mathlib
import Conj1.BlockGeomRouteCaps
import Conj1.BlockGeomRouteLow

/-!
# Exact finite terminal data for X-host routing

There is one terminal for every Z-X pair and every Y-X pair. Nonedges supply
only routing terminals and virtual protection holes, never additional plates.
Every X label has exactly one core, its root-Z terminal. Consequently the
core word is nonalternating under every injective enumeration of the terminals.
-/

namespace Conj1
namespace BlockGeom
namespace RouteX

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev XLabel (frame : EndpointFrame V) := {x : V // (frame.rectangle x).normal = .x}
abbrev YLabel (frame : EndpointFrame V) := {y : V // (frame.rectangle y).normal = .y}
abbrev ZLabel (frame : EndpointFrame V) := {z : V // (frame.rectangle z).normal = .z}
abbrev TerminalIndex (frame : EndpointFrame V) :=
  (ZLabel frame × XLabel frame) ⊕ (YLabel frame × XLabel frame)

variable {frame : EndpointFrame V}

def label : TerminalIndex frame → XLabel frame
  | .inl p => p.2
  | .inr p => p.2

def width : ℝ := RouteLow.channelWidth (Fintype.card V * Fintype.card V)

theorem width_bounds : 0 < width (V := V) ∧ width (V := V) ≤ 1/1000 :=
  RouteLow.channelWidth_bounds _

def capTerminal (s : CapAssembly.Setup frame) (p : ZLabel frame × XLabel frame) :
    RouteCaps.Terminal := s.xCapTerminal p.1.val p.2.val p.2.property

def xyTerminal (s : CapAssembly.Setup frame) (p : YLabel frame × XLabel frame) :
    RouteLow.Terminal :=
  RouteLow.xyTerminal (s.axisMin .y) (s.axisMin .z) (frame.rectangle p.1.val).support
    (s.index p.2.val) (s.index p.1.val)

def isB (s : CapAssembly.Setup frame) : TerminalIndex frame → Prop
  | .inl p => p.1.val = s.key
  | .inr _ => False

def fin (s : CapAssembly.Setup frame) (t : TerminalIndex frame) : Prop := ¬ isB s t
def core (s : CapAssembly.Setup frame) (t : TerminalIndex frame) : Prop := isB s t

instance core_decidable (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    Decidable (core s t) := by
  classical
  exact inferInstance

def pole (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).pole
  | .inr p => (xyTerminal s p).pole

def gateX (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).gateX (width (V := V))
  | .inr p => (xyTerminal s p).gateX

def level (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).level (width (V := V))
  | .inr p => (xyTerminal s p).level

def radius (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).radius
  | .inr p => (xyTerminal s p).radius

def length (s : CapAssembly.Setup frame) : TerminalIndex frame → ℝ
  | .inl p => (capTerminal s p).length
  | .inr p => (xyTerminal s p).length

def package (s : CapAssembly.Setup frame) (Y : ℝ) : TerminalIndex frame → Set (ℝ × ℝ)
  | .inl p => (capTerminal s p).package (width (V := V)) Y
  | .inr p => (xyTerminal s p).package (width (V := V)) Y

def anchor (s : CapAssembly.Setup frame) (x : XLabel frame) : TerminalIndex frame :=
  .inl (⟨s.key, s.key_normal⟩, x)

@[simp] theorem anchor_core (s : CapAssembly.Setup frame) (x : XLabel frame) :
    core s (anchor s x) := rfl

@[simp] theorem anchor_label (s : CapAssembly.Setup frame) (x : XLabel frame) :
    label (anchor s x) = x := rfl

theorem core_eq_anchor (s : CapAssembly.Setup frame) {t : TerminalIndex frame}
    (ht : core s t) : t = anchor s (label t) := by
  cases t with
  | inl p =>
    apply congrArg Sum.inl
    apply Prod.ext
    · exact Subtype.ext ht
    · rfl
  | inr p => exact False.elim ht

theorem core_label_injective (s : CapAssembly.Setup frame) {p q : TerminalIndex frame}
    (hp : core s p) (hq : core s q) (he : label p = label q) : p = q := by
  rw [core_eq_anchor s hp, core_eq_anchor s hq, he]

theorem unique_core (s : CapAssembly.Setup frame) (x : XLabel frame) :
    ∃! t : TerminalIndex frame, core s t ∧ label t = x := by
  refine ⟨anchor s x, ⟨anchor_core s x, anchor_label s x⟩, ?_⟩
  intro t ht
  exact core_label_injective s ht.1 (anchor_core s x) ht.2

theorem same_label_core (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    ∃ g, core s g ∧ label g = label t :=
  ⟨anchor s (label t), anchor_core s _, rfl⟩

/-- The hypothesis required by Fable's routing theorem, valid in any order.
No sorting assumption is necessary because each core label occurs once. -/
theorem core_word (s : CapAssembly.Setup frame) {n : ℕ}
    (e : Fin n → TerminalIndex frame) (he : Function.Injective e) :
    ∀ i j k l : Fin n, core s (e i) → core s (e j) → core s (e k) → core s (e l) →
      i < j → j < k → k < l → label (e i) = label (e k) →
      label (e j) = label (e l) → label (e i) = label (e j) := by
  intro i j k l hi _ hk _ hij hjk _ hik _
  have heq : i = k := he (core_label_injective s hi hk hik)
  exact False.elim ((ne_of_lt (lt_trans hij hjk)) heq)

theorem core_word_list (s : CapAssembly.Setup frame) {n : ℕ}
    (e : Fin n → TerminalIndex frame) (he : Function.Injective e) :
    Conj1.NonAlternating (((List.finRange n).filter (fun i => decide (core s (e i)))).map
      (fun i => label (e i))) := by
  classical
  exact (Routing.core_word_iff_list (fun i => label (e i)) (fun i => core s (e i))).mp
    (core_word s e he)

theorem cap_isB (s : CapAssembly.Setup frame) (p : ZLabel frame × XLabel frame) :
    (capTerminal s p).isBottom ↔ isB s (.inl p) := by
  by_cases hp : p.1.val = s.key <;>
    simp [capTerminal, CapAssembly.Setup.xCapTerminal, RouteCaps.Terminal.isBottom, isB, hp]

/-- This is the exact hbox premise, including the positive-width bound. -/
theorem finite_box (s : CapAssembly.Setup frame) (t : TerminalIndex frame)
    (ht : ¬ core s t) :
    fin s t ∧ width (V := V) ≤ radius s t ∧ 0 ≤ length s t ∧
      ∃ g, core s g ∧ label g = label t := by
  refine ⟨ht, ?_, ?_, same_label_core s t⟩
  · have hw := (width_bounds (V := V)).2
    cases t with
    | inl p =>
      have hp : p.1.val ≠ s.key := ht
      simp only [radius, capTerminal, CapAssembly.Setup.xCapTerminal,
        if_neg hp, RouteCaps.Terminal.radius]
      linarith
    | inr p =>
      change width (V := V) ≤ 2
      linarith
  · cases t with
    | inl p =>
      have hp : p.1.val ≠ s.key := ht
      simp [length, capTerminal, CapAssembly.Setup.xCapTerminal,
        hp, RouteCaps.Terminal.length]
    | inr p => change (0 : ℝ) ≤ 4; norm_num

theorem bottom_gate (s : CapAssembly.Setup frame) (t : TerminalIndex frame)
    (ht : isB s t) : gateX s t = pole s t + width (V := V) := by
  cases t with
  | inl p =>
    have hp : p.1.val = s.key := ht
    simp [gateX, pole, capTerminal, CapAssembly.Setup.xCapTerminal, hp,
      RouteCaps.Terminal.gateX, RouteCaps.Terminal.pole]
  | inr p => exact False.elim ht

theorem finite_gate (s : CapAssembly.Setup frame) (t : TerminalIndex frame)
    (ht : ¬ isB s t) : pole s t + width (V := V) < gateX s t := by
  have hw := (width_bounds (V := V)).2
  cases t with
  | inl p =>
    have hp : p.1.val ≠ s.key := ht
    simp only [gateX, pole, capTerminal, CapAssembly.Setup.xCapTerminal, if_neg hp,
      RouteCaps.Terminal.gateX, RouteCaps.Terminal.pole]
    linarith
  | inr p =>
    have hb := s.min_le_support .y p.1.val p.1.property
    have hp := RouteLow.pole_bounds (s.axisMin .y)
      (RouteLow.pairIndex_lt (s.index p.2.val) (s.index p.1.val))
    change RouteLow.pole (s.axisMin .y) (Fintype.card V * Fintype.card V)
      (RouteLow.pairIndex (s.index p.2.val) (s.index p.1.val)) + width (V := V) <
      (frame.rectangle p.1.val).support-2
    linarith [hp.2]

theorem gate_after_pole (s : CapAssembly.Setup frame) (t : TerminalIndex frame) :
    pole s t + width (V := V) ≤ gateX s t := by
  by_cases ht : isB s t
  · exact (bottom_gate s t ht).ge
  · exact (finite_gate s t ht).le

#print axioms unique_core
#print axioms core_word
#print axioms finite_box
#print axioms bottom_gate
#print axioms finite_gate

end
end RouteX
end BlockGeom
end Conj1
