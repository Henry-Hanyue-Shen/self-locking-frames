import Mathlib
import Conj1.BlockGeomRoutingInput

/-!
# Explicit finite domain bounds for terminal routing

The floor, left side and top side are chosen from a finite sum of the
absolute values of the actual coordinates. The right side is retained:
this matters for the entire Y profile, which must stay left of the macro.
-/

namespace Conj1
namespace BlockGeom
namespace RoutingInput

noncomputable section

def Terminal.amplitude (d : Terminal) : ℝ :=
  |d.pole| + |d.gateX| + |d.level| + |d.radius| + |d.length|

theorem Terminal.amplitude_nonneg (d : Terminal) : 0 ≤ d.amplitude := by
  unfold Terminal.amplitude
  positivity

def coordinateEnvelope {T : Type*} [Fintype T] (terminal : T → Terminal) (w : ℝ) : ℝ :=
  1 + |w| + ∑ i, (terminal i).amplitude

theorem coordinateEnvelope_bounds {T : Type*} [Fintype T]
    (terminal : T → Terminal) (w : ℝ) :
    0 < coordinateEnvelope terminal w ∧ |w| < coordinateEnvelope terminal w ∧
    ∀ i, |(terminal i).pole| < coordinateEnvelope terminal w ∧
      |(terminal i).gateX| < coordinateEnvelope terminal w ∧
      |(terminal i).level| < coordinateEnvelope terminal w ∧
      |(terminal i).radius| < coordinateEnvelope terminal w ∧
      |(terminal i).length| < coordinateEnvelope terminal w := by
  classical
  have hsum : 0 ≤ ∑ i, (terminal i).amplitude :=
    Finset.sum_nonneg (fun i _ => (terminal i).amplitude_nonneg)
  refine ⟨by unfold coordinateEnvelope; linarith [abs_nonneg w],
    by unfold coordinateEnvelope; linarith, ?_⟩
  intro i
  have hi : (terminal i).amplitude ≤ ∑ j, (terminal j).amplitude :=
    Finset.single_le_sum (fun j _ => (terminal j).amplitude_nonneg) (Finset.mem_univ i)
  unfold Terminal.amplitude at hi
  unfold coordinateEnvelope
  unfold Terminal.amplitude
  have hp := abs_nonneg (terminal i).pole
  have hg := abs_nonneg (terminal i).gateX
  have hv := abs_nonneg (terminal i).level
  have hr := abs_nonneg (terminal i).radius
  have hl := abs_nonneg (terminal i).length
  have hw := abs_nonneg w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Static numerical input, without a domain or any routed material. -/
structure NumericFamily (T L : Type*) where
  terminal : T → Terminal
  label : T → L
  core : T → Prop
  width : ℝ
  right : ℝ
  width_pos : 0 < width
  represented : ∀ a, ∃ i, label i = a
  poles_separated : ∀ i j, i ≠ j →
    (terminal i).pole+2*width < (terminal j).pole ∨
    (terminal j).pole+2*width < (terminal i).pole
  core_word : ∀ i j k l, core i → core j → core k → core l →
    (terminal i).pole < (terminal j).pole →
    (terminal j).pole < (terminal k).pole →
    (terminal k).pole < (terminal l).pole →
    label i = label k → label j = label l → label i = label j
  box : ∀ i, ¬ core i → (terminal i).finite ∧ width ≤ (terminal i).radius ∧
    0 ≤ (terminal i).length ∧ ∃ g, core g ∧ label g = label i
  gate_right : ∀ i, (terminal i).pole+width ≤ (terminal i).gateX
  bottom_gate : ∀ i, (terminal i).bottom → (terminal i).gateX = (terminal i).pole+width
  left_gate : ∀ i, ¬ (terminal i).bottom → (terminal i).pole+width < (terminal i).gateX
  cross : ∀ i j, (terminal i).pole < (terminal j).pole → label i ≠ label j →
    (terminal i).gateX < (terminal j).pole-width ∨
    (terminal j).level+2*width < (terminal i).level
  obstacle_clear : ∀ i j, i ≠ j →
    ((terminal j).bottom →
      (terminal i).gateX < (terminal j).pole-(terminal j).radius ∨
      (terminal j).pole+(terminal j).radius < (terminal i).pole-width ∨
      (terminal i).level < (terminal j).level ∨
      ((terminal j).finite ∧ (terminal j).level+width+(terminal j).length <
        (terminal i).level-width ∧ (terminal i).pole+width <
          (terminal j).pole-(terminal j).radius)) ∧
    (¬ (terminal j).bottom →
      ((terminal i).pole+width < (terminal j).gateX ∨
        (terminal i).level+width < (terminal j).level-(terminal j).radius ∨
        ((terminal j).finite ∧ (terminal j).gateX+(terminal j).length < (terminal i).pole-width)) ∧
      ((terminal i).gateX < (terminal j).gateX ∨
        (terminal i).level+width < (terminal j).level-(terminal j).radius ∨
        (terminal j).level+(terminal j).radius < (terminal i).level-width ∨
        ((terminal j).finite ∧ (terminal j).gateX+(terminal j).length < (terminal i).pole-width)))
  packages_disjoint : ∀ Y e, ¬ core e → ∀ i, i ≠ e →
    Disjoint ((terminal e).package width Y) ((terminal i).package width Y)
  right_gate : ∀ i, (terminal i).gateX < right
  right_obstacle : ∀ i, ¬ core i →
    ((terminal i).bottom → (terminal i).pole+(terminal i).radius < right) ∧
    (¬ (terminal i).bottom → (terminal i).gateX+(terminal i).length < right)

def NumericFamily.envelope {T L : Type*} [Fintype T] (d : NumericFamily T L) : ℝ :=
  coordinateEnvelope d.terminal d.width

theorem NumericFamily.envelope_bounds {T L : Type*} [Fintype T]
    (d : NumericFamily T L) :
    0 < d.envelope ∧ |d.width| < d.envelope ∧
    ∀ i, |(d.terminal i).pole| < d.envelope ∧
      |(d.terminal i).gateX| < d.envelope ∧
      |(d.terminal i).level| < d.envelope ∧
      |(d.terminal i).radius| < d.envelope ∧
      |(d.terminal i).length| < d.envelope :=
  coordinateEnvelope_bounds d.terminal d.width

theorem NumericFamily.package_bounds {T L : Type*} [Fintype T]
    (d : NumericFamily T L) (i : T) (hi : ¬ d.core i) (Y : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ (d.terminal i).package d.width Y) :
    -3*d.envelope < p.1 ∧ p.1 < d.right ∧ p.2 < 3*d.envelope := by
  obtain ⟨hB, hw, ht⟩ := d.envelope_bounds
  obtain ⟨hx, hu, hv, hr, hl⟩ := ht i
  rw [abs_lt] at hw hx hu hv hr hl
  have hfin := (d.box i hi).1
  have hgate := d.gate_right i
  have hright := d.right_gate i
  have hrightO := d.right_obstacle i hi
  change p ∈ (d.terminal i).lead d.width Y ∪ (d.terminal i).obstacle d.width at hp
  rcases hp with hp | hp
  · change p ∈ Routing.lLead _ _ _ _ _ _ at hp
    rw [Routing.lLead, Set.mem_union, Routing.mem_rect, Routing.mem_rect] at hp
    rcases hp with hp | hp
    · exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.2]⟩
    · exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.2]⟩
  · change (d.terminal i).bottom ∧ _ ∨ ¬ (d.terminal i).bottom ∧ _ at hp
    rcases hp with ⟨hb,hxlo,hxhi,hylo,hyhi⟩ | ⟨hb,hxlo,hxhi,hylo,hyhi⟩
    · exact ⟨by linarith, by linarith [hrightO.1 hb], by linarith [hyhi hfin]⟩
    · exact ⟨by linarith, by linarith [hrightO.2 hb, hxhi hfin], by linarith⟩

/-- A completely determined enclosing domain; no geometric existence
assumption is added when converting the numerical family. -/
def NumericFamily.toFamily {T L : Type*} [Fintype T] (d : NumericFamily T L) : Family T L where
  terminal := d.terminal
  label := d.label
  core := d.core
  width := d.width
  floor := -3*d.envelope
  left := -3*d.envelope
  right := d.right
  top := 3*d.envelope
  width_pos := d.width_pos
  represented := d.represented
  poles_separated := d.poles_separated
  core_word := d.core_word
  box := d.box
  above_floor := by
    intro i
    obtain ⟨hB, hw, ht⟩ := d.envelope_bounds
    have hv := (ht i).2.2.1
    rw [abs_lt] at hw hv
    linarith
  strip_above_floor := by
    intro i _
    obtain ⟨hB, hw, ht⟩ := d.envelope_bounds
    have hv := (ht i).2.2.1
    have hr := (ht i).2.2.2.1
    rw [abs_lt] at hv hr
    linarith
  gate_right := d.gate_right
  bottom_gate := d.bottom_gate
  left_gate := d.left_gate
  cross := d.cross
  obstacle_clear := d.obstacle_clear
  packages_disjoint := d.packages_disjoint _
  interior_bounds := fun i hi p hp => d.package_bounds i hi _ hp
  left_bound := by
    intro i
    obtain ⟨hB, hw, ht⟩ := d.envelope_bounds
    have hx := (ht i).1
    rw [abs_lt] at hw hx
    linarith
  right_bound := fun i => (d.right_gate i).le
  top_bound := by
    intro i
    obtain ⟨hB, hw, ht⟩ := d.envelope_bounds
    have hv := (ht i).2.2.1
    rw [abs_lt] at hw hv
    linarith

theorem NumericFamily.routed_nonempty {T L : Type*} [Fintype T]
    (d : NumericFamily T L) : Nonempty (Routed d.toFamily) :=
  d.toFamily.routed_nonempty

#print axioms coordinateEnvelope_bounds
#print axioms NumericFamily.package_bounds
#print axioms NumericFamily.routed_nonempty

end
end RoutingInput
end BlockGeom
end Conj1
