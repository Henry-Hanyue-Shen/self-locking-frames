import Mathlib
import Conj1.Routing
import Conj1.GlueGeomRouting

/-!
# Finite actual terminal families to Fable's general routing theorem

The input consists of explicit coordinates and proved numerical inequalities.
Sorting is performed here. No connected route, Profile, Design, collision,
mask or extraction conclusion occurs in the input fields.
-/

namespace Conj1
namespace BlockGeom
namespace RoutingInput

noncomputable section

structure Terminal where
  bottom : Prop
  finite : Prop
  pole : ℝ
  gateX : ℝ
  level : ℝ
  radius : ℝ
  length : ℝ

def Terminal.lead (d : Terminal) (w Y : ℝ) : Set (ℝ × ℝ) :=
  Routing.lLead (fun _ : Fin 1 => d.pole) (fun _ => d.gateX)
    (fun _ => d.level) w Y 0

def Terminal.obstacle (d : Terminal) (w : ℝ) : Set (ℝ × ℝ) :=
  Routing.tOb (fun _ : Fin 1 => d.bottom) (fun _ => d.finite)
    (fun _ => d.pole) (fun _ => d.gateX) (fun _ => d.level)
    (fun _ => d.radius) (fun _ => d.length) w 0

def Terminal.gate (d : Terminal) (w : ℝ) : Set (ℝ × ℝ) :=
  Routing.tGate (fun _ : Fin 1 => d.bottom) (fun _ => d.pole)
    (fun _ => d.gateX) (fun _ => d.level) w 0

def Terminal.package (d : Terminal) (w Y : ℝ) : Set (ℝ × ℝ) :=
  d.lead w Y ∪ d.obstacle w

structure Family (T L : Type*) where
  terminal : T → Terminal
  label : T → L
  core : T → Prop
  width : ℝ
  floor : ℝ
  left : ℝ
  right : ℝ
  top : ℝ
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
  above_floor : ∀ i, floor < (terminal i).level-width
  strip_above_floor : ∀ i, ¬ (terminal i).bottom → floor < (terminal i).level-(terminal i).radius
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
  packages_disjoint : ∀ e, ¬ core e → ∀ i, i ≠ e →
    Disjoint ((terminal e).package width floor) ((terminal i).package width floor)
  interior_bounds : ∀ e, ¬ core e → ∀ p ∈ (terminal e).package width floor,
    left < p.1 ∧ p.1 < right ∧ p.2 < top
  left_bound : ∀ i, left ≤ (terminal i).pole-width
  right_bound : ∀ i, (terminal i).gateX ≤ right
  top_bound : ∀ i, (terminal i).level+width ≤ top

structure Routed {T L : Type*} (d : Family T L) where
  profile : L → Profile
  lead_subset : ∀ i, GlueGeom.routingPlane ⁻¹' (d.terminal i).lead d.width d.floor ⊆
    (profile (d.label i)).carrier
  gate_subset : ∀ i, GlueGeom.routingPlane ⁻¹' (d.terminal i).gate d.width ⊆
    (profile (d.label i)).carrier
  disjoint : ∀ a b, a ≠ b → Disjoint (profile a).carrier (profile b).carrier
  through_gate : ∀ a i, (profile a).carrier ∩
    (GlueGeom.routingPlane ⁻¹' (d.terminal i).obstacle d.width) ⊆
      GlueGeom.routingPlane ⁻¹' (d.terminal i).gate d.width
  foreign_obstacle : ∀ a i, a ≠ d.label i → Disjoint (profile a).carrier
    (GlueGeom.routingPlane ⁻¹' (d.terminal i).obstacle d.width)
  domain : ∀ a, (profile a).carrier ⊆ GlueGeom.routingPlane ⁻¹'
    Routing.rect d.left d.right (d.floor-2) d.top

/- -/
theorem Family.routed_nonempty {T L : Type*} [Fintype T] (d : Family T L) :
    Nonempty (Routed d) := by
  classical
  have hinj : Function.Injective (fun i => (d.terminal i).pole) := by
    intro i j he
    by_contra hne
    rcases d.poles_separated i j hne with h | h <;> linarith [d.width_pos]
  let rel : T → T → Prop := fun i j => (d.terminal i).pole ≤ (d.terminal j).pole
  letI : IsTotal T rel := ⟨fun i j => le_total _ _⟩
  letI : IsTrans T rel := ⟨fun i j k hij hjk => le_trans hij hjk⟩
  letI : IsAntisymm T rel := ⟨fun i j hij hji => hinj (le_antisymm hij hji)⟩
  let ls : List T := (Finset.univ : Finset T).sort rel
  have hnd : ls.Nodup := Finset.sort_nodup _ _
  have hs : ls.Pairwise rel := Finset.pairwise_sort _ _
  have hc (i : T) : i ∈ ls := by simp [ls]
  let e : Fin ls.length → T := ls.get
  have he_surj : Function.Surjective e := fun i => List.mem_iff_get.mp (hc i)
  have he_inj : Function.Injective e := by
    intro i j he
    apply Fin.ext
    calc
      i.val = ls.idxOf (e i) := (List.get_idxOf hnd i).symm
      _ = ls.idxOf (e j) := congrArg ls.idxOf he
      _ = j.val := List.get_idxOf hnd j
  have hslots (i j : Fin ls.length) (hij : i < j) :
      (d.terminal (e i)).pole+2*d.width < (d.terminal (e j)).pole := by
    have hle := List.pairwise_iff_get.mp hs i j hij
    have hne : e i ≠ e j := fun h => (ne_of_lt hij) (he_inj h)
    rcases d.poles_separated (e i) (e j) hne with h | h
    · exact h
    · change (d.terminal (e i)).pole ≤ (d.terminal (e j)).pole at hle
      linarith [d.width_pos]
  obtain ⟨delta, hdelta, C, hrect, hfat, hconn, hempty, hdisj, hlead, hgate,
      hown, hforeign, havoid, hdomain, hregion, hsep, hsepR⟩ :=
    Routing.routing_for_glue_general_of_disjoint (k := 0)
      (fun i => d.label (e i)) (fun i => (d.terminal (e i)).bottom)
      (fun i => (d.terminal (e i)).finite) (fun i => d.core (e i))
      (fun i => (d.terminal (e i)).pole) (fun i => (d.terminal (e i)).gateX)
      (fun i => (d.terminal (e i)).level) (fun i => (d.terminal (e i)).radius)
      (fun i => (d.terminal (e i)).length)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
      d.width 1 d.floor d.left d.right (d.floor-2) d.top d.width_pos one_pos hslots
      (by
        intro i j k l hi hj hk hl hij hjk hkl hik hjl
        exact d.core_word (e i) (e j) (e k) (e l) hi hj hk hl
          (by linarith [hslots i j hij, d.width_pos])
          (by linarith [hslots j k hjk, d.width_pos])
          (by linarith [hslots k l hkl, d.width_pos]) hik hjl)
      (by
        intro i hi
        obtain ⟨hf, hr, hl, g, hg, hgl⟩ := d.box (e i) hi
        obtain ⟨j, rfl⟩ := he_surj g
        exact ⟨hf,hr,hl,j,hg,hgl⟩)
      (fun i => d.above_floor (e i)) (fun i => d.strip_above_floor (e i))
      (fun i => d.gate_right (e i)) (fun i => d.bottom_gate (e i))
      (fun i => d.left_gate (e i))
      (fun i j hij hne => d.cross (e i) (e j)
        (by linarith [hslots i j hij, d.width_pos]) hne)
      (fun i j hne => d.obstacle_clear (e i) (e j) (fun h => hne (he_inj h)))
      (fun i j => j.elim0) (fun j => j.elim0)
      (fun i hi j hne => d.packages_disjoint (e i) hi (e j) (fun h => hne (he_inj h)))
      (fun i hi j => j.elim0) (fun i hi => d.interior_bounds (e i) hi)
      (fun i => d.left_bound (e i)) (fun i => d.right_bound (e i))
      (by linarith) (fun i => d.top_bound (e i))
  have hrepr (a : L) : ∃ i, d.label (e i) = a := by
    obtain ⟨i, hi⟩ := d.represented a
    obtain ⟨j, rfl⟩ := he_surj i
    exact ⟨j,hi⟩
  have hne (a : L) : (C a).Nonempty := (hconn a (hrepr a)).nonempty
  let profile : L → Profile := fun a => GlueGeom.routingProfile (hrect a) (hfat a) (hne a)
  have hcarrier (a : L) : (profile a).carrier = GlueGeom.routingPlane ⁻¹' C a :=
    GlueGeom.routingProfile_carrier (hrect a) (hfat a) (hne a)
  refine ⟨{
    profile := profile
    lead_subset := ?_
    gate_subset := ?_
    disjoint := ?_
    through_gate := ?_
    foreign_obstacle := ?_
    domain := ?_ }⟩
  · intro i p hp
    obtain ⟨j,rfl⟩ := he_surj i
    rw [hcarrier]
    exact hlead j hp
  · intro i p hp
    obtain ⟨j,rfl⟩ := he_surj i
    rw [hcarrier]
    exact hgate j hp
  · intro a b hab
    rw [hcarrier,hcarrier]
    exact (hdisj a b hab).preimage _
  · intro a i p hp
    obtain ⟨j,rfl⟩ := he_surj i
    rw [hcarrier] at hp
    exact hown a j hp
  · intro a i hai
    obtain ⟨j,rfl⟩ := he_surj i
    rw [hcarrier]
    exact (hforeign a j hai).preimage _
  · intro a p hp
    rw [hcarrier] at hp
    exact hdomain a hp

#print axioms Family.routed_nonempty

end
end RoutingInput
end BlockGeom
end Conj1
