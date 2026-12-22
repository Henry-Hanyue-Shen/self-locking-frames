import Mathlib
import Conj1.Routing
import Conj1.BlockGeomWindows
import Conj1.GlueRoutingApp

/-!
# Explicit private-row cap and root routing terminals

Ordinary cap windows have a left virtual gate at (row-2,c-1/20),
pole row-3, radius 41/20, and horizontal length 4. Root terminals are
the actual upward exclusion strips row ± 2 beginning at c-2, approached
from below at pole row. All separation proofs are horizontal, so no order
or distinctness assumption on cap/root support heights is needed.
-/

namespace Conj1
namespace BlockGeom
namespace RouteCaps

noncomputable section

inductive Kind where
  | capRight | capLeft | root
  deriving DecidableEq

structure Terminal where
  kind : Kind
  row : ℝ
  support : ℝ

def Terminal.isBottom (d : Terminal) : Prop :=
  match d.kind with | .root => True | _ => False

def Terminal.finite (d : Terminal) : Prop := ¬ d.isBottom

def Terminal.pole (d : Terminal) : ℝ :=
  match d.kind with | .root => d.row | _ => d.row-3

def Terminal.gateX (d : Terminal) (w : ℝ) : ℝ :=
  match d.kind with | .root => d.row+w | _ => d.row-2

def Terminal.level (d : Terminal) (w : ℝ) : ℝ :=
  match d.kind with | .root => d.support-2-w | _ => d.support-1/20

def Terminal.radius (d : Terminal) : ℝ :=
  match d.kind with | .root => 2 | _ => 41/20

def Terminal.length (d : Terminal) : ℝ :=
  match d.kind with | .root => 0 | _ => 4

/-- Literal specialization of Fable's terminal obstacle, not a route premise. -/
def Terminal.obstacle (d : Terminal) (w : ℝ) : Set (ℝ × ℝ) :=
  Routing.tOb (fun _ : Fin 1 => d.isBottom) (fun _ => d.finite)
    (fun _ => d.pole) (fun _ => d.gateX w) (fun _ => d.level w)
    (fun _ => d.radius) (fun _ => d.length) w 0

def Terminal.lead (d : Terminal) (w Y : ℝ) : Set (ℝ × ℝ) :=
  Routing.lLead (fun _ : Fin 1 => d.pole) (fun _ => d.gateX w)
    (fun _ => d.level w) w Y 0

def Terminal.gate (d : Terminal) (w : ℝ) : Set (ℝ × ℝ) :=
  Routing.tGate (fun _ : Fin 1 => d.isBottom) (fun _ => d.pole)
    (fun _ => d.gateX w) (fun _ => d.level w) w 0

def Terminal.package (d : Terminal) (w Y : ℝ) : Set (ℝ × ℝ) :=
  d.lead w Y ∪ d.obstacle w

theorem routing_tOb_eq {n : ℕ} (d : Fin n → Terminal) (w : ℝ) (i : Fin n) :
    Routing.tOb (fun i => (d i).isBottom) (fun i => (d i).finite)
      (fun i => (d i).pole) (fun i => (d i).gateX w) (fun i => (d i).level w)
      (fun i => (d i).radius) (fun i => (d i).length) w i = (d i).obstacle w := rfl

theorem routing_lLead_eq {n : ℕ} (d : Fin n → Terminal) (w Y : ℝ) (i : Fin n) :
    Routing.lLead (fun i => (d i).pole) (fun i => (d i).gateX w)
      (fun i => (d i).level w) w Y i = (d i).lead w Y := rfl

theorem routing_tGate_eq {n : ℕ} (d : Fin n → Terminal) (w : ℝ) (i : Fin n) :
    Routing.tGate (fun i => (d i).isBottom) (fun i => (d i).pole)
      (fun i => (d i).gateX w) (fun i => (d i).level w) w i = (d i).gate w := rfl

/-- A single uniform set of numeric bounds for all three actual terminal kinds. -/
theorem Terminal.horizontal_bounds (d : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000) :
    d.row-3 ≤ d.pole ∧ d.pole ≤ d.row ∧ d.row-2 ≤ d.gateX w ∧
    d.gateX w ≤ d.row+1 ∧ d.radius ≤ 3 ∧ d.gateX w+d.length ≤ d.row+3 := by
  cases hk : d.kind <;>
    simp [Terminal.pole, Terminal.gateX, Terminal.radius, Terminal.length, hk] <;>
    (repeat' constructor) <;> linarith

theorem Terminal.obstacle_horizontal (d : Terminal) (w : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ d.obstacle w) : d.row-4 ≤ p.1 ∧ p.1 ≤ d.row+3 := by
  unfold Terminal.obstacle Routing.tOb at hp
  cases hk : d.kind <;>
    simp [Terminal.isBottom, Terminal.finite, Terminal.pole, Terminal.gateX,
      Terminal.level, Terminal.radius, Terminal.length, hk] at hp <;>
    rcases hp with ⟨hlo, hhi, hrest⟩ <;> constructor <;> linarith

theorem Terminal.lead_horizontal (d : Terminal) {w Y : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000) {p : ℝ × ℝ}
    (hp : p ∈ d.lead w Y) : d.row-4 ≤ p.1 ∧ p.1 ≤ d.row+3 := by
  have hb := d.horizontal_bounds hw hs
  unfold Terminal.lead Routing.lLead at hp
  rw [Set.mem_union, Routing.mem_rect, Routing.mem_rect] at hp
  rcases hp with ⟨hlo, hhi, hrest⟩ | ⟨hlo, hhi, hrest⟩ <;>
    constructor <;> linarith [hb.1, hb.2.1, hb.2.2.2.1]

theorem Terminal.package_horizontal (d : Terminal) {w Y : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000) {p : ℝ × ℝ}
    (hp : p ∈ d.package w Y) : d.row-4 ≤ p.1 ∧ p.1 ≤ d.row+3 := by
  rcases hp with hp | hp
  · exact d.lead_horizontal hw hs hp
  · exact d.obstacle_horizontal w hp

/-- Root strips may be unbounded above. Only the proved horizontal bounds
are used, so the arbitrary support heights never enter this argument. -/
theorem Terminal.packages_disjoint (d e : Terminal) {w Y : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000)
    (hgap : d.row+8 ≤ e.row ∨ e.row+8 ≤ d.row) :
    Disjoint (d.package w Y) (e.package w Y) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hb := d.package_horizontal hw hs hp
  have hc := e.package_horizontal hw hs hq
  rcases hgap with hgap | hgap <;> linarith [hb.1, hb.2, hc.1, hc.2]

theorem Terminal.poles_ordered (d e : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000) (hgap : d.row+8 ≤ e.row) :
    d.pole+2*w < e.pole ∧ d.gateX w < e.pole-w := by
  have hd := d.horizontal_bounds hw hs
  have he := e.horizontal_bounds hw hs
  constructor <;> linarith [hd.2.1, hd.2.2.2.1, he.1]

/-- Horizontal alternatives that discharge every terminal obstacle condition
of routing_for_glue_general_of_disjoint, without comparing heights. -/
theorem Terminal.horizontal_clear (d e : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000)
    (hgap : d.row+8 ≤ e.row ∨ e.row+8 ≤ d.row) :
    (d.gateX w < e.pole-e.radius ∧ d.pole+w < e.gateX w ∧
      d.gateX w < e.gateX w) ∨
    (e.pole+e.radius < d.pole-w ∧ e.gateX w+e.length < d.pole-w) := by
  have hd := d.horizontal_bounds hw hs
  have he := e.horizontal_bounds hw hs
  rcases hgap with hgap | hgap
  · left
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [hd.2.1, hd.2.2.2.1, he.1, he.2.2.1, he.2.2.2.2.1]
  · right
    constructor <;>
      linarith [hd.1, he.2.1, he.2.2.2.2.1, he.2.2.2.2.2]

theorem Terminal.numeric_obstacle_clear (d e : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000)
    (hgap : d.row+8 ≤ e.row ∨ e.row+8 ≤ d.row) :
    (e.isBottom → d.gateX w < e.pole-e.radius ∨
      e.pole+e.radius < d.pole-w ∨ d.level w < e.level w ∨
      (e.finite ∧ e.level w+w+e.length < d.level w-w ∧ d.pole+w < e.pole-e.radius)) ∧
    (¬ e.isBottom →
      (d.pole+w < e.gateX w ∨ d.level w+w < e.level w-e.radius ∨
        (e.finite ∧ e.gateX w+e.length < d.pole-w)) ∧
      (d.gateX w < e.gateX w ∨ d.level w+w < e.level w-e.radius ∨
        e.level w+e.radius < d.level w-w ∨
        (e.finite ∧ e.gateX w+e.length < d.pole-w))) := by
  rcases d.horizontal_clear e hw hs hgap with h | h
  · exact ⟨fun _ => Or.inl h.1, fun _ => ⟨Or.inl h.2.1, Or.inl h.2.2⟩⟩
  · refine ⟨fun _ => Or.inr (Or.inl h.1), ?_⟩
    intro hn
    exact ⟨Or.inr (Or.inr ⟨hn, h.2⟩), Or.inr (Or.inr (Or.inr ⟨hn, h.2⟩))⟩

/-- The finite adapters contain only these two rectangles. The first enters
the virtual gate with the corridor width; the second widens inside the hole
to contain the full actual host gate. -/
def stubRect (bottom : Bool) (a c w : ℝ) (hw : 0 < w) (i : Fin 2) : Rect :=
  if bottom then
    if i = 0 then rectangle (a-w) (a+w) (c-2-w) (c-3/2)
      (by linarith) (by linarith)
    else rectangle (a-1/100) (a+1/100) (c-8/5) (c-99/100)
      (by linarith) (by linarith)
  else
    if i = 0 then rectangle (a-2-w) (a-3/2) (c-1/20-w) (c-1/20+w)
      (by linarith) (by linarith)
    else rectangle (a-8/5) (a-99/100) (c-3/50) (c-1/25)
      (by linarith) (by linarith)

theorem stubRect_overlap (bottom : Bool) (a c w : ℝ) (hw : 0 < w) :
    RectOverlap (stubRect bottom a c w hw 0) (stubRect bottom a c w hw 1) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> cases bottom <;> fin_cases j <;>
    norm_num [stubRect, rectangle] <;> linarith

def stubProfile (bottom : Bool) (a c w : ℝ) (hw : 0 < w) : Profile :=
  profileOfChain [stubRect bottom a c w hw 0, stubRect bottom a c w hw 1]
    (by
      simpa using (RectChain.append (RectChain.singleton (stubRect bottom a c w hw 0))
        (stubRect bottom a c w hw 1)
        ⟨_, by simp, Or.inl (stubRect_overlap bottom a c w hw)⟩))

@[simp] theorem stubProfile_rectangles (bottom : Bool) (a c w : ℝ) (hw : 0 < w) :
    (stubProfile bottom a c w hw).rectangles =
      [stubRect bottom a c w hw 0, stubRect bottom a c w hw 1] :=
  profileOfChain_rectangles _ _

theorem mem_stubProfile (bottom : Bool) (a c w : ℝ) (hw : 0 < w) (p : PlanePoint) :
    p ∈ (stubProfile bottom a c w hw).carrier ↔
      p ∈ (stubRect bottom a c w hw 0).closed ∨
      p ∈ (stubRect bottom a c w hw 1).closed := by
  change (∃ r ∈ (stubProfile bottom a c w hw).rectangles, p ∈ r.closed) ↔ _
  rw [stubProfile_rectangles]
  simp

def Terminal.adapter (d : Terminal) (w : ℝ) (hw : 0 < w) : Profile :=
  match d.kind with
  | .capRight => GlueRoutingApp.rightHook d.row (d.support-1/20) 0 w w hw hw (by norm_num)
  | .capLeft => stubProfile false d.row d.support w hw
  | .root => stubProfile true d.row d.support w hw

def Terminal.actualGate (d : Terminal) : Rect :=
  match d.kind with
  | .capRight => ordinaryHostGate .xBeforeZ d.row d.support
  | .capLeft => ordinaryHostGate .yBeforeZ d.row d.support
  | .root => rootHostGate d.row d.support

def Terminal.entry (d : Terminal) (w : ℝ) (hw : 0 < w) : Rect :=
  match d.kind with
  | .root => rectangle (d.row-w) (d.row+w) (d.support-2-w) (d.support-2)
      (by linarith) (by linarith)
  | _ => rectangle (d.row-2-w) (d.row-2) (d.support-1/20-w) (d.support-1/20+w)
      (by linarith) (by linarith)

theorem Terminal.actualGate_subset_adapter (d : Terminal) (w : ℝ) (hw : 0 < w) :
    d.actualGate.closed ⊆ (d.adapter w hw).carrier := by
  intro p hp
  cases hk : d.kind
  · simp only [Terminal.adapter, hk]
    apply GlueRoutingApp.rightHook_contains_gate
    have hp0 := hp 0
    have hp1 := hp 1
    simp only [Terminal.actualGate, hk, ordinaryHostGate, rectangle] at hp0 hp1
    intro j
    constructor <;> fin_cases j <;>
      norm_num [GlueRoutingApp.rightHookRect, GlueRoutingApp.rightHookCoordinates,
        GlueGeom.routingRect] <;> norm_num at hp0 hp1 <;> linarith
  · simp only [Terminal.adapter, hk]
    apply (mem_stubProfile false d.row d.support w hw p).mpr
    right
    have hp0 := hp 0
    have hp1 := hp 1
    norm_num [Terminal.actualGate, hk, ordinaryHostGate, rectangle] at hp0 hp1
    intro j
    constructor <;> fin_cases j <;> norm_num [stubRect, rectangle] <;> linarith
  · simp only [Terminal.adapter, hk]
    apply (mem_stubProfile true d.row d.support w hw p).mpr
    right
    have hp0 := hp 0
    have hp1 := hp 1
    norm_num [Terminal.actualGate, hk, rootHostGate, rectangle] at hp0 hp1
    intro j
    constructor <;> fin_cases j <;> norm_num [stubRect, rectangle] <;> linarith

theorem Terminal.entry_subset_lead (d : Terminal) {w : ℝ} (hw : 0 < w) (Y : ℝ) :
    (d.entry w hw).closed ⊆ GlueGeom.routingPlane ⁻¹' d.lead w Y := by
  intro p hp
  change GlueGeom.routingPlane p ∈ d.lead w Y
  unfold Terminal.lead Routing.lLead
  right
  rw [Routing.mem_rect]
  have hp0 := hp 0
  have hp1 := hp 1
  cases hk : d.kind <;>
    norm_num [Terminal.entry, hk, rectangle] at hp0 hp1 <;>
    simp only [Terminal.pole, Terminal.gateX, Terminal.level, hk,
      GlueGeom.routingPlane_apply, Prod.fst, Prod.snd] <;>
    (repeat' constructor) <;> linarith

theorem Terminal.adapter_overlaps_route (d : Terminal) {w : ℝ} (hw : 0 < w)
    (route : Profile) (hentry : (d.entry w hw).closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (d.adapter w hw).carrier).Nonempty := by
  cases hk : d.kind
  · simp only [Terminal.adapter, hk]
    apply GlueRoutingApp.rightHook_overlaps_route
    simpa only [Terminal.entry, hk, rectangle, GlueGeom.routingRect] using hentry
  · have hov : RectOverlap (d.entry w hw) (stubRect false d.row d.support w hw 0) := by
      rw [rectOverlap_iff]
      intro j
      constructor <;> fin_cases j <;>
        norm_num [Terminal.entry, hk, stubRect, rectangle] <;> linarith
    obtain ⟨p, hp, hq⟩ := rectOverlap_interior hov
    refine ⟨p, interior_mono hentry hp, interior_mono ?_ hq⟩
    intro q hq
    simp only [Terminal.adapter, hk]
    exact (mem_stubProfile false d.row d.support w hw q).mpr (Or.inl hq)
  · have hov : RectOverlap (d.entry w hw) (stubRect true d.row d.support w hw 0) := by
      rw [rectOverlap_iff]
      intro j
      constructor <;> fin_cases j <;>
        norm_num [Terminal.entry, hk, stubRect, rectangle] <;> linarith
    obtain ⟨p, hp, hq⟩ := rectOverlap_interior hov
    refine ⟨p, interior_mono hentry hp, interior_mono ?_ hq⟩
    intro q hq
    simp only [Terminal.adapter, hk]
    exact (mem_stubProfile true d.row d.support w hw q).mpr (Or.inl hq)

theorem Terminal.cap_obstacle_mem (d : Terminal) (hk : d.kind ≠ .root)
    (w : ℝ) {p : PlanePoint}
    (hx : d.row-2 ≤ p 0 ∧ p 0 ≤ d.row+2)
    (hy : d.support-21/10 ≤ p 1 ∧ p 1 ≤ d.support+2) :
    GlueGeom.routingPlane p ∈ d.obstacle w := by
  unfold Terminal.obstacle Routing.tOb
  cases he : d.kind <;>
    simp [Terminal.isBottom, Terminal.finite, Terminal.pole, Terminal.gateX,
      Terminal.level, Terminal.radius, Terminal.length, he] at hk ⊢ <;>
    (repeat' constructor) <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem Terminal.root_obstacle_mem (d : Terminal) (hk : d.kind = .root)
    (w : ℝ) {p : PlanePoint}
    (hx : d.row-2 ≤ p 0 ∧ p 0 ≤ d.row+2) (hy : d.support-2 ≤ p 1) :
    GlueGeom.routingPlane p ∈ d.obstacle w := by
  unfold Terminal.obstacle Routing.tOb
  simp [Terminal.isBottom, Terminal.finite, Terminal.pole, Terminal.gateX,
    Terminal.level, Terminal.radius, Terminal.length, hk]
  exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith⟩

/-- The adapter adds no material outside its own routed lead and virtual
obstacle. The obstacle is only an exclusion region, never actual material. -/
theorem Terminal.adapter_subset_package (d : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000) (Y : ℝ) :
    (d.adapter w hw).carrier ⊆ GlueGeom.routingPlane ⁻¹' d.package w Y := by
  intro p hp
  change GlueGeom.routingPlane p ∈ d.lead w Y ∪ d.obstacle w
  cases hk : d.kind
  · simp only [Terminal.adapter, hk] at hp
    rcases GlueRoutingApp.rightHook_envelope d.row (d.support-1/20) 0 w w hw hw
      (by norm_num) (by norm_num) (by linarith) hp with hb | he
    · right
      apply d.cap_obstacle_mem (by simp [hk]) w ⟨hb.1, hb.2.1⟩
      exact ⟨by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩
    · left
      apply d.entry_subset_lead hw Y
      simp only [Terminal.entry, hk]
      exact mem_rectangle.mpr he
  · simp only [Terminal.adapter, hk] at hp
    rcases (mem_stubProfile false d.row d.support w hw p).mp hp with hp | hp
    · have hp0 := hp 0
      have hp1 := hp 1
      norm_num [stubRect, rectangle] at hp0 hp1
      by_cases hx : d.row-2 ≤ p 0
      · right
        apply d.cap_obstacle_mem (by simp [hk]) w
        · exact ⟨hx, by linarith [hp0.2]⟩
        · constructor <;> linarith [hp1.1, hp1.2]
      · left
        apply d.entry_subset_lead hw Y
        simp only [Terminal.entry, hk]
        apply mem_rectangle.mpr
        exact ⟨by linarith [hp0.1], le_of_not_ge hx,
          by linarith [hp1.1], by linarith [hp1.2]⟩
    · have hp0 := hp 0
      have hp1 := hp 1
      norm_num [stubRect, rectangle] at hp0 hp1
      right
      apply d.cap_obstacle_mem (by simp [hk]) w <;>
        constructor <;> linarith [hp0.1, hp0.2, hp1.1, hp1.2]
  · simp only [Terminal.adapter, hk] at hp
    rcases (mem_stubProfile true d.row d.support w hw p).mp hp with hp | hp
    · have hp0 := hp 0
      have hp1 := hp 1
      norm_num [stubRect, rectangle] at hp0 hp1
      by_cases hy : d.support-2 ≤ p 1
      · right
        apply d.root_obstacle_mem hk w
        · constructor <;> linarith [hp0.1, hp0.2]
        · exact hy
      · left
        apply d.entry_subset_lead hw Y
        simp only [Terminal.entry, hk]
        apply mem_rectangle.mpr
        exact ⟨by linarith [hp0.1], by linarith [hp0.2],
          by linarith [hp1.1], le_of_not_ge hy⟩
    · have hp0 := hp 0
      have hp1 := hp 1
      norm_num [stubRect, rectangle] at hp0 hp1
      right
      apply d.root_obstacle_mem hk w
      · constructor <;> linarith [hp0.1, hp0.2]
      · linarith [hp1.1]

theorem Terminal.adapters_disjoint (d e : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000)
    (hgap : d.row+8 ≤ e.row ∨ e.row+8 ≤ d.row) :
    Disjoint (d.adapter w hw).carrier (e.adapter w hw).carrier := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact Set.disjoint_left.mp (d.packages_disjoint e (Y := 0) hw hs hgap)
    (d.adapter_subset_package hw hs 0 hp) (e.adapter_subset_package hw hs 0 hq)

theorem Terminal.root_adapter_below (d : Terminal) (hk : d.kind = .root)
    {w : ℝ} (hw : 0 < w) {p : PlanePoint} (hp : p ∈ (d.adapter w hw).carrier) :
    p 1 ≤ d.support-99/100 := by
  simp only [Terminal.adapter, hk] at hp
  rcases (mem_stubProfile true d.row d.support w hw p).mp hp with hp | hp <;>
    have hp1 := hp 1 <;> norm_num [stubRect, rectangle] at hp1 <;> linarith [hp1.2]

theorem Terminal.capRight_adapter_below (d : Terminal) (hk : d.kind = .capRight)
    {w : ℝ} (hw : 0 < w) (hs : w ≤ 1/1000) {p : PlanePoint}
    (hp : p ∈ (d.adapter w hw).carrier) : p 1 ≤ d.support-1/25 := by
  simp only [Terminal.adapter, hk] at hp
  obtain ⟨r, hr, hp⟩ := hp
  rw [GlueRoutingApp.rightHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp1 := hp 1
  fin_cases i <;>
    norm_num [GlueRoutingApp.rightHookRect, GlueRoutingApp.rightHookCoordinates,
      GlueGeom.routingRect] at hp1 <;> linarith [hp1.2]

/-- The actual unit-width port window sees only the actual rectangular gate.
This also holds for the entire upward root strip, with no upper z cutoff. -/
theorem Terminal.adapter_window (d : Terminal) {w : ℝ}
    (hw : 0 < w) (hs : w ≤ 1/1000) {p : PlanePoint}
    (hp : p ∈ (d.adapter w hw).carrier)
    (hx : d.row-1 ≤ p 0 ∧ p 0 ≤ d.row+1) (hy : d.support-1 ≤ p 1) :
    p ∈ d.actualGate.closed := by
  cases hk : d.kind
  · have htop := d.capRight_adapter_below hk hw hs hp
    simp only [Terminal.adapter, hk] at hp
    have hg := GlueRoutingApp.rightHook_window d.row (d.support-1/20) 0 w w
      hw hw (by norm_num) hp hx ⟨by linarith, by linarith⟩
    have hg0 := hg 0
    have hg1 := hg 1
    norm_num [GlueRoutingApp.rightHookRect, GlueRoutingApp.rightHookCoordinates,
      GlueGeom.routingRect] at hg0 hg1
    intro j
    constructor <;> fin_cases j <;>
      norm_num [Terminal.actualGate, hk, ordinaryHostGate, rectangle] <;>
      linarith [hg0.1, hg0.2, hg1.1, hg1.2]
  · simp only [Terminal.adapter, hk] at hp
    rcases (mem_stubProfile false d.row d.support w hw p).mp hp with hp | hp
    · have hp0 := hp 0
      norm_num [stubRect, rectangle] at hp0
      linarith [hp0.2, hx.1]
    · have hp0 := hp 0
      have hp1 := hp 1
      norm_num [stubRect, rectangle] at hp0 hp1
      intro j
      constructor <;> fin_cases j <;>
        norm_num [Terminal.actualGate, hk, ordinaryHostGate, rectangle] <;>
        linarith [hp0.1, hp0.2, hp1.1, hp1.2, hx.1]
  · simp only [Terminal.adapter, hk] at hp
    rcases (mem_stubProfile true d.row d.support w hw p).mp hp with hp | hp
    · have hp1 := hp 1
      norm_num [stubRect, rectangle] at hp1
      linarith [hp1.2]
    · have hp0 := hp 0
      have hp1 := hp 1
      norm_num [stubRect, rectangle] at hp0 hp1
      intro j
      constructor <;> fin_cases j <;>
        norm_num [Terminal.actualGate, hk, rootHostGate, rectangle] <;>
        linarith [hp0.1, hp0.2, hp1.1, hp1.2]

end
end RouteCaps

/-- Strengthened actual private-row spacing: consecutive same-depth labels
are exactly ten apart, and distinct macro depths have an even larger gap. -/
theorem privateCenter_separated_ten (base : ℝ) {N k l i j : ℕ}
    (hi : i < N) (hj : j < N) (hne : k ≠ l ∨ i ≠ j) :
    privateCenter base N k i+10 ≤ privateCenter base N l j ∨
      privateCenter base N l j+10 ≤ privateCenter base N k i := by
  by_cases hkl : k = l
  · subst l
    have hij : i ≠ j := hne.resolve_left (by simp)
    rcases lt_or_gt_of_ne hij with hij | hji
    · left
      have hr : (i : ℝ)+1 ≤ j := by exact_mod_cast (Nat.add_one_le_iff.mpr hij)
      unfold privateCenter
      linarith
    · right
      have hr : (j : ℝ)+1 ≤ i := by exact_mod_cast (Nat.add_one_le_iff.mpr hji)
      unfold privateCenter
      linarith
  · rcases lt_or_gt_of_ne hkl with hkl | hlk
    · right
      have h1 := (privateCenter_inside base (k := l) hj).2
      have h2 := macro_origin_margin (N := N) base hkl
      have h3 := (privateCenter_inside base (k := k) hi).1
      linarith
    · left
      have h1 := (privateCenter_inside base (k := k) hi).2
      have h2 := macro_origin_margin (N := N) base hlk
      have h3 := (privateCenter_inside base (k := l) hj).1
      linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem CapAssembly.Setup.xRows_separated_ten (s : CapAssembly.Setup frame)
    (z w x y : V) (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .x) (hne : z ≠ w ∨ x ≠ y) :
    (s.xPort z x hx).eta+10 ≤ (s.xPort w y hy).eta ∨
      (s.xPort w y hy).eta+10 ≤ (s.xPort z x hx).eta := by
  rw [s.xPort_row z x hx, s.xPort_row w y hy]
  apply privateCenter_separated_ten (s.axisMin .y) (s.index x).isLt (s.index y).isLt
  rcases hne with h | h
  · left; intro he; exact h (s.index.injective (Fin.ext he))
  · right; intro he; exact h (s.index.injective (Fin.ext he))

theorem CapAssembly.Setup.yColumns_separated_ten (s : CapAssembly.Setup frame)
    (z w x y : V) (hx : (frame.rectangle x).normal = .y)
    (hy : (frame.rectangle y).normal = .y) (hne : z ≠ w ∨ x ≠ y) :
    (s.yPort z x hx).xi+10 ≤ (s.yPort w y hy).xi ∨
      (s.yPort w y hy).xi+10 ≤ (s.yPort z x hx).xi := by
  rw [s.yPort_column z x hx, s.yPort_column w y hy]
  apply privateCenter_separated_ten (s.axisMin .x) (s.index x).isLt (s.index y).isLt
  rcases hne with h | h
  · left; intro he; exact h (s.index.injective (Fin.ext he))
  · right; intro he; exact h (s.index.injective (Fin.ext he))

/-- Actual X cap/root data, indexed by the original cap and host labels. -/
noncomputable def CapAssembly.Setup.xCapTerminal (s : CapAssembly.Setup frame)
    (z x : V) (hx : (frame.rectangle x).normal = .x) : RouteCaps.Terminal where
  kind := if z = s.key then .root else .capRight
  row := (s.xPort z x hx).eta
  support := (frame.rectangle z).support

/-- Actual Y cap/root data. Its ordinary actual gate is on the left. -/
noncomputable def CapAssembly.Setup.yCapTerminal (s : CapAssembly.Setup frame)
    (z y : V) (hy : (frame.rectangle y).normal = .y) : RouteCaps.Terminal where
  kind := if z = s.key then .root else .capLeft
  row := (s.yPort z y hy).xi
  support := (frame.rectangle z).support

theorem CapAssembly.Setup.xCapTerminal_packages_disjoint (s : CapAssembly.Setup frame)
    (z t x v : V) (hx : (frame.rectangle x).normal = .x)
    (hv : (frame.rectangle v).normal = .x) (hne : z ≠ t ∨ x ≠ v)
    {w Y : ℝ} (hw : 0 < w) (hs : w ≤ 1/1000) :
    Disjoint ((s.xCapTerminal z x hx).package w Y)
      ((s.xCapTerminal t v hv).package w Y) := by
  apply RouteCaps.Terminal.packages_disjoint _ _ hw hs
  change (s.xPort z x hx).eta+8 ≤ (s.xPort t v hv).eta ∨
    (s.xPort t v hv).eta+8 ≤ (s.xPort z x hx).eta
  rcases s.xRows_separated_ten z t x v hx hv hne with h | h
  · left; linarith
  · right; linarith

theorem CapAssembly.Setup.yCapTerminal_packages_disjoint (s : CapAssembly.Setup frame)
    (z t y v : V) (hy : (frame.rectangle y).normal = .y)
    (hv : (frame.rectangle v).normal = .y) (hne : z ≠ t ∨ y ≠ v)
    {w Y : ℝ} (hw : 0 < w) (hs : w ≤ 1/1000) :
    Disjoint ((s.yCapTerminal z y hy).package w Y)
      ((s.yCapTerminal t v hv).package w Y) := by
  apply RouteCaps.Terminal.packages_disjoint _ _ hw hs
  change (s.yPort z y hy).xi+8 ≤ (s.yPort t v hv).xi ∨
    (s.yPort t v hv).xi+8 ≤ (s.yPort z y hy).xi
  rcases s.yColumns_separated_ten z t y v hy hv hne with h | h
  · left; linarith
  · right; linarith

theorem CapAssembly.Setup.xCapTerminal_adapters_disjoint (s : CapAssembly.Setup frame)
    (z t x v : V) (hx : (frame.rectangle x).normal = .x)
    (hv : (frame.rectangle v).normal = .x) (hne : z ≠ t ∨ x ≠ v)
    {w : ℝ} (hw : 0 < w) (hs : w ≤ 1/1000) :
    Disjoint ((s.xCapTerminal z x hx).adapter w hw).carrier
      ((s.xCapTerminal t v hv).adapter w hw).carrier := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact Set.disjoint_left.mp (s.xCapTerminal_packages_disjoint z t x v hx hv hne
    (Y := 0) hw hs)
    ((s.xCapTerminal z x hx).adapter_subset_package hw hs 0 hp)
    ((s.xCapTerminal t v hv).adapter_subset_package hw hs 0 hq)

theorem CapAssembly.Setup.yCapTerminal_adapters_disjoint (s : CapAssembly.Setup frame)
    (z t y v : V) (hy : (frame.rectangle y).normal = .y)
    (hv : (frame.rectangle v).normal = .y) (hne : z ≠ t ∨ y ≠ v)
    {w : ℝ} (hw : 0 < w) (hs : w ≤ 1/1000) :
    Disjoint ((s.yCapTerminal z y hy).adapter w hw).carrier
      ((s.yCapTerminal t v hv).adapter w hw).carrier := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact Set.disjoint_left.mp (s.yCapTerminal_packages_disjoint z t y v hy hv hne
    (Y := 0) hw hs)
    ((s.yCapTerminal z y hy).adapter_subset_package hw hs 0 hp)
    ((s.yCapTerminal t v hv).adapter_subset_package hw hs 0 hq)

#print axioms RouteCaps.Terminal.packages_disjoint
#print axioms RouteCaps.Terminal.numeric_obstacle_clear
#print axioms RouteCaps.Terminal.actualGate_subset_adapter
#print axioms RouteCaps.Terminal.adapter_overlaps_route
#print axioms RouteCaps.Terminal.adapter_subset_package
#print axioms RouteCaps.Terminal.adapters_disjoint
#print axioms RouteCaps.Terminal.adapter_window
#print axioms privateCenter_separated_ten
#print axioms CapAssembly.Setup.xRows_separated_ten
#print axioms CapAssembly.Setup.yColumns_separated_ten
#print axioms CapAssembly.Setup.xCapTerminal_adapters_disjoint
#print axioms CapAssembly.Setup.yCapTerminal_adapters_disjoint

end BlockGeom
end Conj1
