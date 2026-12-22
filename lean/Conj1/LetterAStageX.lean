import Conj1.LetterAForestAttachment
import Conj1.LetterATerminalsGeneric

/-! Conditional X-stage assembly. The sole additional hypothesis is the
explicit planar AttachmentPrinciple, whose geometric proof is developed
separately. No general graph-realization conclusion is asserted here. -/

noncomputable section

namespace Conj1.LetterA

def supports {V : Type*} [Fintype V] (χ : V → Axis) (s : V → ℝ) (a : Axis) : Finset ℝ := by
  classical
  exact (Finset.univ.filter (fun v => χ v = a)).image s

theorem mem_supports {V : Type*} [Fintype V] (χ : V → Axis) (s : V → ℝ) (a : Axis) (t : ℝ) :
    t ∈ supports χ s a ↔ ∃ v, χ v = a ∧ s v = t := by
  classical
  simp [supports]

def xCritical {V : Type*} [Fintype V] (χ : V → Axis) (s : V → ℝ) : Fin 2 → Finset ℝ :=
  fun j => if j = 0 then supports χ s .y else supports χ s .z

abbrev PlaneVertex {V : Type*} (χ : V → Axis) (s : V → ℝ) (a : Axis) (t : ℝ) :=
  {v : V // χ v = a ∧ s v = t}

abbrev PlaneTerminal {V : Type*} (G : SimpleGraph V) (χ : V → Axis)
    (s : V → ℝ) (a : Axis) (t : ℝ) :=
  {e : OrderedEdge G χ // χ e.val.1 = a ∧ s e.val.1 = t}

instance planeVertexFintype {V : Type*} [Fintype V]
    (χ : V → Axis) (s : V → ℝ) (a : Axis) (t : ℝ) : Fintype (PlaneVertex χ s a t) := by
  classical
  unfold PlaneVertex
  infer_instance

instance orderedEdgeFintype {V : Type*} [Fintype V] (G : SimpleGraph V) (χ : V → Axis) :
    Fintype (OrderedEdge G χ) := by
  classical
  unfold OrderedEdge
  infer_instance

instance planeTerminalFintype {V : Type*} [Fintype V]
    (G : SimpleGraph V) (χ : V → Axis) (s : V → ℝ) (a : Axis) (t : ℝ) :
    Fintype (PlaneTerminal G χ s a t) := by
  classical
  unfold PlaneTerminal
  infer_instance

structure GenericTerminalWidth {I : Type*} (p : I → PlanePoint)
    (C : Fin 2 → Finset ℝ) where
  width : ℝ
  positive : 0 < width
  small : width < 1 / 10
  generic : ∀ i j c, c ∈ C j →
    c ≠ (centeredRect (p i) width positive).lo j ∧
      c ≠ (centeredRect (p i) width positive).hi j
  line_exact : ∀ i j c, c ∈ C j →
    ((centeredRect (p i) width positive).lo j ≤ c ∧
      c ≤ (centeredRect (p i) width positive).hi j ↔ c = p i j)

theorem exists_genericTerminalWidth {I : Type*} [Fintype I]
    (p : I → PlanePoint) (C : Fin 2 → Finset ℝ) : Nonempty (GenericTerminalWidth p C) := by
  obtain ⟨ε, hε, he, hg, hl⟩ := exists_generic_terminal_rectangles p C (1 / 10) (by norm_num)
  exact ⟨⟨ε, hε, he, hg, hl⟩⟩

namespace TerminalData

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
variable (D : TerminalData G χ s)

theorem x_site_one_line (t : ℝ) (e : PlaneTerminal G χ s .x t) :
    ¬ (D.center e.val 0 ∈ xCritical χ s 0 ∧ D.center e.val 1 ∈ xCritical χ s 1) := by
  intro hm
  have hx := e.property.1
  rcases ordered_colours e.val.property.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hZ : D.low e.val ∈ supports χ s .z := by
      simpa [center, hx, hb, xCritical] using hm.2
    obtain ⟨v, _, hv⟩ := (mem_supports χ s .z _).mp hZ
    have hh := D.low_below e.val v
    rw [hv] at hh
    linarith
  · have hY : D.left e.val ∈ supports χ s .y := by
      simpa [center, hx, hb, xCritical] using hm.1
    obtain ⟨v, _, hv⟩ := (mem_supports χ s .y _).mp hY
    have hh := D.left_below e.val v
    rw [hv] at hh
    linarith
  · rw [ha] at hx
    cases hx

def xInput (t : ℝ)
    (w : GenericTerminalWidth (fun e : PlaneTerminal G χ s .x t => D.center e.val)
      (xCritical χ s)) :
    Forest.AttachmentInput (PlaneVertex χ s .x t) Empty (PlaneTerminal G χ s .x t) where
  obstacle := Empty.elim
  contact := fun k => Empty.elim k
  owner := Empty.elim
  terminal e := centeredRect (D.center e.val) w.width w.positive
  terminal_label e := ⟨e.val.val.1, e.property⟩
  site e := D.center e.val
  critical := xCritical χ s
  obstacles_disjoint := fun i => Empty.elim i
  terminals_disjoint := by
    intro e f hef
    apply (D.receivers_disjoint (fun he => hef (Subtype.ext he))
      (e.property.1.trans f.property.1.symm)).mono
    · exact D.centeredRect_subset_receiver e.val w.width w.positive w.small.le
    · exact D.centeredRect_subset_receiver f.val w.width w.positive w.small.le
  terminal_obstacle := fun _ k => Empty.elim k
  site_interior e := centeredRect_center _ _ _
  terminal_generic := w.generic
  terminal_line_site := by
    intro e j c hc hl hu
    exact ((w.line_exact e j c hc).mp ⟨hl, hu⟩).symm
  site_one_line := D.x_site_one_line t
  tip_avoids_critical := fun k => Empty.elim k

end TerminalData

/-- One X supporting plane, including an empty plane or repeated vertex
supports. Its terminal data are numerical constructions, not extra premises. -/
structure XPlane {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (D : TerminalData G χ s) (t : ℝ) where
  width : GenericTerminalWidth (fun e : PlaneTerminal G χ s .x t => D.center e.val)
    (xCritical χ s)
  output : Forest.AttachmentOutput (D.xInput t width)

theorem exists_xPlane {V : Type} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (hF : Forest.AttachmentPrinciple) (D : TerminalData G χ s) (t : ℝ) :
    Nonempty (XPlane D t) := by
  obtain ⟨w⟩ := exists_genericTerminalWidth
    (fun e : PlaneTerminal G χ s .x t => D.center e.val) (xCritical χ s)
  obtain ⟨R⟩ := hF _ _ _ (D.xInput t w)
  exact ⟨⟨w, R⟩⟩

structure XStage {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (D : TerminalData G χ s) where
  plane : ∀ t : ℝ, XPlane D t

theorem exists_xStage {V : Type} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (hF : Forest.AttachmentPrinciple) (D : TerminalData G χ s) : Nonempty (XStage D) := by
  classical
  exact ⟨⟨fun t => Classical.choice (exists_xPlane hF D t)⟩⟩

namespace XStage

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} (F : XStage D)

def profile (v : {v : V // χ v = .x}) : Profile :=
  (F.plane (s v.val)).output.profile ⟨v.val, v.property, rfl⟩

theorem simple (v : {v : V // χ v = .x}) : IsSimpleProfile (F.profile v) :=
  (F.plane (s v.val)).output.simple _

theorem profile_eq_plane (v : {v : V // χ v = .x}) (t : ℝ) (ht : s v.val = t) :
    F.profile v = (F.plane t).output.profile ⟨v.val, v.property, ht⟩ := by
  subst t
  rfl

theorem disjoint (v w : {v : V // χ v = .x}) (hvw : v ≠ w) :
    Disjoint (polygonSet .x (s v.val) (F.profile v))
      (polygonSet .x (s w.val) (F.profile w)) := by
  by_cases hs : s v.val = s w.val
  · have hvw' : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    have hp : Disjoint (F.profile v).carrier (F.profile w).carrier := by
      rw [F.profile_eq_plane v (s w.val) hs, F.profile_eq_plane w (s w.val) rfl]
      exact (F.plane (s w.val)).output.disjoint
        ⟨v.val, v.property, hs⟩ ⟨w.val, w.property, rfl⟩
        (fun he => hvw' (congrArg (fun u : PlaneVertex χ s .x (s w.val) => u.val) he))
    exact Set.disjoint_left.mpr (fun _ hv hw => Set.disjoint_left.mp hp hv.2 hw.2)
  · exact parallel_polygons_disjoint _ _ _ _ _ hs

theorem generic (v : {v : V // χ v = .x}) (j : Fin 2) (c : ℝ)
    (hc : c ∈ xCritical χ s j) : Trace.Generic (F.profile v).rectangles j c :=
  (F.plane (s v.val)).output.generic ⟨v.val, v.property, rfl⟩ j c hc

theorem site_interior (e : OrderedEdge G χ) (he : χ e.val.1 = .x) :
    D.center e ∈ interior (F.profile ⟨e.val.1, he⟩).carrier := by
  exact (F.plane (s e.val.1)).output.site_interior ⟨e, he, rfl⟩

theorem isolated_sites (t : ℝ) (j : Fin 2) (c : ℝ) (hc : c ∈ xCritical χ s j) :
    Function.Injective (fun e : {e : PlaneTerminal G χ s .x t // D.center e.val j = c} =>
      connectedComponentIn
        (Trace.trace j c (F.profile ⟨e.val.val.val.1, e.val.property.1⟩).carrier)
        (D.center e.val.val (Trace.other j))) := by
  intro e f hef
  dsimp only at hef
  have heq (u : PlaneTerminal G χ s .x t) :
      F.profile ⟨u.val.val.1, u.property.1⟩ =
        (F.plane t).output.profile ⟨u.val.val.1, u.property⟩ := by
    exact F.profile_eq_plane ⟨u.val.val.1, u.property.1⟩ t u.property.2
  rw [heq e.val, heq f.val] at hef
  exact (F.plane t).output.isolated_sites j c hc hef

end XStage

#print axioms TerminalData.x_site_one_line
#print axioms exists_xPlane
#print axioms exists_xStage
#print axioms XStage.disjoint
#print axioms XStage.site_interior
#print axioms XStage.isolated_sites

end Conj1.LetterA

end
