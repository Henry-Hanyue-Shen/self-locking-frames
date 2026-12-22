import Conj1.LetterAStageYContacts

/-! The full mixed X/Y trace family on each prescribed Z plane. The earlier
XY contacts are below that plane, hence even mixed obstacle intervals are disjoint. -/
noncomputable section
namespace Conj1.LetterA

abbrev PriorVertex {V : Type*} (χ : V → Axis) :=
  {v : V // χ v = .x} ⊕ {v : V // χ v = .y}

def priorNormal {V : Type*} (χ : V → Axis) : PriorVertex χ → Axis :=
  Sum.elim (fun _ => .x) (fun _ => .y)

def priorVertex {V : Type*} (χ : V → Axis) : PriorVertex χ → V :=
  Sum.elim Subtype.val Subtype.val

theorem priorNormal_ne_z {V : Type*} (χ : V → Axis) (v : PriorVertex χ) :
    priorNormal χ v ≠ .z := by
  cases v <;> simp [priorNormal]

abbrev IncomingBetween {V : Type*} (G : SimpleGraph V) (χ : V → Axis)
    (s : V → ℝ) (a b : Axis) (t : ℝ) :=
  {e : OrderedEdge G χ // χ e.val.1 = a ∧ χ e.val.2 = b ∧ s e.val.2 = t}

abbrev IncomingXZ {V : Type*} (G : SimpleGraph V) (χ : V → Axis) (s : V → ℝ) (t : ℝ) :=
  IncomingBetween G χ s .x .z t
abbrev IncomingYZ {V : Type*} (G : SimpleGraph V) (χ : V → Axis) (s : V → ℝ) (t : ℝ) :=
  IncomingBetween G χ s .y .z t
abbrev IncomingZ {V : Type*} (G : SimpleGraph V) (χ : V → Axis) (s : V → ℝ) (t : ℝ) :=
  IncomingXZ G χ s t ⊕ IncomingYZ G χ s t

instance incomingBetweenFintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : V → Axis) (s : V → ℝ) (a b : Axis) (t : ℝ) :
    Fintype (IncomingBetween G χ s a b t) := by
  classical
  unfold IncomingBetween
  infer_instance

namespace YStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} (H : YStage F)

def priorProfile : PriorVertex χ → Profile := Sum.elim F.profile H.profile

abbrev ZObstacle (t : ℝ) := Trace.FamilySectionPiece H.priorProfile (priorNormal χ) .z t

include H in
theorem support_above (t : ℝ) (ht : t ∈ supports χ s .z) : -2 * D.R ≤ t := by
  obtain ⟨v, _, hv⟩ := (mem_supports χ s .z t).mp ht
  have hs := (abs_lt.mp (D.bounds v)).1
  rw [hv] at hs
  linarith [D.radius]

theorem prior_sections_disjoint (t : ℝ) (ht : t ∈ supports χ s .z) :
    Pairwise (fun u v : PriorVertex χ =>
      Disjoint (Trace.planeSection
        (polygonSet (priorNormal χ u) (s (priorVertex χ u)) (H.priorProfile u)) .z t)
      (Trace.planeSection
        (polygonSet (priorNormal χ v) (s (priorVertex χ v)) (H.priorProfile v)) .z t)) := by
  have hh := Trace.mixed_sections_pairwise
    (fun u : {v : V // χ v = .x} => polygonSet .x (s u.val) (F.profile u))
    (fun v : {v : V // χ v = .y} => polygonSet .y (s v.val) (H.profile v))
    (fun _ _ h => F.disjoint _ _ h) (fun _ _ h => H.disjoint _ _ h)
    (-2 * D.R) t (H.support_above t ht) (fun u v p hp => H.xy_below u v p hp)
  intro u v huv
  cases u <;> cases v <;> exact hh huv

def zObstacle (t : ℝ) (C : H.ZObstacle t) : Forest.ObstacleInterval where
  axis := Trace.traceIndex .z (priorNormal χ C.1)
  level := s (priorVertex χ C.1)
  lo := sInf C.2.val
  hi := sSup C.2.val
  positive := (Trace.tracePieces_positive (H.priorProfile C.1).rectangles
    (Trace.traceIndex (priorNormal χ C.1) .z) t C.2.property).1

theorem zObstacle_carrier (t : ℝ) (C : H.ZObstacle t) :
    (H.zObstacle t C).carrier =
      (Trace.sectionObstacle H.priorProfile (priorNormal χ) (fun u => s (priorVertex χ u)) .z t C).carrier :=
  rfl

theorem zObstacle_interval (t : ℝ) (C : H.ZObstacle t) :
    (H.zObstacle t C).carrier =
      Trace.linePoint (Trace.traceIndex .z (priorNormal χ C.1))
        (s (priorVertex χ C.1)) '' C.2.val := by
  rw [H.zObstacle_carrier, Trace.sectionObstacle_carrier H.priorProfile (priorNormal χ)
    (fun u => s (priorVertex χ u)) .z t (priorNormal_ne_z χ),
    Trace.planarFamilyPiece_interval]

theorem zObstacles_disjoint (t : ℝ) (ht : t ∈ supports χ s .z)
    (C E : H.ZObstacle t) (hCE : C ≠ E) :
    Disjoint (H.zObstacle t C).carrier (H.zObstacle t E).carrier := by
  rw [H.zObstacle_carrier, H.zObstacle_carrier]
  exact Trace.sectionObstacle_pairwise H.priorProfile (priorNormal χ)
    (fun u => s (priorVertex χ u)) .z t (priorNormal_ne_z χ)
      (H.prior_sections_disjoint t ht) hCE

#print axioms prior_sections_disjoint
#print axioms zObstacles_disjoint
end YStage
end Conj1.LetterA
end

