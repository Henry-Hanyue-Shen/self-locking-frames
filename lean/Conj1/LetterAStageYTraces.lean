import Conj1.LetterAStageX
import Conj1.LetterATraceObstacles
import Conj1.LetterATraceSites

/-! All actual X traces on a Y plane, and an injective assignment of the
prescribed XY edges to their dedicated trace components. Supports may repeat. -/

noncomputable section
namespace Conj1.LetterA

abbrev IncomingXY {V : Type*} (G : SimpleGraph V) (χ : V → Axis)
    (s : V → ℝ) (t : ℝ) :=
  {e : OrderedEdge G χ // χ e.val.1 = .x ∧ χ e.val.2 = .y ∧ s e.val.2 = t}

instance incomingXYFintype {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : V → Axis) (s : V → ℝ) (t : ℝ) : Fintype (IncomingXY G χ s t) := by
  classical
  unfold IncomingXY
  infer_instance

instance colourVertexFintype {V : Type*} [Fintype V] (χ : V → Axis) (a : Axis) :
    Fintype {v : V // χ v = a} := by
  classical
  infer_instance

namespace XStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} (F : XStage D)

abbrev YObstacle (t : ℝ) :=
  Trace.FamilySectionPiece F.profile (fun _ => Axis.x) .y t

theorem y_site_interior (t : ℝ) (e : IncomingXY G χ s t) :
    Trace.linePoint (Trace.traceIndex .x .y) t (D.low e.val) ∈
      interior (F.profile ⟨e.val.val.1, e.property.1⟩).carrier := by
  have h := F.site_interior e.val e.property.1
  have he : D.center e.val = Trace.linePoint (Trace.traceIndex .x .y) t (D.low e.val) := by
    funext j
    fin_cases j <;>
      simp [TerminalData.center, e.property.1, e.property.2.1, e.property.2.2,
        Trace.traceIndex, Trace.linePoint, Axis.tangent]
  exact he ▸ h

def yPiece (t : ℝ) (e : IncomingXY G χ s t) : F.YObstacle t :=
  ⟨⟨e.val.val.1, e.property.1⟩,
    Trace.siteSectionPiece _ .x .y t (D.low e.val)
      (interior_subset (s := (F.profile ⟨e.val.val.1, e.property.1⟩).carrier)
        (F.y_site_interior t e))⟩

theorem yPiece_injective (t : ℝ) : Function.Injective (F.yPiece t) := by
  intro e f hef
  have hfirst : e.val.val.1 = f.val.val.1 :=
    congrArg (fun C : F.YObstacle t => C.1.val) hef
  have hs : s f.val.val.1 = s e.val.val.1 := congrArg s hfirst.symm
  have ht : t ∈ xCritical χ s 0 := by
    change t ∈ supports χ s .y
    exact (mem_supports χ s .y t).mpr ⟨e.val.val.2, e.property.2⟩
  let e' : {u : PlaneTerminal G χ s .x (s e.val.val.1) // D.center u.val 0 = t} :=
    ⟨⟨e.val, e.property.1, rfl⟩, by
      simp [TerminalData.center, e.property.1, e.property.2.1, e.property.2.2]⟩
  let f' : {u : PlaneTerminal G χ s .x (s e.val.val.1) // D.center u.val 0 = t} :=
    ⟨⟨f.val, f.property.1, hs⟩, by
      simp [TerminalData.center, f.property.1, f.property.2.1, f.property.2.2]⟩
  have hc := congrArg (fun C : F.YObstacle t => C.2.val) hef
  have he'f' : e' = f' := F.isolated_sites (s e.val.val.1) 0 t ht (by
    simpa [e', f', yPiece, Trace.siteSectionPiece, Trace.traceIndex, Axis.tangent,
      Trace.other, TerminalData.center, e.property.1, e.property.2.1,
      f.property.1, f.property.2.1] using hc)
  exact Subtype.ext (congrArg (fun u => u.val.val) he'f')

def yObstacle (t : ℝ) (C : F.YObstacle t) : Forest.ObstacleInterval where
  axis := 0
  level := s C.1.val
  lo := sInf C.2.val
  hi := sSup C.2.val
  positive := (Trace.tracePieces_positive (F.profile C.1).rectangles
    (Trace.traceIndex .x .y) t C.2.property).1

theorem yObstacle_carrier (t : ℝ) (C : F.YObstacle t) :
    (F.yObstacle t C).carrier =
      (Trace.sectionObstacle F.profile (fun _ => Axis.x) (fun v => s v.val) .y t C).carrier := by
  rfl

theorem yObstacles_disjoint (t : ℝ) (C E : F.YObstacle t) (hCE : C ≠ E) :
    Disjoint (F.yObstacle t C).carrier (F.yObstacle t E).carrier := by
  rw [F.yObstacle_carrier, F.yObstacle_carrier]
  exact Trace.sectionObstacle_pairwise F.profile (fun _ => Axis.x) (fun v => s v.val)
    .y t (fun _ => by change Axis.x ≠ Axis.y; decide)
    (fun _ _ h => Trace.section_disjoint_of_disjoint (F.disjoint _ _ h) .y t) hCE

theorem yObstacle_interval (t : ℝ) (C : F.YObstacle t) :
    (F.yObstacle t C).carrier = Trace.linePoint 0 (s C.1.val) '' C.2.val := by
  rw [F.yObstacle_carrier,
    Trace.sectionObstacle_carrier F.profile (fun _ => Axis.x) (fun v => s v.val)
      .y t (fun _ => by change Axis.x ≠ Axis.y; decide),
    Trace.planarFamilyPiece_interval]
  rfl
theorem yPiece_site_strict (t : ℝ) (e : IncomingXY G χ s t) :
    (F.yObstacle t (F.yPiece t e)).lo < D.low e.val ∧
      D.low e.val < (F.yObstacle t (F.yPiece t e)).hi :=
  Trace.siteSectionPiece_strict _ .x .y t _ (F.y_site_interior t e)

#print axioms yPiece_injective
#print axioms yObstacles_disjoint
#print axioms yPiece_site_strict
end XStage
end Conj1.LetterA
end


