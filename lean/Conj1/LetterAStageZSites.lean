import Conj1.LetterAStageZTraces

/-! The isolated XZ and YZ receiver sites assign distinct mixed trace
components on every Z plane, even with repeated X or Y supports. -/
noncomputable section
namespace Conj1.LetterA.YStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} (H : YStage F)

include H in
theorem xz_site_interior (t : ℝ) (e : IncomingXZ G χ s t) :
    Trace.linePoint (Trace.traceIndex .x .z) t (D.left e.val) ∈
      interior (F.profile ⟨e.val.val.1, e.property.1⟩).carrier := by
  have h := F.site_interior e.val e.property.1
  have he : D.center e.val = Trace.linePoint (Trace.traceIndex .x .z) t (D.left e.val) := by
    funext j
    fin_cases j <;>
      simp [TerminalData.center, e.property.1, e.property.2.1, e.property.2.2,
        Trace.traceIndex, Trace.linePoint, Axis.tangent]
  exact he ▸ h

theorem yz_site_interior (t : ℝ) (e : IncomingYZ G χ s t) :
    Trace.linePoint (Trace.traceIndex .y .z) t (D.right e.val) ∈
      interior (H.profile ⟨e.val.val.1, e.property.1⟩).carrier := by
  have h := H.site_interior e.val e.property.1
  have he : D.center e.val = Trace.linePoint (Trace.traceIndex .y .z) t (D.right e.val) := by
    funext j
    fin_cases j <;>
      simp [TerminalData.center, e.property.1, e.property.2.1, e.property.2.2,
        Trace.traceIndex, Trace.linePoint, Axis.tangent]
  exact he ▸ h

def xzPiece (t : ℝ) (e : IncomingXZ G χ s t) : H.ZObstacle t :=
  ⟨Sum.inl ⟨e.val.val.1, e.property.1⟩,
    Trace.siteSectionPiece _ .x .z t (D.left e.val)
      (interior_subset (s := (F.profile ⟨e.val.val.1, e.property.1⟩).carrier)
        (H.xz_site_interior t e))⟩

def yzPiece (t : ℝ) (e : IncomingYZ G χ s t) : H.ZObstacle t :=
  ⟨Sum.inr ⟨e.val.val.1, e.property.1⟩,
    Trace.siteSectionPiece _ .y .z t (D.right e.val)
      (interior_subset (s := (H.profile ⟨e.val.val.1, e.property.1⟩).carrier)
        (H.yz_site_interior t e))⟩

theorem xzPiece_injective (t : ℝ) : Function.Injective (H.xzPiece t) := by
  intro e f hef
  have hfirst : e.val.val.1 = f.val.val.1 :=
    congrArg (fun C : H.ZObstacle t => priorVertex χ C.1) hef
  have hs : s f.val.val.1 = s e.val.val.1 := congrArg s hfirst.symm
  have ht : t ∈ xCritical χ s 1 := by
    change t ∈ supports χ s .z
    exact (mem_supports χ s .z t).mpr ⟨e.val.val.2, e.property.2⟩
  let e' : {u : PlaneTerminal G χ s .x (s e.val.val.1) // D.center u.val 1 = t} :=
    ⟨⟨e.val, e.property.1, rfl⟩, by
      simp [TerminalData.center, e.property.1, e.property.2.1, e.property.2.2]⟩
  let f' : {u : PlaneTerminal G χ s .x (s e.val.val.1) // D.center u.val 1 = t} :=
    ⟨⟨f.val, f.property.1, hs⟩, by
      simp [TerminalData.center, f.property.1, f.property.2.1, f.property.2.2]⟩
  have hc := congrArg (fun C : H.ZObstacle t => C.2.val) hef
  have he'f' : e' = f' := F.isolated_sites (s e.val.val.1) 1 t ht (by
    simpa [e', f', xzPiece, Trace.siteSectionPiece, Trace.traceIndex, Axis.tangent,
      Trace.other, TerminalData.center, e.property.1, e.property.2.1,
      f.property.1, f.property.2.1] using hc)
  exact Subtype.ext (congrArg (fun u => u.val.val) he'f')

theorem yzPiece_injective (t : ℝ) : Function.Injective (H.yzPiece t) := by
  intro e f hef
  have hfirst : e.val.val.1 = f.val.val.1 :=
    congrArg (fun C : H.ZObstacle t => priorVertex χ C.1) hef
  have hs : s f.val.val.1 = s e.val.val.1 := congrArg s hfirst.symm
  have ht : t ∈ supports χ s .z :=
    (mem_supports χ s .z t).mpr ⟨e.val.val.2, e.property.2⟩
  let e' : {u : PlaneTerminal G χ s .y (s e.val.val.1) // D.center u.val 1 = t} :=
    ⟨⟨e.val, e.property.1, rfl⟩, by
      simp [TerminalData.center, e.property.1, e.property.2.1, e.property.2.2]⟩
  let f' : {u : PlaneTerminal G χ s .y (s e.val.val.1) // D.center u.val 1 = t} :=
    ⟨⟨f.val, f.property.1, hs⟩, by
      simp [TerminalData.center, f.property.1, f.property.2.1, f.property.2.2]⟩
  have hc := congrArg (fun C : H.ZObstacle t => C.2.val) hef
  have he'f' : e' = f' := H.isolated_sites (s e.val.val.1) t ht (by
    simpa [e', f', yzPiece, Trace.siteSectionPiece, Trace.traceIndex, Axis.tangent,
      Trace.other, TerminalData.center, e.property.1, e.property.2.1,
      f.property.1, f.property.2.1] using hc)
  exact Subtype.ext (congrArg (fun u => u.val.val) he'f')

def zPiece (t : ℝ) : IncomingZ G χ s t → H.ZObstacle t :=
  Sum.elim (H.xzPiece t) (H.yzPiece t)

theorem zPiece_injective (t : ℝ) : Function.Injective (H.zPiece t) := by
  intro e f hef
  cases e with
  | inl e =>
    cases f with
    | inl f => exact congrArg Sum.inl (H.xzPiece_injective t hef)
    | inr f =>
      have hh := congrArg (fun C : H.ZObstacle t => C.1) hef
      cases hh
  | inr e =>
    cases f with
    | inl f =>
      have hh := congrArg (fun C : H.ZObstacle t => C.1) hef
      cases hh
    | inr f => exact congrArg Sum.inr (H.yzPiece_injective t hef)

#print axioms xzPiece_injective
#print axioms yzPiece_injective
#print axioms zPiece_injective
end Conj1.LetterA.YStage
end
