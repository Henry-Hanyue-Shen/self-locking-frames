import Conj1.LetterAStageYTraces
import Conj1.LetterAAssignment

/-! The numerical and actual-trace inputs of the Y forest construction. -/
noncomputable section
namespace Conj1.LetterA

def yCritical {V : Type*} [Fintype V] (χ : V → Axis) (s : V → ℝ) : Fin 2 → Finset ℝ :=
  fun j => if j = 0 then ∅ else supports χ s .z

namespace XStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} (F : XStage D)

def yLabel (_F : XStage D) (t : ℝ) (e : IncomingXY G χ s t) : PlaneVertex χ s .y t :=
  ⟨e.val.val.2, e.property.2⟩

def yOwner (t : ℝ) : F.YObstacle t → Option (PlaneVertex χ s .y t) :=
  Assignment.owner (F.yPiece t) (F.yLabel t)

include F in
theorem xy_low_below (e : OrderedEdge G χ) : D.low e < -2 * D.R := by
  have hn : 0 ≤ (D.tag e : ℝ) := Nat.cast_nonneg _
  dsimp [TerminalData.low]
  linarith [D.radius]

def yAssignedContact (t : ℝ) (e : IncomingXY G χ s t) :
    Forest.ContactInterval (F.yObstacle t (F.yPiece t e)) where
  lo := ((F.yObstacle t (F.yPiece t e)).lo + D.low e.val) / 2
  hi := (D.low e.val + min (F.yObstacle t (F.yPiece t e)).hi (-2 * D.R)) / 2
  left_margin := by linarith [(F.yPiece_site_strict t e).1]
  positive := by
    have hh := lt_min (F.yPiece_site_strict t e).2 (F.xy_low_below e.val)
    linarith [(F.yPiece_site_strict t e).1]
  right_margin := by
    have hm := min_le_left (F.yObstacle t (F.yPiece t e)).hi (-2 * D.R)
    linarith [(F.yPiece_site_strict t e).2]

theorem yAssignedContact_below (t : ℝ) (e : IncomingXY G χ s t) :
    (F.yAssignedContact t e).hi < -2 * D.R := by
  have hm := min_le_right (F.yObstacle t (F.yPiece t e)).hi (-2 * D.R)
  dsimp only [yAssignedContact]
  linarith [F.xy_low_below e.val]

def yContact (t : ℝ) : ∀ C : F.YObstacle t, Forest.ContactInterval (F.yObstacle t C) :=
  Assignment.dependentFill (F.yPiece t)
    (fun C => (F.yObstacle t C).defaultContact) (F.yAssignedContact t)

theorem yContact_at (t : ℝ) (e : IncomingXY G χ s t) :
    F.yContact t (F.yPiece t e) = F.yAssignedContact t e :=
  Assignment.dependentFill_at _ (F.yPiece_injective t) _ _ e

theorem yOwner_at (t : ℝ) (e : IncomingXY G χ s t) :
    F.yOwner t (F.yPiece t e) = some (F.yLabel t e) :=
  Assignment.owner_at _ (F.yPiece_injective t) _ e

theorem yOwner_some_iff (t : ℝ) (C : F.YObstacle t) (v : PlaneVertex χ s .y t) :
    F.yOwner t C = some v ↔ ∃ e, F.yPiece t e = C ∧ F.yLabel t e = v :=
  Assignment.owner_eq_some_iff _ (F.yPiece_injective t) _ _ _

theorem yContact_avoids (t : ℝ) (C : F.YObstacle t) (hC : F.yOwner t C ≠ none)
    (j : Fin 2) (c : ℝ) (hc : c ∈ yCritical χ s j)
    (p : PlanePoint) (hp : p ∈ (F.yContact t C).carrier) : p j ≠ c := by
  have he : ∃ e, F.yPiece t e = C := by
    cases ho : F.yOwner t C with
    | none => exact (hC ho).elim
    | some v =>
      obtain ⟨e, hek, _⟩ := (F.yOwner_some_iff t C v).mp ho
      exact ⟨e, hek⟩
  obtain ⟨e, rfl⟩ := he
  rw [F.yContact_at] at hp
  fin_cases j
  · simpa [yCritical] using hc
  · have hc' : c ∈ supports χ s .z := by simpa [yCritical] using hc
    obtain ⟨v, _, hv⟩ := (mem_supports χ s .z c).mp hc'
    have hup : p 1 ≤ (F.yAssignedContact t e).hi := by
      simpa [Forest.ContactInterval.carrier, yObstacle, Trace.other] using hp.2.2
    have hb := F.yAssignedContact_below t e
    have hs := (abs_lt.mp (D.bounds v)).1
    intro heq
    change p 1 = c at heq
    rw [heq, ← hv] at hup
    linarith [D.radius]

include F in
theorem y_terminal_z (t : ℝ) (e : PlaneTerminal G χ s .y t) : χ e.val.val.2 = .z := by
  rcases ordered_colours e.val.property.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h := e.property.1; rw [ha] at h; cases h
  · have h := e.property.1; rw [ha] at h; cases h
  · exact hb

def yInput (t : ℝ)
    (w : GenericTerminalWidth (fun e : PlaneTerminal G χ s .y t => D.center e.val)
      (yCritical χ s)) :
    Forest.AttachmentInput (PlaneVertex χ s .y t) (F.YObstacle t)
      (PlaneTerminal G χ s .y t) where
  obstacle := F.yObstacle t
  contact := F.yContact t
  owner := F.yOwner t
  terminal e := centeredRect (D.center e.val) w.width w.positive
  terminal_label e := ⟨e.val.val.1, e.property⟩
  site e := D.center e.val
  critical := yCritical χ s
  obstacles_disjoint := F.yObstacles_disjoint t
  terminals_disjoint := by
    intro e f hef
    apply (D.receivers_disjoint (fun he => hef (Subtype.ext he))
      (e.property.1.trans f.property.1.symm)).mono
    · exact D.centeredRect_subset_receiver e.val w.width w.positive w.small.le
    · exact D.centeredRect_subset_receiver f.val w.width w.positive w.small.le
  terminal_obstacle := by
    intro e C
    apply Set.disjoint_left.mpr
    intro p hp hC
    have hmem := D.centeredRect_subset_receiver e.val w.width w.positive w.small.le hp
    have hright := D.yz_receiver_right e.val e.property.1 (F.y_terminal_z t e) p hmem C.1.val
    have hlevel : p 0 = s C.1.val := ((F.yObstacle t C).mem_carrier p).mp hC |>.1
    linarith
  site_interior e := centeredRect_center _ _ _
  terminal_generic := w.generic
  terminal_line_site := by
    intro e j c hc hl hu
    exact ((w.line_exact e j c hc).mp ⟨hl, hu⟩).symm
  site_one_line := by
    intro e h
    simpa [yCritical] using h.1
  tip_avoids_critical := F.yContact_avoids t

end XStage

structure YPlane {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    {D : TerminalData G χ s} (F : XStage D) (t : ℝ) where
  width : GenericTerminalWidth (fun e : PlaneTerminal G χ s .y t => D.center e.val)
    (yCritical χ s)
  output : Forest.AttachmentOutput (F.yInput t width)

theorem exists_yPlane {V : Type} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (hF : Forest.AttachmentPrinciple) {D : TerminalData G χ s} (F : XStage D) (t : ℝ) :
    Nonempty (YPlane F t) := by
  obtain ⟨w⟩ := exists_genericTerminalWidth
    (fun e : PlaneTerminal G χ s .y t => D.center e.val) (yCritical χ s)
  obtain ⟨R⟩ := hF _ _ _ (F.yInput t w)
  exact ⟨⟨w, R⟩⟩

structure YStage {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    {D : TerminalData G χ s} (F : XStage D) where
  plane : ∀ t : ℝ, YPlane F t

theorem exists_yStage {V : Type} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (hF : Forest.AttachmentPrinciple) {D : TerminalData G χ s} (F : XStage D) :
    Nonempty (YStage F) := by
  classical
  exact ⟨⟨fun t => Classical.choice (exists_yPlane hF F t)⟩⟩

#print axioms XStage.yContact_avoids
#print axioms exists_yPlane
#print axioms exists_yStage
end Conj1.LetterA
end


