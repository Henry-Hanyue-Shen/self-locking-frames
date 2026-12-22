import Conj1.LetterAStageZSites

/-! Z-stage inputs have all actual earlier traces, unique assigned owners,
and no future critical lines. They require no additional free terminal sites. -/
noncomputable section
namespace Conj1.LetterA
namespace YStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} (H : YStage F)

def zLabel (_H : YStage F) (t : ℝ) : IncomingZ G χ s t → PlaneVertex χ s .z t :=
  Sum.elim (fun e => ⟨e.val.val.2, e.property.2⟩) (fun e => ⟨e.val.val.2, e.property.2⟩)

def zOwner (t : ℝ) : H.ZObstacle t → Option (PlaneVertex χ s .z t) :=
  Assignment.owner (H.zPiece t) (H.zLabel t)

theorem zOwner_at (t : ℝ) (e : IncomingZ G χ s t) :
    H.zOwner t (H.zPiece t e) = some (H.zLabel t e) :=
  Assignment.owner_at _ (H.zPiece_injective t) _ e

theorem zOwner_some_iff (t : ℝ) (C : H.ZObstacle t) (v : PlaneVertex χ s .z t) :
    H.zOwner t C = some v ↔ ∃ e, H.zPiece t e = C ∧ H.zLabel t e = v :=
  Assignment.owner_eq_some_iff _ (H.zPiece_injective t) _ _ _

def zInput (t : ℝ) (ht : t ∈ supports χ s .z) :
    Forest.AttachmentInput (PlaneVertex χ s .z t) (H.ZObstacle t) Empty where
  obstacle := H.zObstacle t
  contact k := (H.zObstacle t k).defaultContact
  owner := H.zOwner t
  terminal := Empty.elim
  terminal_label := Empty.elim
  site := Empty.elim
  critical := fun _ => ∅
  obstacles_disjoint := H.zObstacles_disjoint t ht
  terminals_disjoint := fun e => Empty.elim e
  terminal_obstacle := fun e => Empty.elim e
  site_interior := fun e => Empty.elim e
  terminal_generic := fun e => Empty.elim e
  terminal_line_site := fun e => Empty.elim e
  site_one_line := fun e => Empty.elim e
  tip_avoids_critical := by intro k hk j c hc; exact (Finset.notMem_empty c hc).elim

end YStage

structure ZPlane {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    {D : TerminalData G χ s} {F : XStage D} (H : YStage F)
    (t : ℝ) (ht : t ∈ supports χ s .z) where
  output : Forest.AttachmentOutput (H.zInput t ht)

theorem exists_zPlane {V : Type} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (hF : Forest.AttachmentPrinciple) {D : TerminalData G χ s} {F : XStage D} (H : YStage F)
    (t : ℝ) (ht : t ∈ supports χ s .z) : Nonempty (ZPlane H t ht) := by
  obtain ⟨R⟩ := hF _ _ _ (H.zInput t ht)
  exact ⟨⟨R⟩⟩

structure ZStage {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    {D : TerminalData G χ s} {F : XStage D} (H : YStage F) where
  plane : ∀ t : ℝ, ∀ ht : t ∈ supports χ s .z, ZPlane H t ht

theorem exists_zStage {V : Type} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (hF : Forest.AttachmentPrinciple) {D : TerminalData G χ s} {F : XStage D} (H : YStage F) :
    Nonempty (ZStage H) := by
  classical
  exact ⟨⟨fun t ht => Classical.choice (exists_zPlane hF H t ht)⟩⟩

#print axioms exists_zPlane
#print axioms exists_zStage
end Conj1.LetterA
end
