import Conj1.LetterATrimmedFamily

/-! From a zero representation with literal contact tongues to the full
common-positive-thickness representation. All trims, guards, local faces,
global noncollision and strict nonedge clearances are actually constructed. -/
noncomputable section
namespace Conj1.LetterA

namespace GuardedLeafSystem
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {r : ZeroRepresentation G χ s} (B : GuardedLeafSystem r)

include B in
theorem exists_orderedProtectedTrimming : Nonempty (OrderedProtectedTrimming r) := by
  classical
  obtain ⟨δ, hδ, htrim⟩ := exists_trimmedFamily B
  obtain ⟨η, hη, hηγ, hregion⟩ := B.local_box_width
  let q : (h : ℝ) → 0 < h → V → Profile := fun h hh =>
    if hb : h ≤ δ then (Classical.choice (htrim h hh.le hb)).profile else r.profile
  have hq (h : ℝ) (hh : 0 < h) (hb : h ≤ δ) :
      q h hh = (Classical.choice (htrim h hh.le hb)).profile := by
    dsimp only [q]
    rw [dif_pos hb]
  let limit := min δ η / 2
  have hlimit : 0 < limit := div_pos (lt_min hδ hη) (by norm_num)
  have hbounds (h : ℝ) (hh : 0 < h) (hl : h < limit) : h ≤ δ ∧ h < η := by
    have hmδ := min_le_left δ η
    have hmη := min_le_right δ η
    dsimp only [limit] at hl
    constructor <;> linarith
  refine ⟨{
    limit := limit
    limit_pos := hlimit
    trimmed := q
    simple := ?_
    deletes := ?_
    inner := fun e => BoxGuard.opened (B.leaf e).segment.box (η / 2)
    outer := fun e => BoxGuard.opened (B.leaf e).segment.box η
    inner_open := fun e => BoxGuard.isOpen _ _
    outer_open := fun e => BoxGuard.isOpen _ _
    inner_compact := fun e => BoxGuard.closure_compact _ _
    nested := fun e => BoxGuard.nested _ (by linarith)
    covers_contact := ?_
    axis := fun e => χ e.val.1
    coordinate := fun e h => s e.val.1 + h
    local_flat := ?_
    local_face := ?_ }⟩
  · intro h hh hl v
    rw [hq h hh (hbounds h hh hl).1]
    exact (Classical.choice (htrim h hh.le (hbounds h hh hl).1)).simple v
  · intro h hh hl v
    rw [hq h hh (hbounds h hh hl).1]
    exact (Classical.choice (htrim h hh.le (hbounds h hh hl).1)).deletes v
  · intro e
    change r.edgeContact e ⊆ _
    rw [(B.leaf e).exact_contact]
    exact BoxGuard.contains _ (by linarith)
  · intro h hh hl e x hx hp hq'
    rw [hq h hh (hbounds h hh hl).1] at hp hq'
    exact (Classical.choice (htrim h hh.le (hbounds h hh hl).1)).local_flat hh e x
      (hregion e (BoxGuard.open_subset_closed _ _ hx)) hp hq'
  · intro h hh hl e
    rw [hq h hh (hbounds h hh hl).1]
    exact (Classical.choice (htrim h hh.le (hbounds h hh hl).1)).face hh η
      (hbounds h hh hl).2 hηγ hregion e

end GuardedLeafSystem

theorem thick_of_leafSystem {V : Type*} [Fintype V] {G : SimpleGraph V}
    {χ : V → Axis} {s : V → ℝ} (r : ZeroRepresentation G χ s)
    (hχ : ProperColouring G χ) (L : LeafSystem r) : Nonempty (ThickRepresentation G χ s) := by
  obtain ⟨B⟩ := exists_guardedLeafSystem r L
  obtain ⟨T⟩ := B.exists_orderedProtectedTrimming
  exact T.realize hχ

#print axioms GuardedLeafSystem.exists_orderedProtectedTrimming
#print axioms thick_of_leafSystem
end Conj1.LetterA
end

