import Mathlib
import Conj1.BlockTwoNormalCycleCore
import Conj1.BlockTwoNormalCycleAssembly
import Conj1.BlockTwoNormalCycleCoordinates
import Conj1.BlockTwoNormalCyclePorts
import Conj1.BlockTwoNormalCycleProfiles
import Conj1.BlockTwoNormalCycleCross
import Conj1.BlockDesign

/- -/

namespace Conj1
namespace BlockTwoNormalCycle

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

section Canonical

variable [Nonempty V]

/-- The same actual family is safe for every ordered pair of nonkeys,
including nonedges and all real times on the unbounded horizontal tail. -/
theorem actual_schedule (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y)
    {i j : V} (hi : i ≠ K) (hj : j ≠ K) (hr : c.order.rank i < c.order.rank j) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 12*g.h →
      ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
        (Dir.posZ.displacement t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
        (Dir.posZ.displacement (12*g.h) +
          (if (frame.rectangle i).normal = .x then Dir.posX else Dir.negX).displacement t)) := by
  have hij : i ≠ j := by intro he; subst j; exact (lt_irrefl _ hr)
  by_cases he : (frame.rectangle i).normal = (frame.rectangle j).normal
  · exact Motion.same_normal_schedule frame K c g (hn i) he hij
  · exact ⟨Cross.cross_lift_clear frame K c g hn hi hj hr he,
      Cross.cross_tail_clear frame K c g hn hi hj hr he⟩

theorem actual_extraction_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y) :
    ExtractionClear c (plates frame g.h g.h_pos (Family.profiles frame K c g)) g.h := by
  intro p q hp hq hr
  cases p with
  | inr w => exact Fin.elim0 w
  | inl i =>
      cases q with
      | inr w => exact Fin.elim0 w
      | inl j =>
          have hi : i ≠ K := fun he => hp (congrArg Sum.inl he)
          have hj : j ≠ K := fun he => hq (congrArg Sum.inl he)
          have h := actual_schedule frame K c g hn hi hj hr
          simpa only [isX, originalOf, decide_eq_true_eq] using h

theorem actual_static_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame)
    (hK : (frame.rectangle K).normal = .x)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y) :
    StaticClear (plates frame g.h g.h_pos (Family.profiles frame K c g)) := by
  intro p q hpq
  cases p with
  | inr w => exact Fin.elim0 w
  | inl i =>
      cases q with
      | inr w => exact Fin.elim0 w
      | inl j =>
          change ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j) 0
          have hij : i ≠ j := fun he => hpq (congrArg Sum.inl he)
          by_cases hi : i = K
          · subst i
            simpa using Cross.key_escape frame K c g hK hn hij.symm 0 le_rfl
          by_cases hj : j = K
          · subst j
            rw [collision_symm]
            simpa using Cross.key_escape frame K c g hK hn hi 0 le_rfl
          have hrne : c.order.rank i ≠ c.order.rank j :=
            fun he => hij (c.rank_injective he)
          rcases lt_or_gt_of_ne hrne with hr | hr
          · have h := (actual_schedule frame K c g hn hi hj hr).1 0 le_rfl
              (by linarith [g.h_pos])
            simpa using h
          · rw [collision_symm]
            have h := (actual_schedule frame K c g hn hj hi hr).1 0 le_rfl
              (by linarith [g.h_pos])
            simpa using h

theorem actual_nonedge_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y) :
    NonedgeClear frame (plates frame g.h g.h_pos (Family.profiles frame K c g)) := by
  intro i j hij hne
  change ¬ Touching (Family.plate frame K c g i) (Family.plate frame K c g j)
  rcases hn i with hi | hi <;> rcases hn j with hj | hj
  · exact Family.XX_not_touching frame K c g hi hj hij
  · exact Static.XY_not_touching frame K c g hi hj hne
  · rw [touching_symm]
    exact Static.XY_not_touching frame K c g hj hi (fun h => hne h.symm)
  · exact Motion.YY_not_touching frame K c g hi hj hij

theorem actual_contacts (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame)
    (hK : (frame.rectangle K).normal = .x)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y) :
    ExactContacts frame (plates frame g.h g.h_pos (Family.profiles frame K c g)) := by
  intro i j hij
  constructor
  · exact Cross.edge_face frame K c g hK hn
  · intro hface
    by_contra hnon
    obtain ⟨a, f, hf⟩ := hface
    have ht : Touching (Family.plate frame K c g i) (Family.plate frame K c g j) :=
      ⟨f.box.lo, hf (fun d => ⟨le_rfl, f.box.ordered d⟩)⟩
    exact actual_nonedge_clear frame K c g hn i j hij hnon ht

theorem actual_ordinary_masks (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y) :
    OrdinaryMasks c (plates frame g.h g.h_pos (Family.profiles frame K c g)) := by
  intro p q hpq
  cases p with
  | inr w => exact Fin.elim0 w
  | inl i =>
      cases q with
      | inr w => exact Fin.elim0 w
      | inl j =>
          obtain ⟨_, _, hi, hj, he, hr⟩ := hpq
          exact Cross.ordinary_mask frame K c g hn
            (fun h => hi (congrArg Sum.inl h))
            (fun h => hj (congrArg Sum.inl h)) hr he

theorem actual_key_masks (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame)
    (hK : (frame.rectangle K).normal = .x)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y) :
    KeyMasks frame K (plates frame g.h g.h_pos (Family.profiles frame K c g)) := by
  intro q hq
  cases q with
  | inr w => exact Fin.elim0 w
  | inl j => exact Cross.key_mask frame K c g hK hn hq

end Canonical

/-- R7B in canonical coordinates: arbitrary repeated supports, one prescribed
original key, zero wedges, and the full binding-model Design conclusion. -/
theorem canonical_design (frame : EndpointFrame V) (K : V)
    (hB : IsTwoConnected frame.graph Finset.univ)
    (hK : (frame.rectangle K).normal = .x)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K := by
  letI : Nonempty V := ⟨K⟩
  obtain ⟨c⟩ := exists_cycleOrderData frame K hB
  let g := Geometry.data frame
  exact exists_design_of_geometric_checks frame K c g.h g.h_pos
    (Family.profiles frame K c g)
    (actual_static_clear frame K c g hK hn)
    (actual_contacts frame K c g hK hn)
    (actual_nonedge_clear frame K c g hn)
    (actual_ordinary_masks frame K c g hn)
    (actual_key_masks frame K c g hK hn)
    (Static.keyFrontClear frame K c g hK hn)
    (actual_extraction_clear frame K c g hn)

/-- Any prescribed original panel is the sole key of a two-normal cycle
block. The signed-axis pullback preserves every original support exactly. -/
theorem twoNormal_cycle_design (frame : EndpointFrame V) (K : V)
    (hB : IsTwoConnected frame.graph Finset.univ)
    (_hcard : 3 ≤ Fintype.card V) (htwo : TwoNormalFrame frame) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K := by
  obtain ⟨A, B, _, hn⟩ := htwo
  obtain ⟨H, _, hKH⟩ := hB.exists_neighbor_mem frame.graph (Finset.mem_univ K)
  let s := normalizeXY (frame.rectangle K).normal (frame.rectangle H).normal
  obtain ⟨hK', hn'⟩ := normalized_normals frame hn hKH
  apply (BlockAxisPerm.exists_prescribed_key_map_iff s frame K).mp
  apply canonical_design (BlockAxisPerm.mapFrame s frame) K
  · exact hB
  · exact hK'
  · exact hn'

theorem block_design (frame : EndpointFrame V) (K : V)
    (hB : IsBlock frame.graph Finset.univ)
    (hcard : 3 ≤ Fintype.card V) (htwo : TwoNormalFrame frame) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K :=
  twoNormal_cycle_design frame K hB.1 hcard htwo

/-- Discharge the shared block integration contract with the actual
two-normal construction, without any geometric realization hypothesis. -/
theorem twoNormalCycleRealization : BlockDesign.TwoNormalCycleRealization := by
  intro V _ _ frame K hB hcard _hK hn
  exact twoNormal_cycle_design frame K hB hcard
    (show TwoNormalFrame frame from ⟨Axis.z, Axis.x, by decide, hn⟩)

/-- An ambient graph block keeps its original rectangles literally when
viewed as a standalone input; every prescribed member can be its only key. -/
theorem design_on_block (frame : EndpointFrame V) (B : Finset V)
    (hB : IsBlock frame.graph B) (hcard : 3 ≤ B.card) (K : B)
    (htwo : TwoNormalFrame (BlockDesign.restrictFrame frame B)) :
    ∃ D : Design (BlockDesign.restrictFrame frame B), D.numAux = 0 ∧
      BlockAxisPerm.onlyOriginalKey D K ∧ D.keyCount = 1 := by
  obtain ⟨D, haux, hk⟩ := twoNormal_cycle_design
    (BlockDesign.restrictFrame frame B) K
    (BlockDesign.restrictFrame_twoConnected frame B hB.1)
    (by simpa only [Fintype.card_coe] using hcard) htwo
  exact ⟨D, haux, hk, BlockDesign.keyCount_of_onlyOriginalKey D K hk⟩

#print axioms actual_extraction_clear
#print axioms actual_static_clear
#print axioms canonical_design
#print axioms twoNormal_cycle_design
#print axioms block_design
#print axioms twoNormalCycleRealization
#print axioms design_on_block

end
end BlockTwoNormalCycle
end Conj1
