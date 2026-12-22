import Mathlib
import Conj1.GlueRouteWordsCore

/-!
# The actual Y routing core word

Top-host occurrences remain tagged by their cycle block, even when their
owners agree. Every Y label also retains its macro anchor. The physical
coordinates are the same coordinates used by GlueRoutingApp.yTermCoordinates.
-/

namespace Conj1
namespace GlueRouteWords

open GlueGeom GlueRoutingApp GlueGateLayout

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}
variable {orders : GlobalOrderData frame.graph (frameColor frame)}

theorem y_privateSlot_lt_of_depth_lt {d e : ℕ} (hde : d < e)
    (i j : Fin (Fintype.card V)) :
    globalPrivateSlot frame e i < globalPrivateSlot frame d j := by
  have hi := (globalPrivateSlot_inside frame e i).2
  have hj := (globalPrivateSlot_inside frame d j).1
  have hg := globalCapOrigin_gap frame hde
  have hd := globalDelta_one_le frame
  linarith only [hi,hj,hg,hd]

variable (c : GateChoices orders) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)

/-- Coordinates of tagged occurrences in the unchanged compatible Y word. -/
def yOccurrenceX : YOccurrence orders → ℝ
  | .inl B => privateCenter (c.toGlobalLayout h hh hs)
      (topVertex orders B, (topOwner orders B).val)
  | .inr y => xyBusX (globalSupportMin frame)
      ((c.toXYLayout h hh hs).band y.val, ⟨0,Fintype.card_pos⟩)

theorem yOccurrence_top_lt_macro (B : TopHost orders) (y : GlueGateLayout.YLabel frame) :
    yOccurrenceX c h hh hs (.inl B) < yOccurrenceX c h hh hs (.inr y) := by
  have ht := privateCenter_far (c.toGlobalLayout h hh hs)
    (topVertex orders B, (topOwner orders B).val)
  have hb := (xyBusX_bounds (globalSupportMin frame)
    ((c.toXYLayout h hh hs).band y.val, (⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)))).1
  change privateCenter _ _ < xyBusX _ _
  linarith only [ht,hb]

/-- Reading the real horizontal axis reads the tagged Y word forwards. -/
theorem yOccurrence_position_lt (a b : YOccurrence orders)
    (hab : yOccurrenceX c h hh hs a < yOccurrenceX c h hh hs b) :
    c.yPosition a < c.yPosition b := by
  rcases a with B | y <;> rcases b with C | z
  · apply (c.yPosition_top_lt_iff_depth h hh hs B C).mpr
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt | heq
    · have hg := y_privateSlot_lt_of_depth_lt (frame := frame) hlt
        ((c.toGlobalLayout h hh hs).index (topOwner orders C).val)
        ((c.toGlobalLayout h hh hs).index (topOwner orders B).val)
      change privateCenter (c.toGlobalLayout h hh hs)
          (topVertex orders C, (topOwner orders C).val) <
        privateCenter (c.toGlobalLayout h hh hs)
          (topVertex orders B, (topOwner orders B).val) at hg
      exact (not_lt_of_gt hg) hab
    · have hv := (c.toGlobalLayout h hh hs).depth.injective heq
      have hBC : B = C := topVertex_injective orders hv
      subst C
      exact lt_irrefl _ hab
  · exact c.yPosition_top_lt_macro B z
  · exact False.elim ((not_lt_of_gt (yOccurrence_top_lt_macro c h hh hs C y)) hab)
  · apply (c.yPosition_macro_lt_iff_band h hh hs y z).mpr
    have hcode := (xyBusX_lt_iff_code_reverse (globalSupportMin frame)
      ((c.toXYLayout h hh hs).band y.val, (⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)))
      ((c.toXYLayout h hh hs).band z.val, (⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)))).mp hab
    rcases (xyBusCode_lt_iff_lex _ _).mp hcode with hb | ⟨_, hslot⟩
    · exact hb
    · exact False.elim ((lt_irrefl _) hslot)

/- -/
theorem y_core_has_occurrence (e : YTerm frame)
    (he : (yTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).core) :
    ∃ a : YOccurrence orders, c.yOccurrenceLabel a = yTermLabel e ∧
      yOccurrenceX c h hh hs a =
        (yTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).x := by
  classical
  cases e with
  | inl p =>
    have hd : (c.toGlobalLayout h hh hs).distinguishedRootHost p.val.2 p.val.1 := by
      by_contra hn
      simpa [yTermCoordinates, hn, finiteCapCoordinates] using he
    obtain ⟨B,howner,hvertex⟩ :=
      (c.distinguishedRootHost_iff_topHost h hh hs p.val.2 p.val.1
        p.property.2.1 p.property.1).mp hd
    refine ⟨.inl B, ?_, ?_⟩
    · apply Subtype.ext
      exact howner
    · change privateCenter (c.toGlobalLayout h hh hs)
        (topVertex orders B, (topOwner orders B).val) = _
      rw [hvertex,howner]
      simp [yTermCoordinates,hd]
  | inr y => exact ⟨.inr y,rfl,rfl⟩

/-- The literal Y core nonalternation required by the numerical channel input,
proved from the SAME constructed GateChoices without an extra word premise. -/
theorem y_core_nonalternating :
    CoreNonAlternating
      (fun e => (yTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).core)
      yTermLabel
      (fun e => (yTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).x) := by
  classical
  let occurrence := fun e he => (y_core_has_occurrence c h hh hs e he).choose
  have hoccurrence := fun e he => (y_core_has_occurrence c h hh hs e he).choose_spec
  apply core_nonalternating_of_word_positions _ _ _
    (c.sortedHosts.map (topOwner orders) ++ c.bandNames.reverse) c.yword
    (fun e he => c.yWordPosition (occurrence e he))
  · intro e he
    exact (c.yWordPosition_label (occurrence e he)).trans (hoccurrence e he).1
  · intro e f he hf hef
    have ho : yOccurrenceX c h hh hs (occurrence e he) <
        yOccurrenceX c h hh hs (occurrence f hf) := by
      rw [(hoccurrence e he).2, (hoccurrence f hf).2]
      exact hef
    exact yOccurrence_position_lt c h hh hs (occurrence e he) (occurrence f hf) ho

#print axioms yOccurrence_position_lt
#print axioms y_core_has_occurrence
#print axioms y_core_nonalternating

end
end GlueRouteWords
end Conj1
