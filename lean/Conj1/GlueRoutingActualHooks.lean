import Mathlib
import Conj1.GlueRoutingApp

/- -/

namespace Conj1
namespace GlueRoutingApp

open GlueGeom GlueGeom.GlobalLayout BlockGeom BlockGeom.Caps

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

theorem actualXCapHook_envelope (s : GlobalLayout frame)
    (e : CapTerminal frame .x) {q : PlanePoint}
    (hq : q ∈ (actualXCapHook s e).carrier) :
    HookEnvelope (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) q := by
  classical
  by_cases hs : e.val.1 ∈ s.orderData.roots.selected
  · simp only [actualXCapHook, if_pos hs] at hq
    exact bottomHook_envelope
      (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)
      (routeWidth_lt frame).le hq
  · simp only [actualXCapHook, if_neg hs] at hq
    exact rightHook_envelope
      (privateCenter s e.val) (frame.rectangle e.val.1).support
      (-1/20) (routeWidth frame) (1/10) (routeWidth_pos frame)
      (by norm_num) (by norm_num) (by norm_num)
      (routeWidth_lt frame).le hq

theorem actualYCapHook_finite_envelope (s : GlobalLayout frame)
    (e : CapTerminal frame .y)
    (hd : ¬ s.distinguishedRootHost e.val.2 e.val.1)
    {q : PlanePoint} (hq : q ∈ (actualYCapHook s e).carrier) :
    HookEnvelope (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) q := by
  classical
  by_cases hb : yCapUsesBottom s e.val.1 e.val.2
  · simp only [actualYCapHook, if_neg hd, if_pos hb] at hq
    exact bottomHook_envelope
      (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)
      (routeWidth_lt frame).le hq
  · simp only [actualYCapHook, if_neg hd, if_neg hb] at hq
    exact leftHook_envelope
      (privateCenter s e.val) (frame.rectangle e.val.1).support
      (-1/20) (1/100) (routeWidth frame) (1/10)
      (routeWidth_pos frame) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (routeWidth_lt frame).le hq

theorem actualXYHook_envelope (s : GlobalLayout frame) (t : XYLayout s)
    (y x : V) {q : PlanePoint}
    (hq : q ∈ (actualXYHook s t y x).carrier) :
    HookEnvelope (frame.rectangle y).support (t.port y x).placement.height
      (routeWidth frame) (1/10) q := by
  cases hrole : (t.port y x).role with
  | ordinary =>
    simp only [actualXYHook, hrole] at hq
    exact rightHook_envelope
      (frame.rectangle y).support (t.port y x).placement.height
      0 (routeWidth frame) (1/10) (routeWidth_pos frame)
      (by norm_num) (by norm_num) (by norm_num)
      (routeWidth_lt frame).le hq
  | rootY =>
    simp only [actualXYHook, hrole] at hq
    exact leftHook_envelope
      (frame.rectangle y).support (t.port y x).placement.height
      0 (1/100) (routeWidth frame) (1/10)
      (routeWidth_pos frame) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (routeWidth_lt frame).le hq
  | bridge =>
    simp only [actualXYHook, hrole] at hq
    exact leftHook_envelope
      (frame.rectangle y).support (t.port y x).placement.height
      (11/20) (3/100) (routeWidth frame) (1/10)
      (routeWidth_pos frame) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (routeWidth_lt frame).le hq

theorem actualYCapHook_private_bound (s : GlobalLayout frame)
    (e : CapTerminal frame .y) {q : PlanePoint}
    (hq : q ∈ (actualYCapHook s e).carrier) :
    q 0 ≤ privateCenter s e.val+2 := by
  classical
  by_cases hd : s.distinguishedRootHost e.val.2 e.val.1
  · simp only [actualYCapHook, if_pos hd] at hq
    rcases verticalHook_envelope
      (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10)
      (routeWidth_pos frame) (by norm_num)
      (routeWidth_lt frame).le hq with hbox | hentry
    · exact hbox.2.1
    · linarith only [hentry.2.1, routeWidth_lt frame]
  · rcases actualYCapHook_finite_envelope s e hd hq with hbox | hentry
    · exact hbox.2.1
    · linarith only [hentry.2.1]

/-- Every actual Y cap hook remains strictly behind the macro-panel cut margin. -/
theorem actualYCapHook_left_bound (s : GlobalLayout frame)
    (e : CapTerminal frame .y) {q : PlanePoint}
    (hq : q ∈ (actualYCapHook s e).carrier) :
    q 0 ≤ globalCut frame-9/100 := by
  have hb := actualYCapHook_private_bound s e hq
  have hf := privateCenter_far s e.val
  dsimp only [globalCut]
  linarith only [hb, hf]

theorem actualMacroHook_envelope (s : GlobalLayout frame) (t : XYLayout s)
    (y : V) {q : PlanePoint}
    (hq : q ∈ (actualMacroHook s t y).carrier) :
    HookEnvelope ((t.bandData y).L+9/10) ((t.bandData y).B+8)
      (routeWidth frame) (1/10) q := by
  exact leftHook_envelope
    ((t.bandData y).L+9/10) ((t.bandData y).B+8)
    0 (1/100) (routeWidth frame) (1/10)
    (routeWidth_pos frame) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (routeWidth_lt frame).le hq

theorem actualXCapHook_subset_terminal
    (s : GlobalLayout frame) (t : XYLayout s)
    (e : CapTerminal frame .x) :
    (actualXCapHook s e).carrier ⊆ routingPlane ⁻¹'
      ((xTermCoordinates s t (.inl (.inl e))).obstacle (routeWidth frame) ∪
        (xTermCoordinates s t (.inl (.inl e))).lead
          (routeWidth frame) (routeBusY frame)) := by
  intro q hq
  exact RawTerminal.mem_of_hookEnvelope
    (Y := routeBusY frame)
    (finiteCapHookData
      (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (routeWidth_pos frame).le)
    (actualXCapHook_envelope s e hq)

theorem actualYCapHook_subset_terminal
    (s : GlobalLayout frame) (t : XYLayout s)
    (e : CapTerminal frame .y) :
    (actualYCapHook s e).carrier ⊆ routingPlane ⁻¹'
      ((yTermCoordinates s t (.inl e)).obstacle (routeWidth frame) ∪
        (yTermCoordinates s t (.inl e)).lead
          (routeWidth frame) (routeBusY frame)) := by
  classical
  intro q hq
  by_cases hd : s.distinguishedRootHost e.val.2 e.val.1
  · simp only [yTermCoordinates, if_pos hd]
    apply capUp_envelope_mem
      (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (routeBusY frame)
      (cap_entry_above_bus (frame := frame) e.val.1)
    simp only [actualYCapHook, if_pos hd] at hq
    exact verticalHook_envelope
      (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10)
      (routeWidth_pos frame) (by norm_num)
      (routeWidth_lt frame).le hq
  · simp only [yTermCoordinates, if_neg hd]
    exact RawTerminal.mem_of_hookEnvelope
      (Y := routeBusY frame)
      (finiteCapHookData
        (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (routeWidth_pos frame).le)
      (actualYCapHook_finite_envelope s e hd hq)

theorem actualXYHook_subset_terminal
    (s : GlobalLayout frame) (t : XYLayout s)
    (e : XYTerminal frame) :
    (actualXYHook s t e.val.1 e.val.2).carrier ⊆ routingPlane ⁻¹'
      ((xTermCoordinates s t (.inl (.inr e))).obstacle (routeWidth frame) ∪
        (xTermCoordinates s t (.inl (.inr e))).lead
          (routeWidth frame) (routeBusY frame)) := by
  intro q hq
  exact RawTerminal.mem_of_hookEnvelope
    (Y := routeBusY frame) (xyHookData s t e)
    (actualXYHook_envelope s t e.val.1 e.val.2 hq)

theorem actualMacroHook_subset_terminal
    (s : GlobalLayout frame) (t : XYLayout s)
    (y : YLabel frame) :
    (actualMacroHook s t y.val).carrier ⊆ routingPlane ⁻¹'
      ((yTermCoordinates s t (.inr y)).obstacle (routeWidth frame) ∪
        (yTermCoordinates s t (.inr y)).lead
          (routeWidth frame) (routeBusY frame)) := by
  intro q hq
  exact RawTerminal.mem_of_hookEnvelope
    (Y := routeBusY frame) (macroHookData s t y)
    (actualMacroHook_envelope s t y.val hq)

theorem actualXCapHook_overlaps_route
    (s : GlobalLayout frame) (t : XYLayout s)
    (e : CapTerminal frame .x) (route : Profile)
    (hlead : routingPlane ⁻¹'
      (xTermCoordinates s t (.inl (.inl e))).lead
        (routeWidth frame) (routeBusY frame) ⊆ route.carrier) :
    (interior route.carrier ∩
      interior (actualXCapHook s e).carrier).Nonempty := by
  classical
  have hentry :=
    (RawTerminal.hookEntry_subset
      (Y := routeBusY frame)
      (finiteCapHookData
        (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (routeWidth_pos frame).le)
      (routeWidth_pos frame) (by norm_num)).trans hlead
  by_cases hs : e.val.1 ∈ s.orderData.roots.selected
  · simpa only [actualXCapHook, if_pos hs] using
      bottomHook_overlaps_route
        (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (1/10)
        (routeWidth_pos frame) (by norm_num) route hentry
  · simpa only [actualXCapHook, if_neg hs] using
      rightHook_overlaps_route
        (privateCenter s e.val) (frame.rectangle e.val.1).support
        (-1/20) (routeWidth frame) (1/10)
        (routeWidth_pos frame) (by norm_num) (by norm_num)
        route hentry

theorem actualYCapHook_overlaps_route
    (s : GlobalLayout frame) (t : XYLayout s)
    (e : CapTerminal frame .y) (route : Profile)
    (hlead : routingPlane ⁻¹'
      (yTermCoordinates s t (.inl e)).lead
        (routeWidth frame) (routeBusY frame) ⊆ route.carrier) :
    (interior route.carrier ∩
      interior (actualYCapHook s e).carrier).Nonempty := by
  classical
  by_cases hd : s.distinguishedRootHost e.val.2 e.val.1
  · have hl : routingPlane ⁻¹'
        (capUpCoordinates (privateCenter s e.val)
          (frame.rectangle e.val.1).support (routeWidth frame)).lead
            (routeWidth frame) (routeBusY frame) ⊆ route.carrier := by
      simpa only [yTermCoordinates, if_pos hd, capUpCoordinates] using hlead
    have hentry :=
      (capUp_entry_subset_lead
        (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (routeBusY frame)
        (routeWidth_pos frame)
        (cap_entry_above_bus (frame := frame) e.val.1)).trans hl
    simpa only [actualYCapHook, if_pos hd] using
      verticalHook_overlaps_route
        (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (1/10)
        (routeWidth_pos frame) (by norm_num) route hentry
  · have hl : routingPlane ⁻¹'
        (finiteCapCoordinates (privateCenter s e.val)
          (frame.rectangle e.val.1).support).lead
            (routeWidth frame) (routeBusY frame) ⊆ route.carrier := by
      simpa only [yTermCoordinates, if_neg hd] using hlead
    have hentry :=
      (RawTerminal.hookEntry_subset
        (Y := routeBusY frame)
        (finiteCapHookData
          (privateCenter s e.val) (frame.rectangle e.val.1).support
          (routeWidth frame) (routeWidth_pos frame).le)
        (routeWidth_pos frame) (by norm_num)).trans hl
    by_cases hb : yCapUsesBottom s e.val.1 e.val.2
    · simpa only [actualYCapHook, if_neg hd, if_pos hb] using
        bottomHook_overlaps_route
          (privateCenter s e.val) (frame.rectangle e.val.1).support
          (routeWidth frame) (1/10)
          (routeWidth_pos frame) (by norm_num) route hentry
    · simpa only [actualYCapHook, if_neg hd, if_neg hb] using
        leftHook_overlaps_route
          (privateCenter s e.val) (frame.rectangle e.val.1).support
          (-1/20) (1/100) (routeWidth frame) (1/10)
          (routeWidth_pos frame) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) route hentry

theorem actualXYHook_overlaps_route
    (s : GlobalLayout frame) (t : XYLayout s)
    (e : XYTerminal frame) (route : Profile)
    (hlead : routingPlane ⁻¹'
      (xTermCoordinates s t (.inl (.inr e))).lead
        (routeWidth frame) (routeBusY frame) ⊆ route.carrier) :
    (interior route.carrier ∩
      interior (actualXYHook s t e.val.1 e.val.2).carrier).Nonempty := by
  have hentry :=
    (RawTerminal.hookEntry_subset
      (Y := routeBusY frame) (xyHookData s t e)
      (routeWidth_pos frame) (by norm_num)).trans hlead
  cases hrole : (t.port e.val.1 e.val.2).role with
  | ordinary =>
    simpa only [actualXYHook, hrole] using
      rightHook_overlaps_route
        (frame.rectangle e.val.1).support
        (t.port e.val.1 e.val.2).placement.height
        0 (routeWidth frame) (1/10)
        (routeWidth_pos frame) (by norm_num) (by norm_num)
        route hentry
  | rootY =>
    simpa only [actualXYHook, hrole] using
      leftHook_overlaps_route
        (frame.rectangle e.val.1).support
        (t.port e.val.1 e.val.2).placement.height
        0 (1/100) (routeWidth frame) (1/10)
        (routeWidth_pos frame) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) route hentry
  | bridge =>
    simpa only [actualXYHook, hrole] using
      leftHook_overlaps_route
        (frame.rectangle e.val.1).support
        (t.port e.val.1 e.val.2).placement.height
        (11/20) (3/100) (routeWidth frame) (1/10)
        (routeWidth_pos frame) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) route hentry

theorem actualMacroHook_overlaps_route
    (s : GlobalLayout frame) (t : XYLayout s)
    (y : YLabel frame) (route : Profile)
    (hlead : routingPlane ⁻¹'
      (yTermCoordinates s t (.inr y)).lead
        (routeWidth frame) (routeBusY frame) ⊆ route.carrier) :
    (interior route.carrier ∩
      interior (actualMacroHook s t y.val).carrier).Nonempty := by
  have hentry :=
    (RawTerminal.hookEntry_subset
      (Y := routeBusY frame) (macroHookData s t y)
      (routeWidth_pos frame) (by norm_num)).trans hlead
  exact leftHook_overlaps_route
    ((t.bandData y.val).L+9/10) ((t.bandData y.val).B+8)
    0 (1/100) (routeWidth frame) (1/10)
    (routeWidth_pos frame) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) route hentry

end
end GlueRoutingApp
end Conj1

#print axioms Conj1.GlueRoutingApp.actualXCapHook_subset_terminal
#print axioms Conj1.GlueRoutingApp.actualYCapHook_subset_terminal
#print axioms Conj1.GlueRoutingApp.actualXYHook_subset_terminal
#print axioms Conj1.GlueRoutingApp.actualMacroHook_subset_terminal
#print axioms Conj1.GlueRoutingApp.actualXCapHook_overlaps_route
#print axioms Conj1.GlueRoutingApp.actualYCapHook_overlaps_route
#print axioms Conj1.GlueRoutingApp.actualXYHook_overlaps_route
#print axioms Conj1.GlueRoutingApp.actualMacroHook_overlaps_route
#print axioms Conj1.GlueRoutingApp.actualYCapHook_left_bound
