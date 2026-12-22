import Mathlib
import Conj1.GlueRoutingActualHooks

namespace Conj1
namespace GlueRoutingApp

noncomputable section
attribute [local instance] Classical.propDecidable
open GlueGeom GlueGeom.GlobalLayout BlockGeom BlockGeom.Caps

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

/-- Properties of the actual, attached profiles. Every field below is
proved by the channel and positive-area hook construction in this file. -/
structure ClassRouteFacts (s : GlobalLayout frame) (t : XYLayout s)
    (Cx : XLabel frame → Profile) (Cy : YLabel frame → Profile) : Prop where
  capX_gate : ∀ (e : CapTerminal frame .x) (p : CapPort (s.capData e.val.1)),
    s.capChoice e.val.1 e.val.2 = some p →
    (s.capHostReferenceGate e.val.1 p).closed ⊆ (Cx ⟨e.val.2,e.property.2.1⟩).carrier
  capY_gate : ∀ (e : CapTerminal frame .y) (p : CapPort (s.capData e.val.1)),
    s.capChoice e.val.1 e.val.2 = some p →
    (s.capHostReferenceGate e.val.1 p).closed ⊆ (Cy ⟨e.val.2,e.property.2.1⟩).carrier
  xy_gate : ∀ e : XYTerminal frame,
    (t.xHostReferenceGate e.val.1 e.val.2).closed ⊆ (Cx ⟨e.val.2,e.property.2.1⟩).carrier
  macro_gate : ∀ y : YLabel frame, t.hasMacro y.val →
    (t.bandData y.val).gate.closed ⊆ (Cy y).carrier
  separateX : ∀ a b : XLabel frame, a ≠ b → Disjoint (Cx a).carrier (Cx b).carrier
  separateY : ∀ a b : YLabel frame, a ≠ b → Disjoint (Cy a).carrier (Cy b).carrier
  capX_window : ∀ (e : CapTerminal frame .x) (a : XLabel frame)
    (p : CapPort (s.capData e.val.1)), s.capChoice e.val.1 e.val.2 = some p →
    XYLayout.ThroughOwnGate (Cx a).carrier (s.capReferenceWindow e.val.1 e.val.2)
      (a.val = e.val.2) (s.capHostReferenceGate e.val.1 p)
  capY_window : ∀ (e : CapTerminal frame .y) (a : YLabel frame)
    (p : CapPort (s.capData e.val.1)), s.capChoice e.val.1 e.val.2 = some p →
    XYLayout.ThroughOwnGate (Cy a).carrier (s.capReferenceWindow e.val.1 e.val.2)
      (a.val = e.val.2) (s.capHostReferenceGate e.val.1 p)
  xy_window : ∀ (e : XYTerminal frame) (a : XLabel frame),
    XYLayout.ThroughOwnGate (Cx a).carrier (t.xyReferenceWindow e.val.1 e.val.2)
      (a.val = e.val.2) (t.xHostReferenceGate e.val.1 e.val.2)
  macro_window : ∀ y a : YLabel frame, t.hasMacro y.val →
    XYLayout.ThroughOwnGate (Cy a).carrier (t.macroReferenceBox y.val).closed
      (a.val = y.val) (t.bandData y.val).gate
  left : ∀ y : YLabel frame, ∀ q ∈ (Cy y).carrier, q 0 ≤ globalCut frame-9/100

structure ClassRouteProfiles (s : GlobalLayout frame) (t : XYLayout s) where
  xprofile : XLabel frame → Profile
  yprofile : YLabel frame → Profile
  facts : ClassRouteFacts s t xprofile yprofile

/-- Reindexing preserves all routing properties on the literal terminals. -/
structure RawProfiles {I L : Type*} (lab : I → L) (D : I → RawTerminal)
    (w Y right : ℝ) where
  profile : L → Profile
  lead_subset : ∀ i, routingPlane ⁻¹' (D i).lead w Y ⊆ (profile (lab i)).carrier
  disjoint : ∀ a b, a ≠ b → Disjoint (profile a).carrier (profile b).carrier
  entry : ∀ a i p, p ∈ (profile a).carrier →
    p ∈ routingPlane ⁻¹' (D i).obstacle w → p ∈ routingPlane ⁻¹' (D i).virtualGate w
  foreign : ∀ a i, a ≠ lab i → Disjoint (profile a).carrier (routingPlane ⁻¹' (D i).obstacle w)
  right_bound : ∀ a p, p ∈ (profile a).carrier → p 0 ≤ right
  terminal_disjoint : ∀ i j, i ≠ j →
    Disjoint (routingPlane ⁻¹' ((D i).obstacle w ∪ (D i).lead w Y))
      (routingPlane ⁻¹' ((D j).obstacle w ∪ (D j).lead w Y))

theorem ChannelInput.regions_disjoint {L : Type*} (d : ChannelInput L)
    (i j : Fin d.n) (hne : i ≠ j) :
    Disjoint (d.obstacle i ∪ d.lead i) (d.obstacle j ∪ d.lead j) := by
  have hd := terminalK_disjoint_of_numeric d.isB d.finite d.x d.u d.v d.radius d.length
    d.w d.busY d.slots d.horizontal d.crossing d.obstacle_test d.obstacles_disjoint i j hne
  simpa only [ChannelInput.obstacle,ChannelInput.lead,Set.preimage_union,Set.union_comm]
    using hd.preimage routingPlane

def xRawProfiles (s : GlobalLayout frame) (t : XYLayout s)
    (hNA : CoreNonAlternating (fun e => (xTermCoordinates s t e).core) (xTermLabel s)
      (fun e => (xTermCoordinates s t e).x)) :
    RawProfiles (xTermLabel s) (xTermCoordinates s t) (routeWidth frame) (routeBusY frame)
      (routeRightX frame) := by
  let S := xSlots s t
  let d := xChannelInput s t hNA
  let C := channelProfiles d
  refine {
    profile := C.profile
    lead_subset := ?_
    disjoint := C.disjoint
    entry := ?_
    foreign := ?_
    right_bound := ?_
    terminal_disjoint := ?_ }
  · intro e
    have he := C.lead_subset (S.index e)
    change routingPlane ⁻¹' (xTermCoordinates s t (S.item (S.index e))).lead
      (routeWidth frame) (routeBusY frame) ⊆ (C.profile (xTermLabel s (S.item (S.index e)))).carrier at he
    simpa only [S.item_index] using he
  · intro a e p hp ho
    have he := C.entry a (S.index e) p hp
    change p ∈ routingPlane ⁻¹' (xTermCoordinates s t (S.item (S.index e))).obstacle (routeWidth frame) →
      p ∈ routingPlane ⁻¹' (xTermCoordinates s t (S.item (S.index e))).virtualGate (routeWidth frame) at he
    simp only [S.item_index] at he
    exact he ho
  · intro a e hne
    have hn : a ≠ d.label (S.index e) := by
      change a ≠ xTermLabel s (S.item (S.index e))
      simpa only [S.item_index] using hne
    have he := C.foreign a (S.index e) hn
    change Disjoint (C.profile a).carrier
      (routingPlane ⁻¹' (xTermCoordinates s t (S.item (S.index e))).obstacle (routeWidth frame)) at he
    simpa only [S.item_index] using he
  · intro a p hp
    exact (C.contained a hp).1.2
  · intro e f hne
    have hn : S.index e ≠ S.index f := by
      intro he
      apply hne
      simpa only [S.item_index] using congrArg S.item he
    have he := d.regions_disjoint (S.index e) (S.index f) hn
    change Disjoint
      (routingPlane ⁻¹' ((xTermCoordinates s t (S.item (S.index e))).obstacle (routeWidth frame) ∪
        (xTermCoordinates s t (S.item (S.index e))).lead (routeWidth frame) (routeBusY frame)))
      (routingPlane ⁻¹' ((xTermCoordinates s t (S.item (S.index f))).obstacle (routeWidth frame) ∪
        (xTermCoordinates s t (S.item (S.index f))).lead (routeWidth frame) (routeBusY frame))) at he
    simpa only [S.item_index] using he

def yRawProfiles (s : GlobalLayout frame) (t : XYLayout s)
    (hNA : CoreNonAlternating (fun e => (yTermCoordinates s t e).core) yTermLabel
      (fun e => (yTermCoordinates s t e).x)) :
    RawProfiles yTermLabel (yTermCoordinates s t) (routeWidth frame) (routeBusY frame)
      (routeRightY frame) := by
  let S := ySlots s t
  let d := yChannelInput s t hNA
  let C := channelProfiles d
  refine {
    profile := C.profile
    lead_subset := ?_
    disjoint := C.disjoint
    entry := ?_
    foreign := ?_
    right_bound := ?_
    terminal_disjoint := ?_ }
  · intro e
    have he := C.lead_subset (S.index e)
    change routingPlane ⁻¹' (yTermCoordinates s t (S.item (S.index e))).lead
      (routeWidth frame) (routeBusY frame) ⊆ (C.profile (yTermLabel (S.item (S.index e)))).carrier at he
    simpa only [S.item_index] using he
  · intro a e p hp ho
    have he := C.entry a (S.index e) p hp
    change p ∈ routingPlane ⁻¹' (yTermCoordinates s t (S.item (S.index e))).obstacle (routeWidth frame) →
      p ∈ routingPlane ⁻¹' (yTermCoordinates s t (S.item (S.index e))).virtualGate (routeWidth frame) at he
    simp only [S.item_index] at he
    exact he ho
  · intro a e hne
    have hn : a ≠ d.label (S.index e) := by
      change a ≠ yTermLabel (S.item (S.index e))
      simpa only [S.item_index] using hne
    have he := C.foreign a (S.index e) hn
    change Disjoint (C.profile a).carrier
      (routingPlane ⁻¹' (yTermCoordinates s t (S.item (S.index e))).obstacle (routeWidth frame)) at he
    simpa only [S.item_index] using he
  · intro a p hp
    exact (C.contained a hp).1.2
  · intro e f hne
    have hn : S.index e ≠ S.index f := by
      intro he
      apply hne
      simpa only [S.item_index] using congrArg S.item he
    have he := d.regions_disjoint (S.index e) (S.index f) hn
    change Disjoint
      (routingPlane ⁻¹' ((yTermCoordinates s t (S.item (S.index e))).obstacle (routeWidth frame) ∪
        (yTermCoordinates s t (S.item (S.index e))).lead (routeWidth frame) (routeBusY frame)))
      (routingPlane ⁻¹' ((yTermCoordinates s t (S.item (S.index f))).obstacle (routeWidth frame) ∪
        (yTermCoordinates s t (S.item (S.index f))).lead (routeWidth frame) (routeBusY frame))) at he
    simpa only [S.item_index] using he

section ActualAttachment

variable {I J L : Type*} [Fintype J] [DecidableEq J] [DecidableEq L]
variable {lab : I → L} {D : I → RawTerminal} {w Y right : ℝ}

structure RawHookFamily (C : RawProfiles lab D w Y right) where
  term : J → I
  injective : Function.Injective term
  hook : J → Profile
  window : J → Set PlanePoint
  gate : J → Set PlanePoint
  meet : ∀ j, (interior (C.profile (lab (term j))).carrier ∩ interior (hook j).carrier).Nonempty
  contained : ∀ j, (hook j).carrier ⊆ routingPlane ⁻¹' ((D (term j)).obstacle w ∪ (D (term j)).lead w Y)
  gate_subset : ∀ j, gate j ⊆ (hook j).carrier
  own_window : ∀ j p, p ∈ (hook j).carrier → p ∈ window j → p ∈ gate j
  window_obstacle : ∀ j, window j ⊆ routingPlane ⁻¹' (D (term j)).obstacle w
  window_clear : ∀ j, Disjoint (routingPlane ⁻¹' (D (term j)).virtualGate w) (window j)

variable {C : RawProfiles lab D w Y right}

def RawHookFamily.attach (H : RawHookFamily (J := J) C) (a : L) : Profile :=
  attachHooks (fun j => lab (H.term j)) C.profile H.hook H.meet a

theorem RawHookFamily.attach_gate (H : RawHookFamily (J := J) C) (j : J) :
    H.gate j ⊆ (H.attach (lab (H.term j))).carrier :=
  attachHooks_contains_gate _ _ _ H.meet H.gate H.gate_subset j

theorem RawHookFamily.attach_disjoint (H : RawHookFamily (J := J) C)
    (a b : L) (hne : a ≠ b) : Disjoint (H.attach a).carrier (H.attach b).carrier := by
  apply attachHooks_disjoint (fun j => lab (H.term j)) C.profile H.hook H.meet
    (fun j => routingPlane ⁻¹' (D (H.term j)).lead w Y)
    (fun j => routingPlane ⁻¹' (D (H.term j)).obstacle w)
    (fun j => C.lead_subset (H.term j)) C.disjoint
    (fun a j hn => C.foreign a (H.term j) hn) H.contained ?_ a b hne
  intro i j hij
  have hn : H.term i ≠ H.term j := fun he => hij (congrArg lab he)
  exact C.terminal_disjoint (H.term i) (H.term j) hn

theorem RawHookFamily.attach_window (H : RawHookFamily (J := J) C) (a : L) (j : J) :
    ∀ p ∈ (H.attach a).carrier, p ∈ H.window j → a = lab (H.term j) ∧ p ∈ H.gate j := by
  apply attachHooks_through_actual_gate (fun j => lab (H.term j)) C.profile H.hook H.meet
    H.window H.gate ?_ H.own_window ?_ a j
  · exact base_disjoint_actual_window C.profile
      (fun j => routingPlane ⁻¹' (D (H.term j)).obstacle w)
      (fun j => routingPlane ⁻¹' (D (H.term j)).virtualGate w)
      H.window H.window_obstacle (fun a j p => C.entry a (H.term j) p) H.window_clear
  · apply hooks_disjoint_other_windows H.hook
      (fun j => routingPlane ⁻¹' (D (H.term j)).obstacle w)
      (fun j => routingPlane ⁻¹' (D (H.term j)).lead w Y)
      H.window H.contained H.window_obstacle
    intro i j hij
    exact C.terminal_disjoint _ _ (fun he => hij (H.injective he))

theorem RawHookFamily.attach_bound (H : RawHookFamily (J := J) C) (r : ℝ)
    (hbase : ∀ a p, p ∈ (C.profile a).carrier → p 0 ≤ r)
    (hhook : ∀ j p, p ∈ (H.hook j).carrier → p 0 ≤ r) (a : L) :
    ∀ p ∈ (H.attach a).carrier, p 0 ≤ r :=
  attachHooks_subset _ _ _ H.meet {p | p 0 ≤ r} hbase hhook a

end ActualAttachment

abbrev XHookIndex (frame : EndpointFrame V) := CapTerminal frame .x ⊕ XYTerminal frame

instance : Fintype (XHookIndex frame) := by
  classical
  unfold XHookIndex
  infer_instance
instance : DecidableEq (XHookIndex frame) := Classical.typeDecidableEq _

def xActualHookFamily (s : GlobalLayout frame) (t : XYLayout s)
    (C : RawProfiles (xTermLabel s) (xTermCoordinates s t) (routeWidth frame) (routeBusY frame)
      (routeRightX frame)) : RawHookFamily (J := XHookIndex frame) C := by
  refine {
    term := Sum.inl
    injective := Sum.inl_injective
    hook := fun e => match e with
      | .inl e => actualXCapHook s e
      | .inr e => actualXYHook s t e.val.1 e.val.2
    window := fun e => xTermWindow s t (.inl e)
    gate := fun e => match e with
      | .inl e => (actualXCapGate s e).closed
      | .inr e => (t.xHostReferenceGate e.val.1 e.val.2).closed
    meet := ?_, contained := ?_, gate_subset := ?_, own_window := ?_,
    window_obstacle := fun e => (xTerm_window_compatible s t (.inl e)).1
    window_clear := fun e => (xTerm_window_compatible s t (.inl e)).2 }
  · intro e
    cases e with
    | inl e => exact actualXCapHook_overlaps_route s t e _ (C.lead_subset (.inl (.inl e)))
    | inr e => exact actualXYHook_overlaps_route s t e _ (C.lead_subset (.inl (.inr e)))
  · intro e
    cases e with
    | inl e => exact actualXCapHook_subset_terminal s t e
    | inr e => exact actualXYHook_subset_terminal s t e
  · intro e
    cases e with
    | inl e => exact actualXCapHook_contains_gate s e
    | inr e => exact actualXYHook_contains_gate s t e.val.1 e.val.2
  · intro e p hp hw
    cases e with
    | inl e =>
        apply actualXCapHook_window s e hp
        rw [xCap_referenceWindow_eq s e]
        exact hw
    | inr e => exact actualXYHook_window s t e.val.1 e.val.2 hp hw

def yActualHookFamily (s : GlobalLayout frame) (t : XYLayout s)
    (C : RawProfiles yTermLabel (yTermCoordinates s t) (routeWidth frame) (routeBusY frame)
      (routeRightY frame)) : RawHookFamily (J := YTerm frame) C := by
  refine {
    term := id
    injective := Function.injective_id
    hook := fun e => match e with
      | .inl e => actualYCapHook s e
      | .inr y => actualMacroHook s t y.val
    window := yTermWindow s t
    gate := fun e => match e with
      | .inl e => (actualYCapGate s e).closed
      | .inr y => (t.bandData y.val).gate.closed
    meet := ?_, contained := ?_, gate_subset := ?_, own_window := ?_,
    window_obstacle := fun e => (yTerm_window_compatible s t e).1
    window_clear := fun e => (yTerm_window_compatible s t e).2 }
  · intro e
    cases e with
    | inl e => exact actualYCapHook_overlaps_route s t e _ (C.lead_subset (.inl e))
    | inr y => exact actualMacroHook_overlaps_route s t y _ (C.lead_subset (.inr y))
  · intro e
    cases e with
    | inl e => exact actualYCapHook_subset_terminal s t e
    | inr y => exact actualMacroHook_subset_terminal s t y
  · intro e
    cases e with
    | inl e => exact actualYCapHook_contains_gate s e
    | inr y => exact actualMacroHook_contains_gate s t y.val
  · intro e p hp hw
    cases e with
    | inl e => exact actualYCapHook_window s e hp hw
    | inr y => exact actualMacroHook_window s t y.val hp hw

def classRouteProfiles (s : GlobalLayout frame) (t : XYLayout s)
    (hXNA : CoreNonAlternating (fun e => (xTermCoordinates s t e).core) (xTermLabel s)
      (fun e => (xTermCoordinates s t e).x))
    (hYNA : CoreNonAlternating (fun e => (yTermCoordinates s t e).core) yTermLabel
      (fun e => (yTermCoordinates s t e).x)) : ClassRouteProfiles s t := by
  let CX := xRawProfiles s t hXNA
  let CY := yRawProfiles s t hYNA
  let HX := xActualHookFamily s t CX
  let HY := yActualHookFamily s t CY
  refine { xprofile := HX.attach, yprofile := HY.attach, facts := {
    capX_gate := ?_, capY_gate := ?_, xy_gate := ?_, macro_gate := ?_,
    separateX := HX.attach_disjoint, separateY := HY.attach_disjoint,
    capX_window := ?_, capY_window := ?_, xy_window := ?_, macro_window := ?_, left := ?_ } }
  · intro e p hp
    have hg := HX.attach_gate (.inl e)
    change (actualXCapGate s e).closed ⊆ (HX.attach ⟨e.val.2,e.property.2.1⟩).carrier at hg
    rw [actualXCapGate_eq s e hp] at hg
    exact hg
  · intro e p hp
    have hg := HY.attach_gate (.inl e)
    change (actualYCapGate s e).closed ⊆ (HY.attach ⟨e.val.2,e.property.2.1⟩).carrier at hg
    rw [actualYCapGate_eq s e hp] at hg
    exact hg
  · intro e
    exact HX.attach_gate (.inr e)
  · intro y _
    exact HY.attach_gate (.inr y)
  · intro e a p hp q hq hw
    have hw' : q ∈ HX.window (.inl e) := by
      change q ∈ (s.capReferenceBox e.val.1 e.val.2).closed
      rw [← xCap_referenceWindow_eq s e]
      exact hw
    obtain ⟨ha,hg⟩ := HX.attach_window a (.inl e) q hq hw'
    refine ⟨congrArg Subtype.val ha,?_⟩
    change q ∈ (actualXCapGate s e).closed at hg
    rw [actualXCapGate_eq s e hp] at hg
    exact hg
  · intro e a p hp q hq hw
    obtain ⟨ha,hg⟩ := HY.attach_window a (.inl e) q hq hw
    refine ⟨congrArg Subtype.val ha,?_⟩
    change q ∈ (actualYCapGate s e).closed at hg
    rw [actualYCapGate_eq s e hp] at hg
    exact hg
  · intro e a q hq hw
    obtain ⟨ha,hg⟩ := HX.attach_window a (.inr e) q hq hw
    exact ⟨congrArg Subtype.val ha,hg⟩
  · intro y a _ q hq hw
    obtain ⟨ha,hg⟩ := HY.attach_window a (.inr y) q hq hw
    exact ⟨congrArg Subtype.val ha,hg⟩
  · intro y
    apply HY.attach_bound (globalCut frame-9/100) ?_ ?_ y
    · intro a p hp
      have hb := CY.right_bound a p hp
      change p 0 ≤ globalCut frame-1 at hb
      linarith only [hb]
    · intro e p hp
      cases e with
      | inl e => exact actualYCapHook_left_bound s e hp
      | inr y => exact actualMacroHook_left_bound s t y.val hp

end
end GlueRoutingApp
end Conj1

#print axioms Conj1.GlueRoutingApp.xRawProfiles
#print axioms Conj1.GlueRoutingApp.yRawProfiles
#print axioms Conj1.GlueRoutingApp.classRouteProfiles
