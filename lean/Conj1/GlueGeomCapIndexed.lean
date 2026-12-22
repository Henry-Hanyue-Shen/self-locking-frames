import Mathlib
import Conj1.GlueGeomKeyIndex
import Conj1.GlueGeomCoordinates
import Conj1.GlueGeomCapsBridges
import Conj1.GlueGeomCapsGlobal
import Conj1.GlueGeomCapSeparation

/-!
# Graph-selected final cap material

Each edge chooses exactly one port menu. In particular an ordinary bridge
replaces its ordinary port by the full XZ/YZ plugin, and a root-Y cyclic edge
uses the finite receiver with its retained frame precisely at a selected
root-host edge. Lists contain all neighbours, including those deleted earlier.

Layout consists only of the single actual combinatorial order, a label index,
an independent depth index, and thickness. This file needs no routing or
final-profile existence premise; X/Y routing is a different construction.
-/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

structure GlobalLayout (frame : EndpointFrame V) where
  orderData : GlobalOrderData frame.graph (frameColor frame)
  index : V ≃ Fin (Fintype.card V)
  depth : V ≃ Fin (Fintype.card V)
  h : ℝ
  hpos : 0 < h
  hsmall : h < 1/1000

namespace GlobalLayout

variable {frame : EndpointFrame V} (s : GlobalLayout frame)

def capData (z : V) : Data := globalCapData frame (s.depth z).val s.h s.hpos s.hsmall

def xPort (z v : V) : XPort (s.capData z) :=
  globalXPort frame (s.depth z).val (s.index v) v s.h s.hpos s.hsmall

def yPort (z v : V) : YPort (s.capData z) :=
  globalYPort frame (s.depth z).val (s.index v) v s.h s.hpos s.hsmall

def distinguishedRootHost (r v : V) : Prop :=
  ∃ B : {B : Finset V // IsCycleBlock frame.graph B},
    s.orderData.roots.root B = r ∧ s.orderData.roots.host B = v

def labels : List V := List.ofFn s.index.symm

theorem mem_labels (v : V) : v ∈ s.labels :=
  List.mem_ofFn.mpr ⟨s.index v, s.index.symm_apply_apply v⟩

inductive CapPort (d : Data)
  | ordinary (p : OrdinaryPort d)
  | rootZ (p : KeyPort d)
  | rootY (p : GlobalCaps.RootYPort d)
  | bridgeX (p : XPort d)
  | bridgeY (p : YPort d)

/-- Bridge precedence is decided BEFORE root-Y cyclic precedence. A bridge
between R and an ordinary Z must have the ordinary YZ plugin, not a root-Y slot. -/
def capChoice (z v : V) : Option (CapPort (s.capData z)) := by
  classical
  exact if frame.graph.Adj z v then
    if z ∈ s.orderData.roots.selected then
      if (frame.rectangle v).normal = .x then some (.rootZ (.xHost (s.xPort z v)))
      else if (frame.rectangle v).normal = .y then some (.rootZ (.yHost (s.yPort z v)))
      else none
    else if frame.graph.IsBridge s(z,v) then
      if (frame.rectangle v).normal = .x then some (.bridgeX (s.xPort z v))
      else if (frame.rectangle v).normal = .y then some (.bridgeY (s.yPort z v))
      else none
    else if (frame.rectangle v).normal = .x then
      some (.ordinary (if s.orderData.order.idxOf v < s.orderData.order.idxOf z
        then .xEarlier (s.xPort z v) else .zEarlierX (s.xPort z v)))
    else if (frame.rectangle v).normal = .y then
      if v ∈ s.orderData.roots.selected then
        some (.rootY ⟨s.yPort z v, decide (s.distinguishedRootHost v z)⟩)
      else some (.ordinary (if s.orderData.order.idxOf v < s.orderData.order.idxOf z
        then .yEarlier (s.yPort z v) else .zEarlierY (s.yPort z v)))
    else none
  else none

theorem capChoice_present (z v : V) (hz : (frame.rectangle z).normal = .z) :
    (s.capChoice z v).isSome = true ↔ frame.graph.Adj z v := by
  classical
  by_cases he : frame.graph.Adj z v
  · have hn : (frame.rectangle v).normal ≠ .z := by
      intro hv
      exact ((frame.adjacency z v).mp he).1 (hz.trans hv.symm)
    cases hv : (frame.rectangle v).normal with
    | x =>
      by_cases hr : z ∈ s.orderData.roots.selected <;>
        by_cases hb : frame.graph.IsBridge s(z,v) <;>
        simp [capChoice, he, hr, hb, hv]
    | y =>
      by_cases hr : z ∈ s.orderData.roots.selected <;>
        by_cases hb : frame.graph.IsBridge s(z,v) <;>
        by_cases hvR : v ∈ s.orderData.roots.selected <;>
        simp [capChoice, he, hr, hb, hv, hvR]
    | z => exact (hn hv).elim
  · simp [capChoice, he]

def capChoices (z : V) : List (CapPort (s.capData z)) := s.labels.filterMap (s.capChoice z)

def ordinaryPorts (z : V) : List (OrdinaryPort (s.capData z)) :=
  (s.capChoices z).filterMap (fun p => match p with | .ordinary q => some q | _ => none)

def rootZPorts (z : V) : List (KeyPort (s.capData z)) :=
  (s.capChoices z).filterMap (fun p => match p with | .rootZ q => some q | _ => none)

def rootYPorts (z : V) : List (GlobalCaps.RootYPort (s.capData z)) :=
  (s.capChoices z).filterMap (fun p => match p with | .rootY q => some q | _ => none)

def bridgeXPorts (z : V) : List (XPort (s.capData z)) :=
  (s.capChoices z).filterMap (fun p => match p with | .bridgeX q => some q | _ => none)

def bridgeYPorts (z : V) : List (YPort (s.capData z)) :=
  (s.capChoices z).filterMap (fun p => match p with | .bridgeY q => some q | _ => none)

/-- Every selected actual edge contributes a concrete permanent port. -/
theorem capChoice_mem (z v : V) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) : p ∈ s.capChoices z :=
  List.mem_filterMap.mpr ⟨v, s.mem_labels v, hp⟩

def capPlate (z : V) : Plate :=
  GlobalCaps.finalPlate (globalCut frame) (globalScale frame s.h)
    (globalScale_gt_one frame s.hpos s.hsmall) (s.capData z)
    (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z)
    (s.bridgeXPorts z) (s.bridgeYPorts z) (frame.rectangle z).support

@[simp] theorem capPlate_normal (z : V) : (s.capPlate z).normal = .z := rfl
@[simp] theorem capPlate_support (z : V) :
    (s.capPlate z).support = (frame.rectangle z).support := rfl
@[simp] theorem capPlate_thickness (z : V) : (s.capPlate z).halfThickness = s.h := rfl

theorem every_yPort_left_of_cut (z : V) (p : YPort (s.capData z)) :
    p.xi + 1 ≤ globalCut frame := by
  have hp := p.column_high
  change p.xi+1 < globalCapOrigin frame (s.depth z).val + globalWidth frame at hp
  exact hp.le.trans (globalCapOrigin_below_cut frame (s.depth z).val)

theorem capPlate_upper_bounds (z : V) :
    UpperBound (s.capPlate z) .x (globalSupportMax frame + 6*s.h) ∧
    UpperBound (s.capPlate z) .y (globalSupportMax frame + 6*s.h) := by
  apply GlobalCaps.finalPlate_upper_bounds
  intro p _
  exact s.every_yPort_left_of_cut z p

theorem depth_injective : Function.Injective (fun v => (s.depth v).val) := by
  intro u v he
  exact s.depth.injective (Fin.ext he)

theorem capPlate_region (z : V) :
    (s.capPlate z).profile.carrier ⊆
      globalCapRegion frame (globalScale frame s.h) (s.depth z).val :=
  GlobalCaps.finalProfile_subset_globalRegion frame (s.depth z).val s.h s.hpos s.hsmall
    (globalScale frame s.h) (globalScale_gt_one frame s.hpos s.hsmall)
    (s.ordinaryPorts z) (s.rootZPorts z) (s.rootYPorts z)
    (s.bridgeXPorts z) (s.bridgeYPorts z)

/-- Strict noncontact for the actual complete graph-selected cap profiles,
including ordinary bridge frames and all root-Y permanent receivers. -/
theorem capPlate_not_touching {z w : V} (hne : z ≠ w) :
    ¬ Touching (s.capPlate z) (s.capPlate w) := by
  exact global_caps_not_touching frame (globalScale_gt_one frame s.hpos s.hsmall).le
    (fun he => hne (s.depth_injective he)) rfl rfl (s.capPlate_region z) (s.capPlate_region w)

theorem capPlate_boxes_gap {z w : V} (hne : z ≠ w) :
    ∀ a ∈ (s.capPlate z).boxes, ∀ b ∈ (s.capPlate w).boxes,
      TangentGap a b (globalDelta frame) :=
  global_cap_boxes_gap frame (globalScale_gt_one frame s.hpos s.hsmall).le
    (fun he => hne (s.depth_injective he)) rfl rfl (s.capPlate_region z) (s.capPlate_region w)

end GlobalLayout

#print axioms GlobalLayout.capChoice_present
#print axioms GlobalLayout.capPlate
#print axioms GlobalLayout.capPlate_upper_bounds
#print axioms GlobalLayout.capPlate_not_touching
#print axioms GlobalLayout.capPlate_boxes_gap

end
end GlueGeom
end Conj1
