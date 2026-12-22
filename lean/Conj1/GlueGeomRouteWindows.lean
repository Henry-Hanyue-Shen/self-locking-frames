import Mathlib
import Conj1.GlueGeomOriginals
import Conj1.BlockGeomWindows

/- -/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

namespace GlobalLayout

def capReferenceBox (s : GlobalLayout frame) (z v : V) : Rect :=
  rectangle ((s.xPort z v).eta-1) ((s.xPort z v).eta+1)
    ((frame.rectangle z).support-1) ((frame.rectangle z).support+1)
    (by linarith) (by linarith)

/-- The X private row and Y private column use the same global label slot. -/
theorem xPort_eta_eq_yPort_xi (s : GlobalLayout frame) (z v : V) :
    (s.xPort z v).eta = (s.yPort z v).xi := rfl

def capReferenceWindow (s : GlobalLayout frame) (z v : V) : Set PlanePoint := by
  classical
  exact if (frame.rectangle v).normal = .y ∧ s.distinguishedRootHost v z then
    upwardRootStrip (s.yPort z v).xi (frame.rectangle z).support
  else (s.capReferenceBox z v).closed

end GlobalLayout

namespace XYLayout

variable (t : XYLayout s)

def xyReferenceBox (y x : V) : Rect :=
  rectangle ((frame.rectangle y).support-1) ((frame.rectangle y).support+1)
    ((t.port y x).placement.height-1) ((t.port y x).placement.height+1)
    (by linarith) (by linarith)

def xyReferenceWindow (y x : V) : Set PlanePoint :=
  if y ∈ s.orderData.roots.selected then
    {p | (frame.rectangle y).support-1 ≤ p 0 ∧
      (t.port y x).placement.height-1 ≤ p 1 ∧ p 1 ≤ (t.port y x).placement.height+1}
  else (t.xyReferenceBox y x).closed

/-- Includes the complete macro's collar. The route's own anchor crosses the
left boundary by 1/100; it is not required to avoid its own attachment. -/
def macroReferenceBox (y : V) : Rect :=
  rectangle ((t.bandData y).L-1/10) ((t.bandData y).A+1)
    ((t.bandData y).B+7) ((t.bandData y).B+10*Fintype.card V+2)
    (by linarith [(t.bandData y).left_room]) (by
      have hn : (1 : ℝ) ≤ Fintype.card V := by
        exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
      linarith)

/- -/
def ThroughOwnGate (C window : Set PlanePoint) (sameOwner : Prop) (gate : Rect) : Prop :=
  ∀ p ∈ C, p ∈ window → sameOwner ∧ p ∈ gate.closed

theorem ThroughOwnGate.foreign {C window : Set PlanePoint} {own : Prop} {gate : Rect}
    (h : ThroughOwnGate C window own gate) (hn : ¬ own) : Disjoint C window := by
  exact Set.disjoint_left.mpr (fun _ hc hw => hn (h _ hc hw).1)

/-- The full, branch-sensitive reference routing contract. In particular no
ordinary right-gate condition is imposed on a root's bottom gate. It includes
root-Y bridges in xyReferenceWindow and ALL cap neighbours permanently. -/
structure RouteWindows (C : V → Profile) : Prop where
  separate : ∀ u v, u ≠ v → (frame.rectangle u).normal = (frame.rectangle v).normal →
    (frame.rectangle u).normal ≠ .z → Disjoint (C u).carrier (C v).carrier
  cap : ∀ z v w, (frame.rectangle z).normal = .z → frame.graph.Adj z v →
    (frame.rectangle w).normal = (frame.rectangle v).normal →
    ∀ p : GlobalLayout.CapPort (s.capData z), s.capChoice z v = some p →
      ThroughOwnGate (C w).carrier (s.capReferenceWindow z v) (w = v)
        (s.capHostReferenceGate z p)
  xy : ∀ y x w, (frame.rectangle y).normal = .y → (frame.rectangle x).normal = .x →
    frame.graph.Adj x y → (frame.rectangle w).normal = .x →
      ThroughOwnGate (C w).carrier (t.xyReferenceWindow y x) (w = x)
        (t.xHostReferenceGate y x)
  «macro» : ∀ y w, (frame.rectangle y).normal = .y → (frame.rectangle w).normal = .y →
    t.hasMacro y → ThroughOwnGate (C w).carrier (t.macroReferenceBox y).closed (w = y)
      (t.bandData y).gate
  left : ∀ y, (frame.rectangle y).normal = .y →
    ∀ p ∈ (C y).carrier, p 0 ≤ globalCut frame-9/100

/-- Bounded reference envelope for same-normal motion margins. Upward/rightward
protection strips are not material and are not filled into this envelope. -/
def referenceEnvelope (C : V → Profile) (v : V) : Set PlanePoint :=
  (C v).carrier ∪ {p | (∃ z, (frame.rectangle z).normal = .z ∧ frame.graph.Adj z v ∧
    p ∈ (s.capReferenceBox z v).closed) ∨
    (match (frame.rectangle v).normal with
    | .x => ∃ y, (frame.rectangle y).normal = .y ∧ frame.graph.Adj v y ∧
        p ∈ (t.xyReferenceBox y v).closed
    | .y => t.hasMacro v ∧ p ∈ (t.macroReferenceBox v).closed
    | .z => False)}

theorem route_subset_referenceEnvelope (C : V → Profile) (v : V) :
    (C v).carrier ⊆ t.referenceEnvelope C v := Set.subset_union_left

end XYLayout

#print axioms XYLayout.ThroughOwnGate.foreign
#print axioms XYLayout.route_subset_referenceEnvelope

end
end GlueGeom
end Conj1
