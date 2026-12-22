import Mathlib
import Conj1.GlueGeomKeyPlacement
import Conj1.UpperBound

/-!
# The common actual original/key family

This is explicit data built from the actual core routes and all seven placed
plugins. The existing UpperBound consumer can now refer to this ONE family.
The four realization properties are not stored as hypotheses or claimed here.
The arbitrary-frame producer still has to choose compatible gate orders and
the routed reference family, then choose h below its finite clearances.
-/

namespace Conj1
namespace GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

namespace XYLayout.RoutedCores

variable (r : t.RoutedCores)

def allPlates : V ⊕ Fin (numBlocks frame.graph) → Plate :=
  Sum.elim r.originalPlate t.keyPlate

@[simp] theorem allPlates_original (v : V) : r.allPlates (.inl v) = r.originalPlate v := rfl
@[simp] theorem allPlates_key (i : Fin (numBlocks frame.graph)) :
    r.allPlates (.inr i) = t.keyPlate i := rfl

theorem allPlates_thickness (p : V ⊕ Fin (numBlocks frame.graph)) :
    (r.allPlates p).halfThickness = s.h := by
  cases p <;> simp

/-- The same orderData.roots is used both in the concrete geometry and in
UpperBound's host/front/motion definitions. No second root choice is made. -/
def assemblyData : UpperBound.AssemblyData frame where
  orders := s.orderData
  plate := r.allPlates
  h := s.h
  h_pos := s.hpos
  delta := globalDelta frame
  delta_pos := lt_of_lt_of_le zero_lt_one (globalDelta_one_le frame)
  theta := globalDelta frame
  theta_pos := lt_of_lt_of_le zero_lt_one (globalDelta_one_le frame)

@[simp] theorem assemblyData_orders : r.assemblyData.orders = s.orderData := rfl
@[simp] theorem assemblyData_h : r.assemblyData.h = s.h := rfl
@[simp] theorem assemblyData_delta : r.assemblyData.delta = globalDelta frame := rfl
@[simp] theorem assemblyData_theta : r.assemblyData.theta = globalDelta frame := rfl

@[simp] theorem assemblyData_original (v : V) :
    r.assemblyData.plate (.inl v) = r.originalPlate v := rfl

@[simp] theorem assemblyData_cap (v : V) (hv : (frame.rectangle v).normal = .z) :
    r.assemblyData.plate (.inl v) = s.capPlate v := r.originalPlate_eq_cap v hv

@[simp] theorem assemblyData_key (i : Fin (numBlocks frame.graph)) :
    r.assemblyData.plate (.inr i) = t.keyPlate i := rfl

@[simp] theorem assemblyData_hosts (i : Fin (numBlocks frame.graph)) :
    r.assemblyData.hosts i = t.keyHosts i := rfl

@[simp] theorem assemblyData_frontDirection (i : Fin (numBlocks frame.graph)) :
    r.assemblyData.frontDirection i = (t.keyHosts i).kind.wedgeFree := rfl

/-- Exact actual mask function requested by the block-mask realization
worker. This is Model.F on the final complete material, not a menu axiom. -/
def finalMasks : LockComb.Masks (V ⊕ Fin (numBlocks frame.graph)) :=
  actualMasks r.allPlates

theorem finalMasks_apply (p q : V ⊕ Fin (numBlocks frame.graph)) (d : LockComb.Ray) :
    d ∈ r.finalMasks p q ↔ rayToDir d ∈ F (r.allPlates p) (r.allPlates q) :=
  mem_actualMasks r.allPlates p q d

#print axioms allPlates_thickness
#print axioms assemblyData
#print axioms finalMasks_apply

end XYLayout.RoutedCores

end
end GlueGeom
end Conj1
