import Mathlib
import Conj1.UpperBoundRescale
import Conj1.GlueGeomFamily
import Conj1.GlueMotionRealizeEnvelopesClearance

/-!
# Actual global parameter choice after reference routing

This is M's assigned quantifier-order step, not an assumed universal family.
Given U/G's actual initial routed cores and their raw RouteWindows, U2's
compactness theorem supplies one positive reference margin. We then BUILD
new actual cores at a suitable common thickness, preserving the very same
reference Profiles and all combinatorial choices. No final contact, key,
mask, or motion realization is a premise or an asserted conclusion here.
The eventual universal ConstructionFamily still needs G's actual route
existence and compatible GateWord/layout choices.
-/

namespace Conj1
namespace UpperBoundFamily

open GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/- -/
structure Retuned (r : t.RoutedCores) where
  h : ℝ
  hpos : 0 < h
  hsmall : h < 1/1000
  rho : ℝ
  rho_pos : 0 < rho
  thickness_margin : 12*h < rho
  routes : (t.withThickness h hpos hsmall).RoutedCores
  same_reference : routes.reference = r.reference
  windows : (t.withThickness h hpos hsmall).RouteWindows routes.reference
  reference_gap : ∀ v w, v ≠ w → (frame.rectangle v).normal = (frame.rectangle w).normal →
    (frame.rectangle v).normal ≠ .z →
    ∀ a ∈ (t.withThickness h hpos hsmall).referenceEnvelope routes.reference v,
    ∀ b ∈ (t.withThickness h hpos hsmall).referenceEnvelope routes.reference w,
      rho ≤ dist a b

/-- Routes first, a single positive margin second, then the common h.
The same reference material occurs on both sides of this construction. -/
theorem exists_retuned (r : t.RoutedCores) (hw : t.RouteWindows r.reference) :
    Nonempty (Retuned r) := by
  obtain ⟨rho, hrho, hgap⟩ :=
    GlueMotion.exists_actual_reference_clearance t r.reference hw
  let h := thicknessBelow rho
  have hh : 0 < h := thicknessBelow_pos hrho
  have hs : h < 1/1000 := thicknessBelow_small rho
  refine ⟨{
    h := h
    hpos := hh
    hsmall := hs
    rho := rho
    rho_pos := hrho
    thickness_margin := twelve_thicknessBelow_lt hrho
    routes := r.withThickness h hh hs
    same_reference := rfl
    windows := hw.withThickness h hh hs
    reference_gap := ?_ }⟩
  intro v w hne hn hnz a ha b hb
  change a ∈ t.referenceEnvelope r.reference v at ha
  change b ∈ t.referenceEnvelope r.reference w at hb
  exact hgap v w hne hn hnz a ha b hb

/-- Concrete data obtained from the proved existence theorem, with no new
choice of reference routes. -/
def retune (r : t.RoutedCores) (hw : t.RouteWindows r.reference) : Retuned r :=
  Classical.choice (exists_retuned r hw)

namespace Retuned

variable {r : t.RoutedCores} (q : Retuned r)

/-- The pointwise strict inequality follows from the retained UNIFORM rho.
Consumers needing a fibre margin can use rho/reference_gap directly. -/
theorem clearance (v w : V) (hne : v ≠ w)
    (hn : (frame.rectangle v).normal = (frame.rectangle w).normal)
    (hnz : (frame.rectangle v).normal ≠ .z)
    (a : PlanePoint)
    (ha : a ∈ (t.withThickness q.h q.hpos q.hsmall).referenceEnvelope q.routes.reference v)
    (b : PlanePoint)
    (hb : b ∈ (t.withThickness q.h q.hpos q.hsmall).referenceEnvelope q.routes.reference w) :
    12*q.h < dist a b :=
  q.thickness_margin.trans_le (q.reference_gap v w hne hn hnz a ha b hb)

/-- U's actual original/key assembly, recomputed at the chosen thickness. -/
def assemblyData : UpperBound.AssemblyData frame := q.routes.assemblyData

@[simp] theorem assemblyData_orders : q.assemblyData.orders = s.orderData := rfl
@[simp] theorem assemblyData_h : q.assemblyData.h = q.h := rfl
@[simp] theorem assemblyData_delta : q.assemblyData.delta = globalDelta frame := rfl
@[simp] theorem assemblyData_theta : q.assemblyData.theta = globalDelta frame := rfl

@[simp] theorem assemblyData_hosts (i : Fin (numBlocks frame.graph)) :
    q.assemblyData.hosts i = r.assemblyData.hosts i := rfl

@[simp] theorem assemblyData_frontDirection (i : Fin (numBlocks frame.graph)) :
    q.assemblyData.frontDirection i = r.assemblyData.frontDirection i := rfl

@[simp] theorem assemblyData_role (v : V) :
    q.assemblyData.role v = r.assemblyData.role v := rfl

/-- The final plates are the actual rebuilt plates; they are NOT identified
with the old plates at a different thickness. -/
@[simp] theorem assemblyData_original (v : V) :
    q.assemblyData.plate (.inl v) = q.routes.originalPlate v := rfl

end Retuned
end

#print axioms exists_retuned
#print axioms retune
#print axioms Retuned.assemblyData
#print axioms Retuned.assemblyData_hosts
#print axioms Retuned.assemblyData_role

end UpperBoundFamily
end Conj1
