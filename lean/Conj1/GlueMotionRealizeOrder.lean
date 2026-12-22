import Mathlib
import Conj1.UpperBound

/- -/
namespace Conj1
namespace GlueMotion

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {frame : EndpointFrame V}

theorem panelsMove_of_ordered_paths (a : UpperBound.AssemblyData frame)
    (hpaths : ∀ p q, a.orders.order.idxOf p < a.orders.order.idxOf q →
      ∀ u ∈ (a.panelPath p).trace, ¬ Collision (a.plate (.inl p)) (a.plate (.inl q)) u) :
    UpperBound.PanelsMove a := by
  change a.orders.order.Pairwise _
  apply List.pairwise_iff_get.mpr
  intro i j hij
  apply hpaths
  rw [List.get_idxOf a.orders.nodup i, List.get_idxOf a.orders.nodup j]
  exact hij

#print axioms panelsMove_of_ordered_paths
end
end GlueMotion
end Conj1
