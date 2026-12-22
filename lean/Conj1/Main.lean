import Mathlib
import Conj1.Model
import Conj1.LowerBound
import Conj1.UpperBound
import Conj1.UpperBoundRealize
import Conj1.GlueRouteWindowsW

/-!
# Final assembly

The lower bound combines with the actual global routed construction. The
conditional interfaces below are retained, followed by the one-line final
instantiation using the universal route witness.
-/

namespace Conj1
namespace Main

def UpperBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V), frame.graph.Connected →
      ∃ D : Design frame, D.keyCount = numBlocks frame.graph

def LowerBoundStatement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V), frame.graph.Connected →
      ∀ D : Design frame, numBlocks frame.graph ≤ D.keyCount

/-- The universal lower-bound half, with all graph and separation inputs discharged. -/
theorem lowerBoundStatement : LowerBoundStatement := by
  intro V _ _ _ frame hconn D
  exact LowerBound.lowerBound frame hconn D

/-- Exact logical assembly of the two requested conclusions. Both arguments
must eventually be discharged by actual upstream proofs. -/
theorem conjecture1_of_bounds (hupper : UpperBoundStatement)
    (hlower : LowerBoundStatement) : Conjecture1 := by
  intro V _ _ _ frame hconn
  exact ⟨hupper V frame hconn, hlower V frame hconn⟩

/-- The remaining global theorem now needs only the actual upper-bound construction. -/
theorem conjecture1_of_upperBound (hupper : UpperBoundStatement) : Conjecture1 :=
  conjecture1_of_bounds hupper lowerBoundStatement

/- -/
theorem conjecture1_of_realization (A : UpperBound.ConstructionFamily)
    (hs : UpperBound.StaticRealization A) (hk : UpperBound.KeyRealization A)
    (hb : UpperBound.BlockMaskRealization A) (hm : UpperBound.PanelMotionRealization A) :
    Conjecture1 :=
  conjecture1_of_upperBound (UpperBound.exists_design_with_numBlocks_keys A hs hk hb hm)

/-- On the actual retuned routed family, motion, static realization and
block lock are proved. Route DATA and the remaining key predicate are
explicit; no universal routing existence is claimed here. -/
theorem conjecture1_of_routed_realization (R : UpperBoundFamily.RoutedFamily)
    (hk : UpperBound.KeyRealization (UpperBoundFamily.constructionFamily R)) :
    Conjecture1 :=
  conjecture1_of_upperBound (UpperBound.exists_design_with_routed_keys R hk)

/-- The actual routed family is the only input: all four realization
properties are proved on its same retuned material. -/
theorem conjecture1_of_routed_data (R : UpperBoundFamily.RoutedFamily) :
    Conjecture1 :=
  conjecture1_of_upperBound (UpperBound.exists_design_with_routed_data R)

/-- The actual routed witness discharges the last construction input. -/
theorem conjecture1 : Conjecture1 :=
  conjecture1_of_routed_data GlueRouteWindowsW.routedFamily

theorem kappa_eq_of_design_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (frame : EndpointFrame V) (n : ℕ)
    (hupper : ∃ D : Design frame, D.keyCount = n)
    (hlower : ∀ D : Design frame, n ≤ D.keyCount) :
    kappa frame = (n : WithTop ℕ) := by
  apply le_antisymm
  · obtain ⟨D, hD⟩ := hupper
    calc
      kappa frame ≤ (D.keyCount : WithTop ℕ) :=
        iInf_le (fun E : Design frame => (E.keyCount : WithTop ℕ)) D
      _ = (n : WithTop ℕ) := congrArg (fun k : ℕ => (k : WithTop ℕ)) hD
  · exact LowerBound.le_kappa_of_design_bound n hlower

/-- The stated Conjecture1 really yields the requested optimum identity,
including the convention that the infimum of no designs is infinity. -/
theorem kappa_eq_of_conjecture1 (h : Conjecture1)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V) (hconn : frame.graph.Connected) :
    kappa frame = (numBlocks frame.graph : WithTop ℕ) := by
  obtain ⟨hupper, hlower⟩ := h V frame hconn
  exact kappa_eq_of_design_bounds frame (numBlocks frame.graph) hupper hlower

theorem kappa_eq_numBlocks
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V) (hconn : frame.graph.Connected) :
    kappa frame = (numBlocks frame.graph : WithTop ℕ) :=
  kappa_eq_of_conjecture1 conjecture1 V frame hconn

end Main
end Conj1

#print axioms Conj1.F_reverse
#print axioms Conj1.LowerBound.design_lowerBound_of_graph_and_local_cuts
#print axioms Conj1.Main.conjecture1_of_bounds
#print axioms Conj1.Main.lowerBoundStatement
#print axioms Conj1.Main.conjecture1_of_upperBound
#print axioms Conj1.Main.conjecture1_of_realization
#print axioms Conj1.Main.conjecture1_of_routed_realization
#print axioms Conj1.Main.conjecture1_of_routed_data
#print axioms Conj1.Main.conjecture1
#print axioms Conj1.Main.kappa_eq_numBlocks
