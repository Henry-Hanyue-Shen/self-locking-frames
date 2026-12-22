import Mathlib
import Conj1.STNumbering
import Conj1.BlockGeom
import Conj1.BlockGeomCapAssembly

/-!
# Actual order and common scale for a three-normal block

The order is obtained from Graph/STNumbering, and the support margin is
computed from the finite support family. Repeated supports are retained.
A positive routing clearance is the sole geometric scale input here; this
file does not assert that the simultaneous host routes have been built.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem stRank_univ_injective {G : SimpleGraph V} {K H : V}
    (o : STNumbering G Finset.univ K H) : Function.Injective (stRank o) := by
  intro v w he
  rw [stRank_mem o v (Finset.mem_univ v),
    stRank_mem o w (Finset.mem_univ w)] at he
  have hn : o.number ⟨v, Finset.mem_univ v⟩ =
      o.number ⟨w, Finset.mem_univ w⟩ := Fin.ext he
  exact congrArg Subtype.val (o.number.injective hn)

theorem stRank_univ_positive {G : SimpleGraph V} {K H : V}
    (o : STNumbering G Finset.univ K H) {v : V} (hv : v ≠ K) :
    0 < stRank o v := by
  have hk : stRank o K = 0 := by
    rw [stRank_mem o K (Finset.mem_univ K)]
    exact o.source_first
  have hne : stRank o v ≠ 0 := by
    intro he
    exact hv (stRank_univ_injective o (he.trans hk.symm))
  omega

/-- All data used by the actual graph-selected profiles, with the order and
positive common thickness constructed from the hypotheses of the block theorem.
The inequality 20h < gap is required only when the support values differ. -/
theorem exists_ordered_setup (frame : EndpointFrame V)
    (hB : IsTwoConnected frame.graph Finset.univ)
    (K : V) (hK : (frame.rectangle K).normal = .z)
    (hclasses : ∀ a : Axis, ∃ v, (frame.rectangle v).normal = a)
    {rho : ℝ} (hrho : 0 < rho) :
    ∃ s : CapAssembly.Setup frame, ∃ H : V,
      ∃ o : STNumbering frame.graph Finset.univ K H,
        s.key = K ∧ frame.graph.Adj K H ∧ s.rank = stRank o ∧
        Function.Injective s.rank ∧ 1200*s.h < rho ∧
        ∀ v w, (frame.rectangle v).support ≠ (frame.rectangle w).support →
          20*s.h < |(frame.rectangle v).support - (frame.rectangle w).support| := by
  classical
  obtain ⟨H, _, hKH⟩ := hB.exists_neighbor_mem frame.graph (Finset.mem_univ K)
  obtain ⟨o⟩ := exists_stNumbering frame.graph hB
    (Finset.mem_univ K) (Finset.mem_univ H) hKH
  obtain ⟨gamma, hgamma, hgap⟩ :=
    finite_support_gap (fun v => (frame.rectangle v).support)
  obtain ⟨h, hh, hs, hscale, hclear⟩ := exists_halfThickness hgamma hrho
  let s : CapAssembly.Setup frame :=
    { allNormals := hclasses
      index := Fintype.equivFin V
      rank := stRank o
      key := K
      key_normal := hK
      h := h
      hpos := hh
      hsmall := hs }
  refine ⟨s, H, o, rfl, hKH, rfl, stRank_univ_injective o, hclear, ?_⟩
  intro v w hvw
  exact hscale.trans_le (hgap v w hvw)

#print axioms stRank_univ_injective
#print axioms exists_ordered_setup

end
end BlockGeom
end Conj1
