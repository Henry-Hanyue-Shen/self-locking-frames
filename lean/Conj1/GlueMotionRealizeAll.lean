import Mathlib
import Conj1.GlueMotionRealizeRetuned
import Conj1.GlueMotionRealizeOrder
import Conj1.GlueMotionB3
import Conj1.GlueStaticWXMove
import Conj1.GlueStaticWYMove
import Conj1.GlueStaticWRootY

/- -/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem routed_actual_ordered_path (R : t.RoutedCores)
    (hC : t.RouteWindows R.reference) {rho : ℝ} (hrho : 0 < rho)
    (hsmall : 12*s.h < rho)
    (hgap : ∀ v w, v ≠ w → (frame.rectangle v).normal = (frame.rectangle w).normal →
      (frame.rectangle v).normal ≠ .z →
      ∀ a ∈ t.referenceEnvelope R.reference v, ∀ b ∈ t.referenceEnvelope R.reference w,
        rho ≤ dist a b)
    (p q : V) (hlt : s.orderData.order.idxOf p < s.orderData.order.idxOf q) :
    ∀ u ∈ (R.assemblyData.panelPath p).trace,
      ¬ Collision (R.assemblyData.plate (.inl p)) (R.assemblyData.plate (.inl q)) u := by
  have hpq : p ≠ q := by
    rintro rfl
    exact Nat.lt_irrefl _ hlt
  by_cases hcap : (frame.rectangle p).normal = .z ∨ (frame.rectangle q).normal = .z
  · exact GlueMotionB3.assembly_ordered_cap_path R hC p q hlt hcap
  by_cases hn : (frame.rectangle p).normal = (frame.rectangle q).normal
  · exact routed_actual_same_normal_motion R hC hrho hsmall hgap hpq hn
  have hxy :
      ((frame.rectangle p).normal = .x ∧ (frame.rectangle q).normal = .y) ∨
      ((frame.rectangle p).normal = .y ∧ (frame.rectangle q).normal = .x) := by
    cases hp : (frame.rectangle p).normal <;>
      cases hq : (frame.rectangle q).normal <;> simp_all
  rcases hxy with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact GlueStaticW.X_Y_path R hC hp hq hlt
  · by_cases hroot : p ∈ s.orderData.roots.selected
    · exact GlueStaticW.rootY_X_path R hC hp hq hroot hlt
    · exact GlueStaticW.ordinary_Y_X_path R hC hp hq hroot hlt

/-- Every literal global-order step, against every remaining original,
on the actual rebuilt family, including pending roots and all residues. -/
theorem retuned_panelsMove {R : t.RoutedCores} (Q : UpperBoundFamily.Retuned R) :
    UpperBound.PanelsMove Q.assemblyData := by
  apply panelsMove_of_ordered_paths
  intro p q hlt
  exact routed_actual_ordered_path Q.routes Q.windows Q.rho_pos
    Q.thickness_margin Q.reference_gap p q hlt

/-- Raw actual routing plus the PROVED parameter choice suffices. -/
theorem retune_panelsMove (R : t.RoutedCores) (hC : t.RouteWindows R.reference) :
    UpperBound.PanelsMove (UpperBoundFamily.retune R hC).assemblyData :=
  retuned_panelsMove (UpperBoundFamily.retune R hC)

end

/- -/
theorem panelMotionRealization_of_retuned (A : UpperBound.ConstructionFamily)
    (hA : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V]
      (frame : EndpointFrame V) (hG : frame.graph.Connected),
      ∃ (s : GlobalLayout frame) (t : XYLayout s) (R : t.RoutedCores)
        (hR : t.RouteWindows R.reference),
        A V frame hG = (UpperBoundFamily.retune R hR).assemblyData) :
    UpperBound.PanelMotionRealization A := by
  intro V _ _ _ frame hG
  obtain ⟨s, t, R, hR, hdata⟩ := hA V frame hG
  rw [hdata]
  exact retune_panelsMove R hR

#print axioms routed_actual_ordered_path
#print axioms retuned_panelsMove
#print axioms retune_panelsMove
#print axioms panelMotionRealization_of_retuned
end GlueMotion
end Conj1
