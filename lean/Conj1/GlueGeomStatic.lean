import Mathlib
import Conj1.GlueGeomInitial
import Conj1.GlueGeomContactGraph
import Conj1.GlueStaticJoints
import Conj1.GlueStaticJointsLocality

/-!
# Static assembly on the one actual original/key family

The remaining producer inputs are explicit: actual complete original paths,
and initial noncollision of each key against its two complete own hosts.
Foreign-key/original pairs use proved closed locality, never the key freedom
theorem which itself consumes static initial safety. This file is a consumer
until those independent producers are instantiated downstream.
-/

namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores) (hR : t.RouteWindows r.reference)

private theorem initial_of_not_touching {p q : Plate} (hn : ¬ Touching p q) :
    ¬ Collision p q 0 := by
  intro hc
  obtain ⟨x, hx, hy⟩ := collision_gives_solid_intersection hc
  exact hn ⟨x, by simpa only [sub_zero] using hx, hy⟩

include hR

/-- Independent own-host input; no key freedom or StaticRealized is assumed. -/
theorem key_initial_of_host_initial
    (hhost : ∀ i : Fin (numBlocks frame.graph),
      ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) 0 ∧
      ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0)
    (i : Fin (numBlocks frame.graph)) (p : V ⊕ Fin (numBlocks frame.graph))
    (hp : p ≠ Sum.inr i) : ¬ Collision (t.keyPlate i) (r.allPlates p) 0 := by
  classical
  cases p with
  | inl v =>
    by_cases hf : v = (t.keyHosts i).first
    · simpa only [allPlates_original, hf] using (hhost i).1
    by_cases hs : v = (t.keyHosts i).second
    · simpa only [allPlates_original, hs] using (hhost i).2
    exact initial_of_not_touching
      (GlueStaticJoints.key_not_touching_foreign_original t r hR i v
        (Ne.symm hf) (Ne.symm hs))
  | inr j =>
    apply initial_of_not_touching
    exact GlueStaticJoints.keys_not_touching t i j (fun he => hp (by simp [he]))

theorem initial_clear_of_host_initial
    (hm : UpperBound.PanelsMove r.assemblyData)
    (hhost : ∀ i : Fin (numBlocks frame.graph),
      ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) 0 ∧
      ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0) :
    ∀ p q, p ≠ q → PlateClear (r.allPlates p) (r.allPlates q) 0 := by
  intro p q hpq
  cases p with
  | inl u =>
    cases q with
    | inl v =>
      exact plateClear_zero_of_F_nonempty
        (GlueStaticJoints.mask_nonempty_of_panelsMove r.assemblyData hm u v
          (fun he => hpq (congrArg Sum.inl he)))
    | inr i =>
      apply (plateClear_zero_symm _ _).mpr
      exact plateClear_of_not_collision (r.key_initial_of_host_initial hR hhost i (.inl u)
        (by intro he; cases he))
  | inr i =>
    exact plateClear_of_not_collision
      (r.key_initial_of_host_initial hR hhost i q hpq.symm)

/-- All other fields are already derived from this exact material and its
raw windows. The two displayed inputs will be discharged by motion and the
independent own-host initial-safety producer, respectively. -/
theorem staticRealized_of_host_initial
    (hm : UpperBound.PanelsMove r.assemblyData)
    (hhost : ∀ i : Fin (numBlocks frame.graph),
      ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) 0 ∧
      ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0) :
    UpperBound.StaticRealized r.assemblyData := by
  refine ⟨r.allPlates_thickness, r.originalPlate_normal, r.originalPlate_support,
    r.initial_clear_of_host_initial hR hm hhost, ?_, ?_, ?_, ?_⟩
  · exact GlueStaticJoints.assembly_edge_face r
  · exact r.assembly_nonedge_closed_clear hR
  · intro u v he
    exact ⟨GlueStaticJoints.edgeDirection t u v,
      GlueStaticJoints.assembly_edge_mask_of_panelsMove r hm u v he⟩
  · exact GlueStaticJoints.assembly_auxiliary_contact r hR

#print axioms key_initial_of_host_initial
#print axioms initial_clear_of_host_initial
#print axioms staticRealized_of_host_initial

end XYLayout.RoutedCores
end GlueGeom
end Conj1
