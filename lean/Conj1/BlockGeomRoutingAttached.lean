import Mathlib
import Conj1.BlockGeomRoutingInput
import Conj1.GlueRoutingApp

/-!
# Actual attached routes, with all permanent adapter material retained

The connected-profile construction is G's `attachHooks`. These lemmas expose
its consequences for the exact finite terminal family used in the block.
The obstacle sets are never added to the material.
-/

namespace Conj1
namespace BlockGeom
namespace RoutingInput

noncomputable section

variable {T L : Type*} [Fintype T] {d : Family T L} (r : Routed d)

structure HookFamily where
  profile : T → Profile
  overlaps : ∀ i, (interior (r.profile (d.label i)).carrier ∩
    interior (profile i).carrier).Nonempty
  contained : ∀ i, (profile i).carrier ⊆
    GlueGeom.routingPlane ⁻¹' (d.terminal i).package d.width d.floor
  packages_disjoint : ∀ i j, i ≠ j →
    Disjoint ((d.terminal i).package d.width d.floor)
      ((d.terminal j).package d.width d.floor)

variable {r}

def HookFamily.attach (h : HookFamily r) (a : L) : Profile := by
  classical
  exact GlueRoutingApp.attachHooks d.label r.profile h.profile h.overlaps a

theorem HookFamily.attach_carrier (h : HookFamily r) (a : L) :
    (h.attach a).carrier = (r.profile a).carrier ∪
      {p | ∃ i, d.label i = a ∧ p ∈ (h.profile i).carrier} := by
  classical
  exact GlueRoutingApp.attachHooks_carrier d.label r.profile h.profile h.overlaps a

theorem HookFamily.attach_disjoint (h : HookFamily r) (a b : L) (hab : a ≠ b) :
    Disjoint (h.attach a).carrier (h.attach b).carrier := by
  classical
  apply GlueRoutingApp.attachHooks_disjoint d.label r.profile h.profile h.overlaps
    (fun i => GlueGeom.routingPlane ⁻¹' (d.terminal i).lead d.width d.floor)
    (fun i => GlueGeom.routingPlane ⁻¹' (d.terminal i).obstacle d.width)
    r.lead_subset r.disjoint r.foreign_obstacle
  · intro i
    simpa only [Terminal.package, Set.preimage_union, Set.union_comm] using h.contained i
  · intro i j hij
    have hne : i ≠ j := fun he => hij (congrArg d.label he)
    simpa only [Terminal.package, Set.preimage_union, Set.union_comm] using
      (h.packages_disjoint i j hne).preimage GlueGeom.routingPlane
  · exact hab

theorem HookFamily.attach_contains (h : HookFamily r) (i : T)
    {S : Set PlanePoint} (hS : S ⊆ (h.profile i).carrier) :
    S ⊆ (h.attach (d.label i)).carrier := by
  intro p hp
  rw [h.attach_carrier]
  exact Or.inr ⟨i, rfl, hS hp⟩

/-- The entire obstacle of a foreign label stays disjoint, including its
virtual gate; this is stronger than avoiding only its open interior. -/
theorem HookFamily.attach_foreign_obstacle (h : HookFamily r) (a : L) (i : T)
    (hai : a ≠ d.label i) :
    Disjoint (h.attach a).carrier
      (GlueGeom.routingPlane ⁻¹' (d.terminal i).obstacle d.width) := by
  apply Set.disjoint_left.mpr
  intro p hp hpi
  rw [h.attach_carrier] at hp
  rcases hp with hp | ⟨j, hj, hpj⟩
  · exact Set.disjoint_left.mp (r.foreign_obstacle a i hai) hp hpi
  · have hji : j ≠ i := by
      intro he
      subst j
      exact hai hj.symm
    exact Set.disjoint_left.mp (h.packages_disjoint j i hji)
      (h.contained j hpj) (Or.inr hpi)

/-- A small actual window is reached only by its own adapter and only
through its true physical gate. This also applies to unbounded root strips. -/
theorem HookFamily.attach_window (h : HookFamily r) (i : T)
    (window gate : Set PlanePoint)
    (hwindow : window ⊆ GlueGeom.routingPlane ⁻¹' (d.terminal i).obstacle d.width)
    (hvirtual : Disjoint (GlueGeom.routingPlane ⁻¹' (d.terminal i).gate d.width) window)
    (hown : ∀ p ∈ (h.profile i).carrier, p ∈ window → p ∈ gate)
    (a : L) {p : PlanePoint} (hp : p ∈ (h.attach a).carrier) (hw : p ∈ window) :
    a = d.label i ∧ p ∈ gate := by
  rw [h.attach_carrier] at hp
  rcases hp with hp | ⟨j,hj,hpj⟩
  · exact False.elim (Set.disjoint_left.mp hvirtual
      (r.through_gate a i ⟨hp,hwindow hw⟩) hw)
  · by_cases hji : j = i
    · subst j
      exact ⟨hj.symm,hown p hpj hw⟩
    · exact False.elim (Set.disjoint_left.mp (h.packages_disjoint j i hji)
        (h.contained j hpj) (Or.inr (hwindow hw)))

theorem HookFamily.attach_subset (h : HookFamily r) (S : Set PlanePoint)
    (hbase : ∀ a, (r.profile a).carrier ⊆ S)
    (hhook : ∀ i, (h.profile i).carrier ⊆ S) (a : L) :
    (h.attach a).carrier ⊆ S := by
  intro p hp
  rw [h.attach_carrier] at hp
  rcases hp with hp | ⟨i,hi,hpi⟩
  · exact hbase a hp
  · exact hhook i hpi

#print axioms HookFamily.attach
#print axioms HookFamily.attach_disjoint
#print axioms HookFamily.attach_foreign_obstacle
#print axioms HookFamily.attach_window

end
end RoutingInput
end BlockGeom
end Conj1
