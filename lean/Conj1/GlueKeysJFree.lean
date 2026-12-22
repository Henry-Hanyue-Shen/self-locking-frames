import Mathlib
import Conj1.GlueGeomStaticRealize
import Conj1.GlueKeyOther
import Conj1.GlueMotionRealizeKeyBlockers

/- -/

namespace Conj1
namespace GlueKeysJ
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/-- The whole closed, unbounded front avoids every other actual final part.
The original/key split combines two independently proved producers. -/
theorem key_front_empty (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) (p : V ⊕ Fin (numBlocks frame.graph))
    (hp : p ≠ Sum.inr i) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.allPlates p).solid := by
  cases p with
  | inl v => exact GlueKeyFront.key_front_empty_original t r hw i v
  | inr j =>
    exact GlueKeyOther.other_key_front_empty t i j
      (by intro he; exact hp (congrArg Sum.inr he.symm))

/-- The designated ray is free against every WHOLE final part, with initial
noncollision supplied separately from the closed-front argument. -/
theorem key_free_against_part (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) (p : V ⊕ Fin (numBlocks frame.graph))
    (hp : p ≠ Sum.inr i) :
    (t.keyHosts i).kind.wedgeFree ∈ F (t.keyPlate i) (r.allPlates p) :=
  frontRegion_disjoint_mem_F (r.key_initial hw i p hp) (key_front_empty r hw i p hp)

/-- Exact intersection against the TWO complete original hosts. The five
blocked rays transfer through actual open covers, including split root-Z
material; freedom uses the entire final originals, not the local plates. -/
theorem key_host_masks (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    F (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) ∩
      F (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) =
      {(t.keyHosts i).kind.wedgeFree} := by
  have hlocal := GlueKeyFront.key_localKey t i
  have hself : OpenBoxesCover (t.keyPlate i) (t.keyPlate i) :=
    fun b hb x hx => ⟨b, hb, hx⟩
  apply Finset.Subset.antisymm
  · intro d hd
    obtain ⟨hA, hB⟩ := Finset.mem_inter.mp hd
    exact hlocal.blockers (Finset.mem_inter.mpr
      ⟨freeRays_subset_of_openCover hself (r.keyFirst_openCover i) hA,
        freeRays_subset_of_openCover hself (r.keySecond_openCover i) hB⟩)
  · intro d hd
    have he := Finset.mem_singleton.mp hd
    subst d
    exact Finset.mem_inter.mpr
      ⟨key_free_against_part r hw i (.inl (t.keyHosts i).first) (by simp),
        key_free_against_part r hw i (.inl (t.keyHosts i).second) (by simp)⟩

/-- Exact free-ray set in the entire assembly, uniformly for all seven
indexed auxiliary kinds. No final realization property is assumed. -/
theorem key_freeRays (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    FreeRays r.allPlates (.inr i) = {(t.keyHosts i).kind.wedgeFree} := by
  apply Finset.Subset.antisymm (GlueMotion.actual_key_freeRays_subset r i)
  intro d hd
  have he := Finset.mem_singleton.mp hd
  subst d
  exact mem_FreeRays.mpr (fun p hp => key_free_against_part r hw i p hp)

/-- The other permanent parts and auxiliaries add no further blocked ray
to the exact intersection imposed by the two complete hosts. -/
theorem key_freeRays_eq_host_masks (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    FreeRays r.allPlates (.inr i) =
      F (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) ∩
        F (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) := by
  rw [key_freeRays r hw i, key_host_masks r hw i]

theorem assembly_key_host_masks (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    F (r.assemblyData.plate (.inr i)) (r.assemblyData.plate (.inl (r.assemblyData.hosts i).first)) ∩
      F (r.assemblyData.plate (.inr i)) (r.assemblyData.plate (.inl (r.assemblyData.hosts i).second)) =
      {r.assemblyData.frontDirection i} :=
  key_host_masks r hw i

theorem assembly_key_freeRays (r : t.RoutedCores) (hw : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) :
    FreeRays r.assemblyData.plate (.inr i) = {r.assemblyData.frontDirection i} :=
  key_freeRays r hw i

theorem retuned_key_host_masks {r : t.RoutedCores} (q : UpperBoundFamily.Retuned r)
    (i : Fin (numBlocks frame.graph)) :
    F (q.assemblyData.plate (.inr i)) (q.assemblyData.plate (.inl (q.assemblyData.hosts i).first)) ∩
      F (q.assemblyData.plate (.inr i)) (q.assemblyData.plate (.inl (q.assemblyData.hosts i).second)) =
      {q.assemblyData.frontDirection i} :=
  assembly_key_host_masks q.routes q.windows i

theorem retuned_key_freeRays {r : t.RoutedCores} (q : UpperBoundFamily.Retuned r)
    (i : Fin (numBlocks frame.graph)) :
    FreeRays q.assemblyData.plate (.inr i) = {q.assemblyData.frontDirection i} :=
  assembly_key_freeRays q.routes q.windows i

#print axioms key_front_empty
#print axioms key_free_against_part
#print axioms key_host_masks
#print axioms key_freeRays
#print axioms key_freeRays_eq_host_masks
#print axioms assembly_key_host_masks
#print axioms assembly_key_freeRays
#print axioms retuned_key_host_masks
#print axioms retuned_key_freeRays

end
end GlueKeysJ
end Conj1
