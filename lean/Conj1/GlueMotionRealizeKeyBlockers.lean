import Mathlib
import Conj1.GlueKeyFront
import Conj1.GlueGeomKeyCover
import Conj1.UpperBoundFamily

/-!
# Five blocked directions of every actual global key

The two local blocking hosts are covered by the actual complete originals.
This proves the negative half of unique freedom without any route-window,
initial-safety, static, front-clearance, or final free-ray hypothesis.
KF's downstream realization supplies the surviving direction and the whole
front exclusion. This file must not be imported back into base GlueKeyFront.
-/

namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

/-- Every free ray of the actual key must be its designated direction.
All permanent host material is retained; adding it cannot remove blockers. -/
theorem actual_key_freeRays_subset (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) :
    FreeRays r.allPlates (.inr i) ⊆ {(t.keyHosts i).kind.wedgeFree} := by
  intro d hd
  have hlocal := GlueKeyFront.key_localKey t i
  have hself : OpenBoxesCover (t.keyPlate i) (t.keyPlate i) :=
    fun b hb x hx => ⟨b, hb, hx⟩
  have hA := (mem_FreeRays.mp hd) (Sum.inl (t.keyHosts i).first) (by simp)
  have hB := (mem_FreeRays.mp hd) (Sum.inl (t.keyHosts i).second) (by simp)
  exact hlocal.blockers (Finset.mem_inter.mpr
    ⟨freeRays_subset_of_openCover hself (r.keyFirst_openCover i) hA,
      freeRays_subset_of_openCover hself (r.keySecond_openCover i) hB⟩)

/-- The same statement directly on the accepted actual assembly. -/
theorem assembly_key_freeRays_subset (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) :
    FreeRays r.assemblyData.plate (.inr i) ⊆ {r.assemblyData.frontDirection i} :=
  actual_key_freeRays_subset r i

/-- The blocker proof survives the proved thickness reconstruction because
it is applied to its actual new plates, not transported from old solids. -/
theorem retuned_key_freeRays_subset {r : t.RoutedCores}
    (q : UpperBoundFamily.Retuned r) (i : Fin (numBlocks frame.graph)) :
    FreeRays q.assemblyData.plate (.inr i) ⊆ {q.assemblyData.frontDirection i} :=
  assembly_key_freeRays_subset q.routes i

#print axioms actual_key_freeRays_subset
#print axioms assembly_key_freeRays_subset
#print axioms retuned_key_freeRays_subset

end
end GlueMotion
end Conj1
