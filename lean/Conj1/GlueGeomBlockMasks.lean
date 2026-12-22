import Mathlib
import Conj1.GlueGeomBlockDirections
import Conj1.GlueGeomKeyRows
import Conj1.UpperBoundFamily

/-!
# The actual global material satisfies Fable's verified block-lock interface

Both cycle-edge directions come from the SAME chosen ST/global order, and
each real block index has its actual retained placed-key row. All masks are
Model.F of the actual complete plates. Only blocker inclusions are needed;
there is no motion, static-realization, or abstract final-mask hypothesis.
The combinatorial lock proof is reused unchanged from GlueMaskRealize and
LockComb, not reproved here.
-/

namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores)

theorem menuMasks : GlueMaskRealize.MenuMasks r.assemblyData where
  cycle_ordinary := by
    intro C u v hu hv hur he hlt
    have hs := BlockDirections.cycle_ordinary_mask_subset r C hu hv hur he hlt
    cases hn : (frame.rectangle u).normal <;>
      simpa only [GlueMaskRealize.ordinaryDir, hn] using hs
  cycle_root := by
    intro C v hv he
    change F (r.originalPlate (s.orderData.roots.root C)) (r.originalPlate v) ⊆
      {GlueMaskRealize.rootDir (frame.rectangle (s.orderData.roots.root C)).normal}
    have hs := BlockDirections.cycle_root_mask_subset r C hv he
    cases hn : (frame.rectangle (s.orderData.roots.root C)).normal <;>
      simpa only [GlueMaskRealize.rootDir, hn] using hs
  row := r.assembly_key_menuRow

theorem blockMasksRealized : UpperBound.BlockMasksRealized r.assemblyData :=
  GlueMaskRealize.blockMasksRealized_of_menuMasks r.assemblyData r.menuMasks

end XYLayout.RoutedCores
end GlueGeom

namespace UpperBoundFamily.Retuned

open GlueGeom

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable {r : t.RoutedCores} (q : Retuned r)

theorem blockMasksRealized : UpperBound.BlockMasksRealized q.assemblyData :=
  q.routes.blockMasksRealized

end UpperBoundFamily.Retuned

#print axioms GlueGeom.XYLayout.RoutedCores.menuMasks
#print axioms GlueGeom.XYLayout.RoutedCores.blockMasksRealized
#print axioms UpperBoundFamily.Retuned.blockMasksRealized

end Conj1
