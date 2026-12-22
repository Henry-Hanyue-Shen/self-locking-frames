import Mathlib
import Conj1.UpperBoundRoutedFamily
import Conj1.GlueGeomStaticRealize
import Conj1.GlueGeomStaticComplete
import Conj1.GlueMotionRealizeAll
import Conj1.GlueGeomBlockMasks
import Conj1.GlueKeyOther

/-!
# Progressive integration of the actual global construction

The original UpperBound API allows any AssemblyData and therefore keeps
four independent predicates. Here the data are the concrete retuned routed
family. Each realization is supplied on that same data by the geometry
owners. Existence of the routed data remains explicit below. This is
downstream of UpperBound, avoiding an import cycle through the geometry.
-/

namespace Conj1
namespace UpperBound
open UpperBoundFamily

theorem staticRealization_of_panelMotion (R : RoutedFamily)
    (hm : PanelMotionRealization (constructionFamily R)) :
    StaticRealization (constructionFamily R) := by
  intro V _ _ _ frame hG
  exact (R V frame hG).retuned.staticRealized_of_panelsMove (hm V frame hG)

theorem routed_panelMotionRealization (R : RoutedFamily) :
    PanelMotionRealization (constructionFamily R) := by
  intro V _ _ _ frame hG
  exact GlueMotion.retuned_panelsMove (R V frame hG).retuned

theorem routed_staticRealization (R : RoutedFamily) :
    StaticRealization (constructionFamily R) := by
  intro V _ _ _ frame hG
  exact (R V frame hG).retuned.staticRealized

theorem routed_blockMaskRealization (R : RoutedFamily) :
    BlockMaskRealization (constructionFamily R) := by
  intro V _ _ _ frame hG
  exact (R V frame hG).retuned.blockMasksRealized

/- -/
theorem routed_keyRealization (R : RoutedFamily) :
    KeyRealization (constructionFamily R) := by
  intro V _ _ _ frame hG
  let q := (R V frame hG).retuned
  exact GlueKeyFront.actual_keysRealized_of_other_keys _ q.routes q.windows
    q.staticRealized (GlueKeyOther.other_key_front_empty _)

/-- Actual routing data and the remaining key predicate suffice. Complete
motion, static safety and block lock are derived from the same family. -/
theorem exists_design_with_routed_keys (R : RoutedFamily)
    (hk : KeyRealization (constructionFamily R))
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    ∃ D : Design frame, D.keyCount = numBlocks frame.graph :=
  exists_design_with_numBlocks_keys (constructionFamily R)
    (routed_staticRealization R) hk (routed_blockMaskRealization R)
    (routed_panelMotionRealization R) V frame hG

/- -/
theorem exists_design_with_routed_data (R : RoutedFamily)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    ∃ D : Design frame, D.keyCount = numBlocks frame.graph :=
  exists_design_with_routed_keys R (routed_keyRealization R) V frame hG

#print axioms staticRealization_of_panelMotion
#print axioms routed_panelMotionRealization
#print axioms routed_staticRealization
#print axioms routed_blockMaskRealization
#print axioms routed_keyRealization
#print axioms exists_design_with_routed_keys
#print axioms exists_design_with_routed_data

end UpperBound
end Conj1
