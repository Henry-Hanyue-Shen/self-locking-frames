import Mathlib
import Conj1.GlueGeomStatic
import Conj1.GlueInitial

/-!
# Independent actual key initial safety and static realization

M's fourteen whole-host sides discharge the last key initial obligation.
All key comparisons now follow from raw windows alone, independently of
StaticRealized, KeysRealized, or motion. The remaining static producer input
is the independently constructed complete original-panel motion.

This is downstream of GlueKeyFront's local geometry through GlueInitial;
the base GlueKeyFront module must not import this final assembly module.
-/

namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores) (hR : t.RouteWindows r.reference)

include hR

theorem key_initial (i : Fin (numBlocks frame.graph))
    (p : V ⊕ Fin (numBlocks frame.graph)) (hp : p ≠ Sum.inr i) :
    ¬ Collision (t.keyPlate i) (r.allPlates p) 0 :=
  r.key_initial_of_host_initial hR (GlueInitial.key_host_initial t r hR) i p hp

theorem assembly_key_initial (i : Fin (numBlocks frame.graph))
    (p : V ⊕ Fin (numBlocks frame.graph)) (hp : p ≠ Sum.inr i) :
    ¬ Collision (r.assemblyData.plate (.inr i)) (r.assemblyData.plate p) 0 :=
  r.key_initial hR i p hp

theorem initial_clear_of_panelsMove (hm : UpperBound.PanelsMove r.assemblyData) :
    ∀ p q, p ≠ q → PlateClear (r.allPlates p) (r.allPlates q) 0 :=
  r.initial_clear_of_host_initial hR hm (GlueInitial.key_host_initial t r hR)

theorem staticRealized_of_panelsMove (hm : UpperBound.PanelsMove r.assemblyData) :
    UpperBound.StaticRealized r.assemblyData :=
  r.staticRealized_of_host_initial hR hm (GlueInitial.key_host_initial t r hR)

end XYLayout.RoutedCores
end GlueGeom

namespace UpperBoundFamily.Retuned

open GlueGeom

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable {r : t.RoutedCores} (q : Retuned r)

theorem key_initial (i : Fin (numBlocks frame.graph))
    (p : V ⊕ Fin (numBlocks frame.graph)) (hp : p ≠ Sum.inr i) :
    ¬ Collision (q.assemblyData.plate (.inr i)) (q.assemblyData.plate p) 0 :=
  q.routes.assembly_key_initial q.windows i p hp

theorem staticRealized_of_panelsMove (hm : UpperBound.PanelsMove q.assemblyData) :
    UpperBound.StaticRealized q.assemblyData :=
  q.routes.staticRealized_of_panelsMove q.windows hm

end UpperBoundFamily.Retuned

#print axioms GlueGeom.XYLayout.RoutedCores.key_initial
#print axioms GlueGeom.XYLayout.RoutedCores.staticRealized_of_panelsMove
#print axioms UpperBoundFamily.Retuned.key_initial
#print axioms UpperBoundFamily.Retuned.staticRealized_of_panelsMove

end Conj1
