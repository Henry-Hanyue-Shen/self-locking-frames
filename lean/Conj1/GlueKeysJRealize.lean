import Mathlib
import Conj1.GlueKeysJFree

/-! Direct KeysRealized adapter from J's verified actual singleton and whole
front producers. StaticRealized is not needed by this adapter. -/

namespace Conj1
namespace GlueKeysJ
open GlueGeom

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem keysRealized (r : t.RoutedCores) (hw : t.RouteWindows r.reference) :
    UpperBound.KeysRealized r.assemblyData := by
  constructor
  · intro i
    rw [assembly_key_freeRays r hw i]
    exact Finset.card_singleton _
  · exact key_front_empty r hw

theorem retuned_keysRealized {r : t.RoutedCores} (q : UpperBoundFamily.Retuned r) :
    UpperBound.KeysRealized q.assemblyData :=
  keysRealized q.routes q.windows

#print axioms keysRealized
#print axioms retuned_keysRealized

end GlueKeysJ
end Conj1
