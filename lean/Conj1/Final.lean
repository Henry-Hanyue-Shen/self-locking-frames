import Mathlib
import Conj1.Main

/-!
# Conjecture 1 from the actual global routed family

The universal route witness supplies the only argument of the proved
conditional theorem. All realization properties concern that same retuned
family. The declaration below has no remaining construction hypothesis.
-/

namespace Conj1
namespace Final

/-- The binding-model conjecture, with the actual route data supplied. -/
theorem conjecture1 : Conjecture1 :=
  Main.conjecture1_of_routed_data GlueRouteWindowsW.routedFamily

end Final
end Conj1

#print axioms Conj1.Final.conjecture1
