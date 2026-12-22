import Mathlib
import Conj1.GlueRouteWindowsW
import Conj1.UpperBoundRealize

/- -/

namespace Conj1
namespace GlueGeom

/-- Every connected endpoint frame admits an actual design with exactly one
auxiliary key per block. All profiles, gates, permanent plugin material and
motion paths belong to the same globally rebuilt construction. -/
theorem exists_design_with_numBlocks_keys
    {V : Type*} [Fintype V] [DecidableEq V]
    (frame : EndpointFrame V) (hG : frame.graph.Connected) :
    ∃ D : Design frame, D.keyCount = numBlocks frame.graph := by
  letI : Nonempty V := hG.nonempty
  let input := GlueRouteWindowsW.routedInput frame hG
  let q := input.retuned
  apply UpperBound.exists_design_of_realized q.assemblyData hG
  · exact q.staticRealized
  · exact GlueKeyFront.actual_keysRealized_of_other_keys _ q.routes q.windows
      q.staticRealized (GlueKeyOther.other_key_front_empty _)
  · exact q.blockMasksRealized
  · exact GlueMotion.retuned_panelsMove q

end GlueGeom
end Conj1

#print axioms Conj1.GlueGeom.exists_design_with_numBlocks_keys
