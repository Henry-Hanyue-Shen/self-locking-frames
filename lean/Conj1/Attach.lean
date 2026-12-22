import Mathlib
import Conj1.Graph
import Conj1.LowerBound
import Conj1.AttachCore

/-!
# Connected graphs have the R3B block attachment maps

The substantive first-neighbor proof is in AttachCore to avoid an import
cycle when LowerBound consumes the result. Graph proves the actual block-vertex
tree theorem; connectedness is the only hypothesis of the public existence API.
-/

namespace Conj1
namespace Attach

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

noncomputable def graphAttachments (hG : G.Connected) : LowerBound.GraphAttachments G :=
  LowerBound.graphAttachments G hG

theorem exists_graphAttachments (hG : G.Connected) :
    Nonempty (LowerBound.GraphAttachments G) := ⟨graphAttachments G hG⟩

theorem exists_attachment_map (hG : G.Connected) :
    ∃ att : LowerBound.BlockIndex G → V → V,
      (∀ B v, att B v ∈ B.val) ∧
      (∀ B v, v ∈ B.val → att B v = v) ∧
      (∀ B x y, G.Adj x y → att B x ≠ att B y → x ∈ B.val ∧ y ∈ B.val) ∧
      (∀ r B C v, v ∈ B.val → v ≠ att B r →
        v ∈ C.val → v ≠ att C r → B = C) := by
  let A := graphAttachments G hG
  exact ⟨A.attach, A.lands, A.fixes, A.cross, A.unique⟩

end Attach
end Conj1

#print axioms Conj1.Attach.exists_graphAttachments
#print axioms Conj1.Attach.exists_attachment_map
