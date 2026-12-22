import Conj1.LetterAComb
import Conj1.LetterASeparation

/-! Full same-normal separation for the actual graph-indexed comb family. -/

namespace Conj1.LetterA.GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

theorem same_normal_zero_disjoint (u v : V) (hn : color u = color v)
    (hs : (D.support u).val ≠ (D.support v).val) :
    Disjoint (polygonSet (color u) (D.support u).val (D.profile u))
      (polygonSet (color v) (D.support v).val (D.profile v)) := by
  rw [hn]
  exact parallel_polygons_disjoint _ _ _ _ _ hs

theorem same_normal_thick_separated (u v : V) (hn : color u = color v)
    (hgap : 2 * p.halfThickness < |(D.support u).val - (D.support v).val|) :
    StrictlySeparated (D.thickPlate u).solid (D.thickPlate v).solid := by
  apply parallel_plates_strictlySeparated
  · exact hn
  · change p.halfThickness + p.halfThickness <
      |(D.support u).val - (D.support v).val|
    linarith

/-- The support-gap bound in the distinct-support construction suffices for
all parallel plates, including every core and every tooth. -/
theorem same_normal_thick_separated_of_delta {δ : ℝ}
    (hwidth : 2 * p.halfThickness < δ)
    (hsep : ∀ u v, u ≠ v → color u = color v →
      δ ≤ |(D.support u).val - (D.support v).val|)
    (u v : V) (huv : u ≠ v) (hn : color u = color v) :
    StrictlySeparated (D.thickPlate u).solid (D.thickPlate v).solid :=
  D.same_normal_thick_separated u v hn (hwidth.trans_le (hsep u v huv hn))

#print axioms same_normal_zero_disjoint
#print axioms same_normal_thick_separated_of_delta

end Conj1.LetterA.GraphCombData
