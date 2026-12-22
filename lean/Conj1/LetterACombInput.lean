import Conj1.LetterACombCap
import Conj1.LetterAParameters

/-! The numerical separation used by the comb follows from the input.
It is not an extra geometric realization premise. -/

namespace Conj1.LetterA

theorem exists_separated_comb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Axis) (s : V → ℝ)
    (hc : ProperColouring G color) (hs : DistinctSupports color s) :
    ∃ (p : CombParameters) (D : GraphCombData G color p),
      (∀ v, (D.support v).val = s v) ∧ D.CapSupportSeparation := by
  classical
  obtain ⟨R, δ, hR, hb, hδ, hδ1, hsep⟩ := exists_comb_parameters color s hs
  have hρ : 0 < δ / 100 := by positivity
  have hρ1 : δ / 100 ≤ 1 / 100 := by linarith
  let p := graphCombParameters G color R (δ / 100) hR hρ hρ1
  let D := graphCombData G color s hc R (δ / 100) hR hρ hρ1 hb
  refine ⟨p, D, fun _ => rfl, ?_⟩
  apply D.capSupportSeparation_of_delta (δ := δ)
  · change 2 * (δ / 100) < δ
    linarith
  · intro u v huv hn
    change δ ≤ |s u - s v|
    exact hsep u v huv hn

#print axioms exists_separated_comb

end Conj1.LetterA
