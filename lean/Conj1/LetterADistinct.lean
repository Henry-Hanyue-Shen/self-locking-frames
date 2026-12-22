import Conj1.LetterACombTopology
import Conj1.LetterACombInput
import Conj1.LetterACombZero
import Conj1.LetterACombThick

/-!
# Letter A for distinct supports within each colour

These are unconditional existence results in the exact static disk models,
with precisely one additional input restriction: within-colour supports are
injective. Empty graphs and isolated vertices are included. The exact rectangle
counts refer to the actual supplied rectangle lists, not a separate bound.
-/

namespace Conj1.LetterA

theorem letterA_zero_thickness_distinct_with_count {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Axis) (s : V → ℝ)
    (hc : ProperColouring G color) (hs : DistinctSupports color s) :
    ∃ r : ZeroRepresentation G color s,
      (∑ v : V, (r.profile v).rectangles.length) = Fintype.card V + 2 * G.edgeFinset.card := by
  obtain ⟨p, D, hsupport, hsep⟩ := exists_separated_comb G color s hc hs
  have he : (fun v => (D.support v).val) = s := funext hsupport
  rw [← he]
  refine ⟨D.zeroRepresentation_of_simple hsep (D.profile_simple_of_separation hsep), ?_⟩
  exact D.total_rectangle_count

theorem letterA_thick_distinct_with_count {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (color : V → Axis) (s : V → ℝ)
    (hc : ProperColouring G color) (hs : DistinctSupports color s) :
    ∃ r : ThickRepresentation G color s,
      (∑ v : V, (r.plate v).profile.rectangles.length) =
        Fintype.card V + 2 * G.edgeFinset.card := by
  obtain ⟨p, D, hsupport, hsep⟩ := exists_separated_comb G color s hc hs
  have he : (fun v => (D.support v).val) = s := funext hsupport
  rw [← he]
  refine ⟨D.thickRepresentation_of_simple hsep (D.thickProfile_simple_of_separation hsep), ?_⟩
  exact D.total_thick_rectangle_count

theorem letterA_zero_thickness_distinct {V : Type*} [Fintype V]
    (G : SimpleGraph V) (color : V → Axis) (s : V → ℝ)
    (hc : ProperColouring G color) (hs : DistinctSupports color s) :
    Nonempty (ZeroRepresentation G color s) := by
  classical
  obtain ⟨r, _⟩ := letterA_zero_thickness_distinct_with_count G color s hc hs
  exact ⟨r⟩

theorem letterA_thick_distinct {V : Type*} [Fintype V]
    (G : SimpleGraph V) (color : V → Axis) (s : V → ℝ)
    (hc : ProperColouring G color) (hs : DistinctSupports color s) :
    Nonempty (ThickRepresentation G color s) := by
  classical
  obtain ⟨r, _⟩ := letterA_thick_distinct_with_count G color s hc hs
  exact ⟨r⟩

#print axioms letterA_zero_thickness_distinct_with_count
#print axioms letterA_thick_distinct_with_count
#print axioms letterA_zero_thickness_distinct
#print axioms letterA_thick_distinct

end Conj1.LetterA
