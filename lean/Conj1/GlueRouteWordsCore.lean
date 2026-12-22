import Mathlib
import Conj1.GlueRoutingApp
import Conj1.GlueStaticGatePositions

/-!
# From actual word positions to the routing core-word hypothesis

The positions are occurrences, so repeated panel labels are allowed. Both
orientations of the boundary traversal are supported. The finite-index
nonalternation used here is Routing's proved bridge from GateWord.
-/

namespace Conj1
namespace GlueRouteWords

open GlueRoutingApp

theorem xyBusCode_lt_iff_lex {N : ℕ} (p q : Fin N × Fin N) :
    xyBusCode p < xyBusCode q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  constructor
  · exact xyBusCode_lt_cases
  · rintro (h | ⟨h1,h2⟩)
    · exact xyBusCode_lt_of_band_lt h
    · have hval := congrArg Fin.val h1
      dsimp [xyBusCode]
      rw [hval]
      exact Nat.add_lt_add_left h2 _

theorem xyBusX_lt_iff_code_reverse {N : ℕ} (m : ℝ) (p q : Fin N × Fin N) :
    xyBusX m p < xyBusX m q ↔ xyBusCode q < xyBusCode p := by
  constructor
  · intro h
    by_contra hn
    rcases lt_or_eq_of_le (le_of_not_gt hn) with hlt | heq
    · have hg := xyBusX_gap m hlt
      have hw := xyBusWidth_pos N
      linarith only [h,hg,hw]
    · have hpq := xyBusCode_injective heq
      subst q
      exact lt_irrefl _ h
  · intro h
    have hg := xyBusX_gap m h
    have hw := xyBusWidth_pos N
    linarith only [hg,hw]

theorem core_nonalternating_of_word_positions {I L : Type*}
    (core : I → Prop) (label : I → L) (slot : I → ℝ)
    (word : List L) (hw : CyclicNonAlternating word)
    (pos : ∀ i, core i → Fin word.length)
    (hp : ∀ i hi, word.get (pos i hi) = label i)
    (hm : ∀ i j hi hj, slot i < slot j → pos i hi < pos j hj) :
    CoreNonAlternating core label slot := by
  have hn := (Routing.list_nonAlternating_iff word).mp (cyclicNonAlternating_iff.mp hw)
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  have h := hn (pos i hi) (pos j hj) (pos k hk) (pos l hl)
    (hm i j hi hj hij) (hm j k hj hk hjk) (hm k l hk hl hkl)
    (by simpa only [hp] using hik) (by simpa only [hp] using hjl)
  simpa only [hp] using h

theorem core_nonalternating_of_reverse_word_positions {I L : Type*}
    (core : I → Prop) (label : I → L) (slot : I → ℝ)
    (word : List L) (hw : CyclicNonAlternating word)
    (pos : ∀ i, core i → Fin word.length)
    (hp : ∀ i hi, word.get (pos i hi) = label i)
    (hm : ∀ i j hi hj, slot i < slot j → pos j hj < pos i hi) :
    CoreNonAlternating core label slot := by
  have hn := (Routing.list_nonAlternating_iff word).mp (cyclicNonAlternating_iff.mp hw)
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  have h := hn (pos l hl) (pos k hk) (pos j hj) (pos i hi)
    (hm k l hk hl hkl) (hm j k hj hk hjk) (hm i j hi hj hij)
    (by simpa only [hp] using hjl.symm) (by simpa only [hp] using hik.symm)
  have he : label l = label k := by simpa only [hp] using h
  exact hik.trans (he.symm.trans hjl.symm)

#print axioms xyBusCode_lt_iff_lex
#print axioms xyBusX_lt_iff_code_reverse
#print axioms core_nonalternating_of_word_positions
#print axioms core_nonalternating_of_reverse_word_positions

end GlueRouteWords
end Conj1
