import Conj1.LetterATraceMerge
import Conj1.LetterAForestMergePatch

/-! Preserve every terminal site's actual trace component and hence its
isolation under the concrete MergePatch carrier identity. -/

noncomputable section

namespace Conj1.LetterA.Forest.MergePatch

variable {A K : Type*} [Fintype A] [Fintype K]
  {I : K → ObstacleInterval} {J : ∀ k, ContactInterval (I k)}
  {F : PortedForest A K I J} {a b : A} (P : MergePatch F a b)

theorem trace_component_left (hab : a ≠ b) (j : Fin 2) (c : ℝ)
    (htrace : ∀ i, Disjoint (Trace.trace j c P.added) (Trace.trace j c (F.profile i).carrier))
    {x : ℝ} (hx : x ∈ Trace.trace j c (F.profile a).carrier) :
    connectedComponentIn (Trace.trace j c P.profile.carrier) x =
      connectedComponentIn (Trace.trace j c (F.profile a).carrier) x := by
  rw [P.carrier]
  exact Trace.trace_merge_left
    (BlockTwoNormalCycle.profileSet_compact (F.profile a).rectangles).isClosed
    (BlockTwoNormalCycle.profileSet_compact (F.profile b).rectangles).isClosed
    P.added_compact.isClosed (F.disjoint a b hab) j c (htrace a) (htrace b) hx

theorem trace_component_right (hab : a ≠ b) (j : Fin 2) (c : ℝ)
    (htrace : ∀ i, Disjoint (Trace.trace j c P.added) (Trace.trace j c (F.profile i).carrier))
    {x : ℝ} (hx : x ∈ Trace.trace j c (F.profile b).carrier) :
    connectedComponentIn (Trace.trace j c P.profile.carrier) x =
      connectedComponentIn (Trace.trace j c (F.profile b).carrier) x := by
  rw [P.carrier]
  exact Trace.trace_merge_right
    (BlockTwoNormalCycle.profileSet_compact (F.profile a).rectangles).isClosed
    (BlockTwoNormalCycle.profileSet_compact (F.profile b).rectangles).isClosed
    P.added_compact.isClosed (F.disjoint a b hab) j c (htrace a) (htrace b) hx

def updatedProfile [DecidableEq A] (i : A) : Profile := if i = a then P.profile else F.profile i

def mergedRoot (_P : MergePatch F a b) [DecidableEq A] (i : A) : A := if i = b then a else i

theorem site_component_preserved [DecidableEq A] {T : Type*} (owner : T → A) (site : T → ℝ)
    (hab : a ≠ b) (j : Fin 2) (c : ℝ)
    (htrace : ∀ i, Disjoint (Trace.trace j c P.added) (Trace.trace j c (F.profile i).carrier))
    (hsite : ∀ t, site t ∈ Trace.trace j c (F.profile (owner t)).carrier) (t : T) :
    connectedComponentIn (Trace.trace j c (P.updatedProfile (P.mergedRoot (owner t))).carrier) (site t) =
      connectedComponentIn (Trace.trace j c (F.profile (owner t)).carrier) (site t) := by
  by_cases hb : owner t = b
  · simp only [mergedRoot, hb, if_pos rfl, ite_true, updatedProfile]
    exact P.trace_component_right hab j c htrace (hb ▸ hsite t)
  · by_cases ha : owner t = a
    · simp only [mergedRoot, if_neg hb, updatedProfile, if_pos ha]
      have hs : site t ∈ Trace.trace j c (F.profile a).carrier := ha ▸ hsite t
      rw [ha]
      exact P.trace_component_left hab j c htrace hs
    · simp only [mergedRoot, if_neg hb, updatedProfile, if_neg ha]

theorem sites_remain_isolated [DecidableEq A] {T : Type*} (owner : T → A) (site : T → ℝ)
    (hab : a ≠ b) (j : Fin 2) (c : ℝ)
    (htrace : ∀ i, Disjoint (Trace.trace j c P.added) (Trace.trace j c (F.profile i).carrier))
    (hsite : ∀ t, site t ∈ Trace.trace j c (F.profile (owner t)).carrier)
    (hiso : Function.Injective (fun t =>
      connectedComponentIn (Trace.trace j c (F.profile (owner t)).carrier) (site t))) :
    Function.Injective (fun t =>
      connectedComponentIn (Trace.trace j c (P.updatedProfile (P.mergedRoot (owner t))).carrier) (site t)) := by
  intro t u heq
  apply hiso
  dsimp only at heq ⊢
  rw [P.site_component_preserved owner site hab j c htrace hsite t,
    P.site_component_preserved owner site hab j c htrace hsite u] at heq
  exact heq

#print axioms trace_component_left
#print axioms site_component_preserved
#print axioms sites_remain_isolated

end Conj1.LetterA.Forest.MergePatch

end
