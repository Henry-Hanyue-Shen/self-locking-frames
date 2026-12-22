import Conj1.LetterAIntervalsAttachmentSeeds
import Conj1.LetterAForestPorts

/-! Literal narrow initial ports on rectangle upper faces. Common compact
clearances make all guards disjoint from other seeds and obstacles, while
generic face points make every guard avoid future critical lines. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem exists_good_upper_face_point (r : Rect) (j : Fin 2) (C : Fin 2 → Finset ℝ)
    (hj : ∀ c ∈ C j, c ≠ r.hi j) :
    ∃ p : PlanePoint, p j = r.hi j ∧
      (∀ k, k ≠ j → r.lo k < p k ∧ p k < r.hi k) ∧ Rectilinear.Good C p := by
  classical
  have hex : ∃ t : ℝ, r.lo (Trace.other j) < t ∧ t < r.hi (Trace.other j) ∧
      t ∉ C (Trace.other j) := by
    have hi := Set.Ioo_infinite (r.positive (Trace.other j))
    by_contra hn
    apply hi
    apply (C (Trace.other j)).finite_toSet.subset
    intro t ht
    by_contra hm
    exact hn ⟨t, ht.1, ht.2, hm⟩
  obtain ⟨t, htlo, hthi, htC⟩ := hex
  let p := Trace.linePoint j (r.hi j) t
  refine ⟨p, Trace.linePoint_fixed _ _ _, ?_, ?_⟩
  · intro k hk
    have he := (Trace.eq_fixed_or_other j k).resolve_left hk
    subst k
    simpa only [p, Trace.linePoint_other] using And.intro htlo hthi
  · intro k hk
    rcases Trace.eq_fixed_or_other j k with hkj | hkj
    · subst k
      have hc : r.hi j ∈ C j := by simpa only [p, Trace.linePoint_fixed] using hk
      exact hj _ hc rfl
    · subst k
      exact htC (by simpa only [p, Trace.linePoint_other] using hk)

def rectangleUpperPort (r : Rect) (j : Fin 2) (p : PlanePoint)
    (hface : p j = r.hi j) (ε : ℝ) (hε : 0 < ε)
    (hlo : ∀ k, ε ≤ p k - r.lo k)
    (hhi : ∀ k, k ≠ j → ε ≤ r.hi k - p k) : UpperPort (GlueGeom.rectangleProfile r) where
  terminal := r
  remainder := ∅
  remainder_closed := isClosed_empty
  carrier := by rw [GlueGeom.rectangleProfile_carrier, Set.union_empty]
  axis := j
  guard := centeredRect p ε hε
  lower_fit k := by change r.lo k ≤ p k - ε; linarith [hlo k]
  overlaps := by change p j - ε < r.hi j; rw [hface]; linarith
  past_face := by change r.hi j < p j + ε; rw [hface]; linarith
  transverse_fit k hk := by change p k + ε ≤ r.hi k; linarith [hhi k hk]
  free := by simp

theorem centeredRect_subset_enlarge (r : Rect) (p : PlanePoint) (hp : p ∈ r.closed)
    (ε : ℝ) (hε : 0 < ε) :
    (centeredRect p ε hε).closed ⊆ ((rectClosedBox r).enlarge ε hε).closed := by
  intro z hz k
  have hzk := hz k
  change p k - ε ≤ z k ∧ z k ≤ p k + ε at hzk
  change r.lo k - ε ≤ z k ∧ z k ≤ r.hi k + ε
  constructor <;> linarith [(hp k).1, (hp k).2, hzk.1, hzk.2]

theorem exists_rectangle_family_ports {A : Type*} [Fintype A]
    (r : A → Rect) (axis : A → Fin 2) (p : A → PlanePoint)
    (hface : ∀ i, p i (axis i) = (r i).hi (axis i))
    (htrans : ∀ i k, k ≠ axis i → (r i).lo k < p i k ∧ p i k < (r i).hi k)
    (hpair : ∀ i j, i ≠ j → Disjoint (r i).closed (r j).closed)
    (C : Fin 2 → Finset ℝ) (hgood : ∀ i, Rectilinear.Good C (p i))
    (B : Set PlanePoint) (hB : IsClosed B) (hpB : ∀ i, p i ∉ B) :
    ∃ P : ∀ i, UpperPort (GlueGeom.rectangleProfile (r i)),
      (∀ i, (P i).terminal = r i ∧ (P i).axis = axis i ∧ (P i).remainder = ∅) ∧
      (∀ i j, i ≠ j → Disjoint (P i).guard.closed (P j).guard.closed) ∧
      (∀ i j, i ≠ j → Disjoint (P i).guard.closed (r j).closed) ∧
      (∀ i, Disjoint (P i).guard.closed B) ∧
      (∀ i j c, c ∈ C j → Trace.trace j c (P i).guard.closed = ∅) := by
  classical
  have hp i : p i ∈ (r i).closed := by
    intro k
    by_cases hk : k = axis i
    · subst k
      rw [hface i]
      exact ⟨((r i).positive _).le, le_rfl⟩
    · exact ⟨(htrans i k hk).1.le, (htrans i k hk).2.le⟩
  let PointBox (i : A) : Detour.ClosedBox := ⟨p i, p i, fun _ => le_rfl⟩
  have hpoint (i : A) : Disjoint (PointBox i).carrier B := by
    apply Set.disjoint_left.mpr
    intro z hz hb
    have he : z = p i := by
      funext k
      exact le_antisymm (hz k).2 (hz k).1
    exact hpB i (he ▸ hb)
  choose d hd hav using (fun i => closedBox_enlargement_avoid hB (PointBox i) (hpoint i))
  obtain ⟨d₀, hd₀, hdmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  let Pair := {ij : A × A // ij.1 ≠ ij.2}
  have hex (e : Pair) := (rectClosedBox (r e.val.1)).exists_pair_clearance
    (rectClosedBox (r e.val.2)) (hpair e.val.1 e.val.2 e.property)
  choose g hg hgap using hex
  obtain ⟨g₀, hg₀, hgmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound g hg
  let fit (e : A × Fin 2) := if e.2 = axis e.1 then
    (r e.1).hi e.2 - (r e.1).lo e.2 else
    min (p e.1 e.2 - (r e.1).lo e.2) ((r e.1).hi e.2 - p e.1 e.2)
  have hfit (e : A × Fin 2) : 0 < fit e := by
    dsimp [fit]
    split_ifs with he
    · exact sub_pos.mpr ((r e.1).positive e.2)
    · exact lt_min (sub_pos.mpr (htrans e.1 e.2 he).1) (sub_pos.mpr (htrans e.1 e.2 he).2)
  obtain ⟨f₀, hf₀, hfmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound fit hfit
  obtain ⟨ε, hε, hεlim, _, hline⟩ := exists_generic_terminal_rectangles p C
    (min d₀ (min g₀ f₀)) (lt_min hd₀ (lt_min hg₀ hf₀))
  have hεd : ε ≤ d₀ := hεlim.le.trans (min_le_left _ _)
  have hεg : ε ≤ g₀ := hεlim.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεf : ε ≤ f₀ := hεlim.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlo i k : ε ≤ p i k - (r i).lo k := by
    have hh := hεf.trans (hfmin (i, k))
    by_cases hk : k = axis i
    · subst k
      simpa only [fit, if_pos rfl, hface i] using hh
    · exact (by simpa only [fit, if_neg hk] using hh :
        ε ≤ min (p i k - (r i).lo k) ((r i).hi k - p i k)) |>.trans (min_le_left _ _)
  have hhi i k (hk : k ≠ axis i) : ε ≤ (r i).hi k - p i k := by
    have hh := hεf.trans (hfmin (i, k))
    exact (by simpa only [fit, if_neg hk] using hh :
      ε ≤ min (p i k - (r i).lo k) ((r i).hi k - p i k)) |>.trans (min_le_right _ _)
  let P i := rectangleUpperPort (r i) (axis i) (p i) (hface i) ε hε (hlo i) (hhi i)
  have hgpair i j (hij : i ≠ j) :
      Disjoint ((rectClosedBox (r i)).enlarge ε hε).closed
        ((rectClosedBox (r j)).enlarge ε hε).closed :=
    hgap ⟨(i, j), hij⟩ ε hε (hεg.trans (hgmin _))
  refine ⟨P, fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact (hgpair i j hij).mono (centeredRect_subset_enlarge _ _ (hp i) ε hε)
      (centeredRect_subset_enlarge _ _ (hp j) ε hε)
  · intro i j hij
    exact (hgpair i j hij).mono (centeredRect_subset_enlarge _ _ (hp i) ε hε)
      ((rectClosedBox (r j)).localPush ε hε).subset
  · intro i
    exact hav i ε hε (hεd.trans (hdmin i))
  · intro i j c hc
    apply rectangle_trace_empty_of_line_absent
    intro hh
    exact hgood i j ((hline i j c hc).mp hh ▸ hc)

#print axioms exists_good_upper_face_point
#print axioms exists_rectangle_family_ports

end Conj1.LetterA.Forest

end
