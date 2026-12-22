import Conj1.LetterARectilinearBridgePort
import Conj1.LetterAForestLowerEnd

/-! Actual absorption of the wide target rectangle by the last route tube.
The route is read backwards, starting inside the target. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem PositivePort.all_head_exit {C : Fin 2 → Finset ℝ} {S : Set PlanePoint}
    {R : Rect} {y q a x : PlanePoint} {j : Fin 2} {ps : List PlanePoint}
    (hp : PositivePort R y q j) (ha : S ∩ R.closed ⊆ segment y q)
    (h : GenericMinimalChain C S y (a :: ps) x) (hx : x ∉ interior R.closed) :
    R.hi j ≤ a j ∧ ∀ k, k ≠ j → a k = y k := by
  obtain ⟨hya, hrest⟩ : Step S y a ∧ Chain S a ps x := by
    cases h.1.1 with
    | cons hya hrest => exact ⟨hya, hrest⟩
  cases ps with
  | nil =>
    have hax : a = x := by cases hrest; rfl
    obtain ⟨hdir, heq⟩ := hp.step_direction ha hya
    refine ⟨?_, heq⟩
    by_contra hn
    apply hx
    rw [← hax, GlueGeom.rect_interior_eq_pi]
    have hy := hp.inside
    rw [GlueGeom.rect_interior_eq_pi] at hy
    intro k _
    by_cases hk : k = j
    · subst k
      exact ⟨(hy j (Set.mem_univ j)).1.trans_le hdir, lt_of_not_ge hn⟩
    · rw [heq k hk]
      exact hy k (Set.mem_univ k)
  | cons b ps =>
    cases hrest with
    | cons hab hrest => exact hp.head_exit ha h hya hab hrest

/- -/
theorem PositivePort.target_absorption {C : Fin 2 → Finset ℝ} {S M : Set PlanePoint}
    {t R : Rect} {y q a x : PlanePoint} {j : Fin 2} {ps : List PlanePoint}
    (hp : PositivePort R y q j) (ha : S ∩ R.closed ⊆ segment y q)
    (h : GenericMinimalChain C S y (a :: ps) x)
    (ht : ∀ k, R.lo k < t.lo k ∧ t.hi k < R.hi k)
    (hy : y ∈ interior t.closed) (hx : x ∉ R.closed)
    (hM : IsClosed M) (hMR : Disjoint M R.closed) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' (M ∪ tubeCarrier ε hε y (a :: ps)) =
          (M ∪ tubeCarrier ε hε y (a :: ps)) ∪ t.closed ∧
        ∀ z ∈ M ∪ tubeCarrier ε hε a ps, H z = z := by
  let k := (t.hi j + R.hi j) / 2
  have htk : t.hi j < k := by dsimp [k]; linarith [(ht j).2]
  have hkR : k < R.hi j := by dsimp [k]; linarith [(ht j).2]
  have hlk : t.lo j < k := (t.positive j).trans htk
  let K := Leaf.intervalReplace t j (t.lo j) k hlk
  have hKR : K.closed ⊆ interior R.closed := by
    rw [GlueGeom.rect_interior_eq_pi]
    intro z hz i _
    obtain ⟨hzj, hzo⟩ := (Leaf.mem_intervalReplace t j (t.lo j) k hlk z).mp hz
    by_cases hi : i = j
    · subst i
      exact ⟨(ht j).1.trans_le hzj.1, hzj.2.trans_lt hkR⟩
    · exact ⟨(ht i).1.trans_le (hzo i hi).1, (hzo i hi).2.trans_lt (ht i).2⟩
  have htK : t.closed ⊆ K.closed := by
    intro z hz
    exact (Leaf.mem_intervalReplace t j (t.lo j) k hlk z).mpr
      ⟨⟨(hz j).1, (hz j).2.trans htk.le⟩, fun i _ => hz i⟩
  have hKlocal : S ∩ K.closed ⊆ segment y q :=
    fun z hz => ha ⟨hz.1, interior_subset (hKR hz.2)⟩
  have hKbound : ∀ z ∈ S ∩ K.closed, z j < R.hi j := by
    intro z hz
    have hzR := hKR hz.2
    rw [GlueGeom.rect_interior_eq_pi] at hzR
    exact (hzR j (Set.mem_univ j)).2
  obtain ⟨δ₁, hδ₁, htail⟩ := hp.all_tail_tubes_avoid_material ha h hKlocal hKbound
    (fun hz => hx (interior_subset (hKR hz))) (Leaf.rect_compact K).isClosed
  have hself : segment y y ⊆ interior t.closed := by
    intro z hz
    have he : z = y := by
      funext i
      exact le_antisymm (by simpa using (hz i).2) (by simpa using (hz i).1)
    exact he ▸ hy
  obtain ⟨δ₂, hδ₂, hsquare⟩ := tube_subset_open isOpen_interior hself
  obtain ⟨haj, hat⟩ := hp.all_head_exit ha h (fun hz => hx (interior_subset hz))
  have hy' := hy
  rw [GlueGeom.rect_interior_eq_pi] at hy'
  have hyaj : y j ≤ a j := ((hy' j (Set.mem_univ j)).2.le.trans (ht j).2.le).trans haj
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro ε hε hbound
  let r := Trace.tubeRect y a ε hε
  let E := M ∪ tubeCarrier ε hε a ps
  have hlow : r.lo j < k := by
    dsimp [r, Trace.tubeRect]
    rw [min_eq_left hyaj]
    linarith [(hy' j (Set.mem_univ j)).2]
  have hhigh : k ≤ r.hi j := by
    dsimp [r, Trace.tubeRect]
    rw [max_eq_right hyaj]
    linarith
  have hsq := hsquare ε hε (hbound.trans (min_le_right _ _))
  have hbnds (i : Fin 2) : t.lo i < y i - ε ∧ y i + ε < t.hi i := by
    have hlo : (fun z => y z - ε) ∈ (Trace.tubeRect y y ε hε).closed := by
      intro z
      simp only [Trace.tubeRect, min_self, max_self]
      constructor <;> linarith
    have hhi : (fun z => y z + ε) ∈ (Trace.tubeRect y y ε hε).closed := by
      intro z
      simp only [Trace.tubeRect, min_self, max_self]
      constructor <;> linarith
    have hl := hsq hlo
    have hh := hsq hhi
    rw [GlueGeom.rect_interior_eq_pi] at hl hh
    exact ⟨(hl i (Set.mem_univ i)).1, (hh i (Set.mem_univ i)).2⟩
  have hCK : (Leaf.intervalReplace r j (r.lo j) k hlow).closed ⊆ K.closed := by
    intro z hz
    obtain ⟨hzj, hzo⟩ := (Leaf.mem_intervalReplace r j (r.lo j) k hlow z).mp hz
    apply (Leaf.mem_intervalReplace t j (t.lo j) k hlk z).mpr
    refine ⟨⟨?_, hzj.2⟩, ?_⟩
    · have hlo : r.lo j = y j - ε := by simp [r, Trace.tubeRect, min_eq_left hyaj]
      rw [hlo] at hzj
      exact (hbnds j).1.le.trans hzj.1
    · intro i hi
      have hzi := hzo i hi
      have heq := hat i hi
      simp only [r, Trace.tubeRect, heq, min_self, max_self] at hzi
      exact ⟨(hbnds i).1.le.trans hzi.1, hzi.2.trans (hbnds i).2.le⟩
  have hKE : Disjoint K.closed E := by
    apply Disjoint.union_right
    · exact hMR.symm.mono_left (fun z hz => interior_subset (hKR hz))
    · exact (htail ε hε (hbound.trans (min_le_left _ _))).symm
  obtain ⟨H, him, hfix⟩ := Forest.lowerEnd_ambient_extension r t E j k hlow hhigh
    htk.le y (tube_end_interior y a ε hε).1 hy
    (hM.union (tubeCarrier_compact ε hε a ps).isClosed) (hKE.mono_left hCK) (hKE.mono_left htK)
  have he : M ∪ tubeCarrier ε hε y (a :: ps) = r.closed ∪ E := by
    change M ∪ (_ ∪ _) = _ ∪ (M ∪ _)
    ac_rfl
  exact ⟨H, by rwa [he], hfix⟩

#print axioms PositivePort.all_head_exit
#print axioms PositivePort.target_absorption

end Conj1.LetterA.Rectilinear
