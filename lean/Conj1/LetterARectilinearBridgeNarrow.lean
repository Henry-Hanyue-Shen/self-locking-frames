import Conj1.LetterARectilinearBridgeAbsorb

/- -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem PositivePort.target_absorption_narrow {C : Fin 2 → Finset ℝ}
    {S M : Set PlanePoint} {t R : Rect} {y q a x : PlanePoint}
    {j : Fin 2} {ps : List PlanePoint}
    (hp : PositivePort R y q j) (ha : S ∩ R.closed ⊆ segment y q)
    (h : GenericMinimalChain C S y (a :: ps) x)
    (ht : t.hi j < R.hi j) (hy : y ∈ interior t.closed)
    (hlocal : S ∩ t.closed ⊆ segment y q) (hxR : x ∉ R.closed) (hxt : x ∉ t.closed)
    (hM : IsClosed M) (hMR : Disjoint M R.closed) (hMt : Disjoint M t.closed) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' (M ∪ tubeCarrier ε hε y (a :: ps)) =
          (M ∪ tubeCarrier ε hε y (a :: ps)) ∪ t.closed ∧
        ∀ z ∈ M ∪ tubeCarrier ε hε a ps, H z = z := by
  have hyR := hp.inside
  have hyt := hy
  rw [GlueGeom.rect_interior_eq_pi] at hyR hyt
  let k := (t.hi j + R.hi j) / 2
  have htk : t.hi j < k := by dsimp [k]; linarith
  have hkR : k < R.hi j := by dsimp [k]; linarith
  let K : Rect := {
    lo := fun i => (R.lo i + y i) / 2
    hi := fun i => if i = j then k else (y i + R.hi i) / 2
    positive := by
      intro i
      split_ifs with hi
      · subst i
        linarith [(hyR j (Set.mem_univ j)).1, (hyt j (Set.mem_univ j)).2]
      · linarith [(hyR i (Set.mem_univ i)).1, (hyR i (Set.mem_univ i)).2] }
  have hKR : K.closed ⊆ interior R.closed := by
    rw [GlueGeom.rect_interior_eq_pi]
    intro z hz i _
    have hzi := hz i
    dsimp [K] at hzi
    split_ifs at hzi with hi
    · subst i
      constructor <;> linarith [(hyR j (Set.mem_univ j)).1]
    · constructor <;> linarith [(hyR i (Set.mem_univ i)).1, (hyR i (Set.mem_univ i)).2]
  have hyK : y ∈ interior K.closed := by
    rw [GlueGeom.rect_interior_eq_pi]
    intro i _
    dsimp [K]
    split_ifs with hi
    · subst i
      constructor <;> linarith [(hyR j (Set.mem_univ j)).1, (hyt j (Set.mem_univ j)).2]
    · constructor <;> linarith [(hyR i (Set.mem_univ i)).1, (hyR i (Set.mem_univ i)).2]
  have hKlocal : S ∩ K.closed ⊆ segment y q :=
    fun z hz => ha ⟨hz.1, interior_subset (hKR hz.2)⟩
  have hKbound : ∀ z ∈ S ∩ K.closed, z j < R.hi j := by
    intro z hz
    have hzR := hKR hz.2
    rw [GlueGeom.rect_interior_eq_pi] at hzR
    exact (hzR j (Set.mem_univ j)).2
  obtain ⟨δ₁, hδ₁, htailK⟩ := hp.all_tail_tubes_avoid_material ha h hKlocal hKbound
    (fun hz => hxR (interior_subset (hKR hz))) (Leaf.rect_compact K).isClosed
  obtain ⟨δ₂, hδ₂, htailt⟩ := hp.all_tail_tubes_avoid_material ha h hlocal
    (fun z hz => (hz.2 j).2.trans_lt ht) hxt (Leaf.rect_compact t).isClosed
  have hself : segment y y ⊆ interior K.closed := by
    intro z hz
    have he : z = y := by
      funext i
      exact le_antisymm (by simpa using (hz i).2) (by simpa using (hz i).1)
    exact he ▸ hyK
  obtain ⟨δ₃, hδ₃, hsquare⟩ := tube_subset_open isOpen_interior hself
  obtain ⟨haj, hat⟩ := hp.all_head_exit ha h (fun hz => hxR (interior_subset hz))
  have hyaj : y j ≤ a j := ((hyt j (Set.mem_univ j)).2.le.trans ht.le).trans haj
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_⟩
  intro ε hε hbound
  have hε₁ := hbound.trans (min_le_left _ _)
  have hε₂ := hbound.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ := hbound.trans ((min_le_right _ _).trans (min_le_right _ _))
  let r := Trace.tubeRect y a ε hε
  let E := M ∪ tubeCarrier ε hε a ps
  have hlow : r.lo j < k := by
    dsimp [r, Trace.tubeRect]
    rw [min_eq_left hyaj]
    linarith [(hyt j (Set.mem_univ j)).2]
  have hhigh : k ≤ r.hi j := by
    dsimp [r, Trace.tubeRect]
    rw [max_eq_right hyaj]
    linarith
  have hsq := hsquare ε hε hε₃
  have hbnds (i : Fin 2) : K.lo i < y i - ε ∧ y i + ε < K.hi i := by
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
    intro z hz i
    obtain ⟨hzj, hzo⟩ := (Leaf.mem_intervalReplace r j (r.lo j) k hlow z).mp hz
    by_cases hi : i = j
    · subst i
      have hlo : r.lo j = y j - ε := by simp [r, Trace.tubeRect, min_eq_left hyaj]
      rw [hlo] at hzj
      exact ⟨(hbnds j).1.le.trans hzj.1, by simpa [K] using hzj.2⟩
    · have hzi := hzo i hi
      have heq := hat i hi
      simp only [r, Trace.tubeRect, heq, min_self, max_self] at hzi
      exact ⟨(hbnds i).1.le.trans hzi.1, hzi.2.trans (hbnds i).2.le⟩
  have hKE : Disjoint K.closed E :=
    (hMR.symm.mono_left (fun z hz => interior_subset (hKR hz))).union_right (htailK ε hε hε₁).symm
  have htE : Disjoint t.closed E := hMt.symm.union_right (htailt ε hε hε₂).symm
  obtain ⟨H, him, hfix⟩ := Forest.lowerEnd_ambient_extension r t E j k hlow hhigh
    htk.le y (tube_end_interior y a ε hε).1 hy
    (hM.union (tubeCarrier_compact ε hε a ps).isClosed) (hKE.mono_left hCK) htE
  have he : M ∪ tubeCarrier ε hε y (a :: ps) = r.closed ∪ E := by
    change M ∪ (_ ∪ _) = _ ∪ (M ∪ _)
    ac_rfl
  exact ⟨H, by rwa [he], hfix⟩

#print axioms PositivePort.target_absorption_narrow

end Conj1.LetterA.Rectilinear
