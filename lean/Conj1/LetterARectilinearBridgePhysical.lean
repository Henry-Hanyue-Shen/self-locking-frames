import Conj1.LetterARectilinearBridgeMerge
import Conj1.LetterAForestNarrowTube

/-! A physical bridge: an exposed source subcollar, a generic pinned route,
and a literal target rectangle give the exact ambient merge. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem pinned_bridge_ambient_merge {C : Fin 2 → Finset ℝ} {S E : Set PlanePoint}
    (r c t R T : Rect) (j k : Fin 2) (x p a y q : PlanePoint) (ps : List PlanePoint)
    (hE : IsClosed E) (hSE : Disjoint S E)
    (hcr : c.closed ⊆ r.closed) (hrc : r.hi j ≤ c.hi j) (hcE : Disjoint c.closed E)
    (hx : x ∈ interior c.closed) (hy : y ∈ interior t.closed)
    (hp : PositivePort R x p j) (hq : PositivePort T y q k)
    (hR : S ∩ R.closed ⊆ segment x p) (hT : S ∩ T.closed ⊆ segment y q)
    (hrlocal : S ∩ r.closed ⊆ segment x p) (htlocal : S ∩ t.closed ⊆ segment y q)
    (hrback : r.hi j < R.hi j) (htback : t.hi k < T.hi k)
    (hMT : Disjoint (r.closed ∪ E) T.closed) (hMt : Disjoint (r.closed ∪ E) t.closed)
    (h : GenericMinimalChain C S x (a :: ps) y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' (r.closed ∪ E) = ((r.closed ∪ E) ∪ tubeCarrier ε hε x (a :: ps)) ∪ t.closed := by
  let M := r.closed ∪ E
  have hM : IsClosed M := (Leaf.rect_compact r).isClosed.union hE
  have hxM : x ∈ M := Or.inl (hcr (interior_subset hx))
  have hyM : y ∉ M := fun hym => Set.disjoint_left.mp hMt hym (interior_subset hy)
  have hxT : x ∉ T.closed := fun hxT => Set.disjoint_left.mp hMT hxM hxT
  have hxt : x ∉ t.closed := fun hxt => Set.disjoint_left.mp hMt hxM hxt
  have hMlocal : S ∩ M ⊆ segment x p := by
    rintro z ⟨hzS, hzM⟩
    rcases hzM with hzr | hzE
    · exact hrlocal ⟨hzS, hzr⟩
    · exact False.elim (Set.disjoint_left.mp hSE hzS hzE)
  have hMbound : ∀ z ∈ S ∩ M, z j < R.hi j := by
    rintro z ⟨hzS, hzr | hzE⟩
    · exact (hzr j).2.trans_lt hrback
    · exact False.elim (Set.disjoint_left.mp hSE hzS hzE)
  have htail : Disjoint (chainTrace a ps) M := hp.all_tail_avoids_material hR h hMlocal hMbound hyM
  have hxa : Step S x a := by
    cases h.1.1 with
    | cons hxa _ => exact hxa
  obtain ⟨hdir, htrans⟩ := hp.step_direction hR hxa
  have hseg : Disjoint (segment x a) E := hSE.mono_left hxa.contained
  have hgrowth := Forest.narrow_source_route_growth r c E hE j hcr hrc x a y ps hx hdir htrans hcE hseg h htail
  cases he : reverseDest x (a :: ps) with
  | nil =>
    have hn := reverseDest_length x (a :: ps)
    rw [he] at hn
    simp at hn
  | cons b qs =>
    have hrev : GenericMinimalChain C S y (b :: qs) x := by simpa only [he] using h.reverse
    have hreverse (ε : ℝ) (hε : 0 < ε) :
        tubeCarrier ε hε y (b :: qs) = tubeCarrier ε hε x (a :: ps) := by
      simpa only [he] using h.1.1.tubeCarrier_reverse ε hε
    have hgrowth' : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
        ∃ H : PlanePoint ≃ₜ PlanePoint, H '' M = M ∪ tubeCarrier ε hε y (b :: qs) := by
      obtain ⟨δ, hδ, hh⟩ := hgrowth
      refine ⟨δ, hδ, ?_⟩
      intro ε hε hbound
      obtain ⟨H, him⟩ := hh ε hε hbound
      exact ⟨H, by rwa [hreverse ε hε]⟩
    obtain ⟨δ, hδ, hh⟩ := hq.merge_after_source_growth hT hrev htback hy htlocal hxT hxt hM hMT hMt hgrowth'
    refine ⟨δ, hδ, ?_⟩
    intro ε hε hbound
    obtain ⟨H, him⟩ := hh ε hε hbound
    exact ⟨H, by rwa [hreverse ε hε] at him⟩

theorem pinned_bridge_simple_profile {C : Fin 2 → Finset ℝ} {S E : Set PlanePoint}
    (r c t R T : Rect) (j k : Fin 2) (x p a y q : PlanePoint) (ps : List PlanePoint)
    (hE : IsClosed E) (hSE : Disjoint S E)
    (hcr : c.closed ⊆ r.closed) (hrc : r.hi j ≤ c.hi j) (hcE : Disjoint c.closed E)
    (hx : x ∈ interior c.closed) (hy : y ∈ interior t.closed)
    (hp : PositivePort R x p j) (hq : PositivePort T y q k)
    (hR : S ∩ R.closed ⊆ segment x p) (hT : S ∩ T.closed ⊆ segment y q)
    (hrlocal : S ∩ r.closed ⊆ segment x p) (htlocal : S ∩ t.closed ⊆ segment y q)
    (hrback : r.hi j < R.hi j) (htback : t.hi k < T.hi k)
    (hMT : Disjoint (r.closed ∪ E) T.closed) (hMt : Disjoint (r.closed ∪ E) t.closed)
    (h : GenericMinimalChain C S x (a :: ps) y)
    (Q : Profile) (hQ : Q.carrier = r.closed ∪ E) (hsimple : IsSimpleProfile Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ P : Profile, P.carrier = (Q.carrier ∪ tubeCarrier ε hε x (a :: ps)) ∪ t.closed ∧
        IsSimpleProfile P ∧ ∃ H : PlanePoint ≃ₜ PlanePoint, H '' Q.carrier = P.carrier := by
  obtain ⟨δ, hδ, hh⟩ := pinned_bridge_ambient_merge r c t R T j k x p a y q ps
    hE hSE hcr hrc hcE hx hy hp hq hR hT hrlocal htlocal hrback htback hMT hMt h
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound
  obtain ⟨H, him⟩ := hh ε hε hbound
  have hi : H '' Q.carrier = (Q.carrier ∪ tubeCarrier ε hε x (a :: ps)) ∪ t.closed := by rwa [hQ]
  have hxQ : x ∈ interior Q.carrier := by
    rw [hQ]
    exact interior_mono (hcr.trans Set.subset_union_left) hx
  obtain ⟨P, hP, hPsimple⟩ := simple_profile_of_bridge_image h.1.1 Q t hsimple hxQ hy ε hε H hi
  exact ⟨P, hP, hPsimple, H, hi.trans hP.symm⟩

#print axioms pinned_bridge_ambient_merge
#print axioms pinned_bridge_simple_profile

end Conj1.LetterA.Rectilinear
