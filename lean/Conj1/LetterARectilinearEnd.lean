import Conj1.LetterARectilinearCollar

/-! A one-sided terminal-absorption collar. The terminal rectangle may be
wider than the route and may extend beyond its previous end. -/

noncomputable section

namespace Conj1.LetterA.Rectilinear

open Leaf

def upperEndRemainder (r : Rect) (j : Fin 2) (k : ℝ) : Set PlanePoint :=
  r.closed ∩ {p | p j ≤ k}

theorem upperEndRemainder_closed (r : Rect) (j : Fin 2) (k : ℝ) :
    IsClosed (upperEndRemainder r j k) :=
  (rect_compact r).isClosed.inter (isClosed_le (continuous_apply j) continuous_const)

theorem upperEnd_decomposition (r : Rect) (j : Fin 2) (k : ℝ)
    (hklo : r.lo j ≤ k) (hkhi : k < r.hi j) :
    r.closed = (intervalReplace r j k (r.hi j) hkhi).closed ∪ upperEndRemainder r j k := by
  ext p
  constructor
  · intro hp
    rcases le_total (p j) k with hpk | hkp
    · exact Or.inr ⟨hp, hpk⟩
    · exact Or.inl ((mem_intervalReplace _ _ _ _ _ _).mpr
        ⟨⟨hkp, (hp j).2⟩, fun i _ => hp i⟩)
  · rintro (hp | hp)
    · obtain ⟨hpj, hpo⟩ := (mem_intervalReplace _ _ _ _ _ _).mp hp
      intro i
      by_cases hi : i = j
      · subst i
        exact ⟨hklo.trans hpj.1, hpj.2⟩
      · exact hpo i hi
    · exact hp.1

theorem upperEnd_collar_interior (r s : Rect) (j : Fin 2) (k : ℝ)
    (hkhi : k < r.hi j) (hsk : k ≤ s.lo j)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed) :
    o ∈ interior (intervalReplace r j k (r.hi j) hkhi).closed := by
  apply (mem_interior_intervalReplace _ _ _ _ _ _).mpr
  rw [GlueGeom.rect_interior_eq_pi] at hor hos
  exact ⟨⟨hsk.trans_lt (hos j (Set.mem_univ j)).1, (hor j (Set.mem_univ j)).2⟩,
    fun i _ => hor i (Set.mem_univ i)⟩

/-- Absorb a terminal rectangle at the positive end of an existing tube.
The terminal's far end and transverse width are unrestricted. -/
theorem upperEnd_extension_disk (r s : Rect) (E : Set PlanePoint) (j : Fin 2) (k : ℝ)
    (hklo : r.lo j ≤ k) (hkhi : k < r.hi j) (hsk : k ≤ s.lo j)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed)
    (hE : IsClosed E) (hCE : Disjoint (intervalReplace r j k (r.hi j) hkhi).closed E)
    (hsE : Disjoint s.closed E)
    (hdisk : Nonempty (↥(r.closed ∪ E) ≃ₜ unitSquare)) :
    Nonempty (↥(r.closed ∪ E ∪ s.closed) ≃ₜ unitSquare) := by
  let A := (intervalReplace r j k (r.hi j) hkhi).closed
  let F := upperEndRemainder r j k ∪ E
  let h := rectangleUnionHomeomorph (intervalReplace r j k (r.hi j) hkhi) s o
    (upperEnd_collar_interior r s j k hkhi hsk o hor hos) hos
  have hi : A ∩ F = (A ∪ s.closed) ∩ F := by
    ext p
    constructor
    · rintro ⟨ha, hf⟩
      exact ⟨Or.inl ha, hf⟩
    · rintro ⟨ha | hs, hf⟩
      · exact ⟨ha, hf⟩
      · rcases hf with hf | he
        · refine ⟨(mem_intervalReplace _ _ _ _ _ _).mpr ?_, Or.inl hf⟩
          exact ⟨⟨hsk.trans (hs j).1, (hf.1 j).2⟩, fun i _ => hf.1 i⟩
        · exact False.elim (Set.disjoint_left.mp hsE hs he)
  have hfixed : ∀ p : A, (p : PlanePoint) ∈ F → (h p : PlanePoint) = p := by
    intro p hp
    rcases hp with hp | hp
    · apply rectangleUnionHomeomorph_fixed_side _ s o _ hos p j
      right
      have hpj := ((mem_intervalReplace _ _ _ _ _ _).mp p.property).1
      exact ⟨by simpa [intervalReplace] using le_antisymm hp.2 hpj.1,
        by simpa [intervalReplace] using hsk⟩
    · exact False.elim (Set.disjoint_left.mp hCE p.property hp)
  have hsource : A ∪ F = r.closed ∪ E := by
    rw [upperEnd_decomposition r j k hklo hkhi]
    simp only [A, F, Set.union_assoc]
  have htarget : (A ∪ s.closed) ∪ F = r.closed ∪ E ∪ s.closed := by
    rw [upperEnd_decomposition r j k hklo hkhi]
    dsimp [A, F]
    ac_rfl
  have hmap := pasteHomeomorph A (A ∪ s.closed) F h (rect_compact _).isClosed
    ((rect_compact _).isClosed.union (rect_compact _).isClosed)
    ((upperEndRemainder_closed r j k).union hE) hi (fun p hp hf => hfixed ⟨p, hp⟩ hf)
  have hd : Nonempty (↥(A ∪ F) ≃ₜ unitSquare) := by rwa [hsource]
  obtain ⟨hd⟩ := hd
  have ht : Nonempty (↥((A ∪ s.closed) ∪ F) ≃ₜ unitSquare) := ⟨hmap.symm.trans hd⟩
  rwa [htarget] at ht

/-- The terminal absorption produces an actual regular finite-rectangle
profile with connected interior, in addition to the disk homeomorphism. -/
theorem upperEnd_extension_profile (q : Profile) (r s : Rect) (E : Set PlanePoint)
    (j : Fin 2) (k : ℝ) (hklo : r.lo j ≤ k) (hkhi : k < r.hi j) (hsk : k ≤ s.lo j)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed)
    (hE : IsClosed E) (hCE : Disjoint (intervalReplace r j k (r.hi j) hkhi).closed E)
    (hsE : Disjoint s.closed E) (hq : q.carrier = r.closed ∪ E) (hqs : IsSimpleProfile q) :
    ∃ p : Profile, p.carrier = q.carrier ∪ s.closed ∧ IsSimpleProfile p := by
  let t := GlueGeom.rectangleProfile s
  have ht : t.carrier = s.closed := GlueGeom.rectangleProfile_carrier s
  have hov : (interior q.carrier ∩ interior t.carrier).Nonempty := by
    rw [hq, ht]
    exact ⟨o, interior_mono Set.subset_union_left hor, hos⟩
  let p := GlueGeom.mergeProfiles q t hov
  have hp : p.carrier = q.carrier ∪ s.closed := by
    rw [GlueGeom.mergeProfiles_carrier, ht]
  refine ⟨p, hp, ?_⟩
  have hdisk : Nonempty (↥(r.closed ∪ E) ≃ₜ unitSquare) := by
    unfold IsSimpleProfile at hqs
    rw [hq] at hqs
    exact hqs
  have hd := upperEnd_extension_disk r s E j k hklo hkhi hsk o hor hos hE hCE hsE hdisk
  unfold IsSimpleProfile
  rw [hp, hq]
  exact hd

#print axioms upperEnd_extension_disk
#print axioms upperEnd_extension_profile

end Conj1.LetterA.Rectilinear
