import Conj1.LetterARectilinearEnd

noncomputable section

namespace Conj1.LetterA.Rectilinear

open Leaf

def trimTip (s : Rect) (j : Fin 2) (h : ℝ) (hh : s.lo j + h < s.hi j) : Rect :=
  intervalReplace s j (s.lo j + h) (s.hi j) hh

theorem trimTip_subset (s : Rect) (j : Fin 2) (h : ℝ) (hh : s.lo j + h < s.hi j)
    (hpos : 0 ≤ h) : (trimTip s j h hh).closed ⊆ s.closed := by
  intro p hp
  obtain ⟨hpj, hpo⟩ := (mem_intervalReplace _ _ _ _ _ _).mp hp
  intro k
  by_cases hk : k = j
  · subst k
    constructor <;> linarith [hpj.1, hpj.2]
  · exact hpo k hk

theorem trimTip_lo_mono (s : Rect) (j : Fin 2) (h : ℝ) (hh : s.lo j + h < s.hi j)
    (hpos : 0 ≤ h) (k : Fin 2) : s.lo k ≤ (trimTip s j h hh).lo k := by
  by_cases hk : k = j
  · subst k
    simpa [trimTip, intervalReplace] using (show s.lo j ≤ s.lo j + h by linarith)
  · simp [trimTip, intervalReplace, hk]

theorem trimTip_interior (s : Rect) (j : Fin 2) (h : ℝ) (hh : s.lo j + h < s.hi j)
    (o : PlanePoint) (hos : o ∈ interior s.closed) (hstem : s.lo j + h < o j) :
    o ∈ interior (trimTip s j h hh).closed := by
  apply (mem_interior_intervalReplace _ _ _ _ _ _).mpr
  rw [GlueGeom.rect_interior_eq_pi] at hos
  exact ⟨⟨hstem, (hos j (Set.mem_univ j)).2⟩, fun k _ => hos k (Set.mem_univ k)⟩

theorem trimTip_retains_stem (s : Rect) (j : Fin 2) (h : ℝ) (hh : s.lo j + h < s.hi j)
    (o : PlanePoint) (hstem : s.lo j + h ≤ o j) :
    {p ∈ s.closed | o j ≤ p j} ⊆ (trimTip s j h hh).closed := by
  intro p hp
  apply (mem_intervalReplace _ _ _ _ _ _).mpr
  exact ⟨⟨hstem.trans hp.2, (hp.1 j).2⟩, fun k _ => hp.1 k⟩

/-- Leaf-tip shortening leaves the entire previously constructed core fixed,
retains a fixed stem region of the terminal, and preserves both the disk and
connected-interior profile properties. The incoming collar axis `j` and tip
normal coordinate `tip` may be different. -/
theorem upperEnd_trimmed_profile (q : Profile) (r s : Rect) (E : Set PlanePoint)
    (j tip : Fin 2) (k : ℝ) (hklo : r.lo j ≤ k) (hkhi : k < r.hi j) (hsk : k ≤ s.lo j)
    (o : PlanePoint) (hor : o ∈ interior r.closed) (hos : o ∈ interior s.closed)
    (hE : IsClosed E) (hCE : Disjoint (intervalReplace r j k (r.hi j) hkhi).closed E)
    (hsE : Disjoint s.closed E) (hq : q.carrier = r.closed ∪ E) (hqs : IsSimpleProfile q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 ≤ h → h ≤ δ →
      ∃ hh : s.lo tip + h < s.hi tip, ∃ p : Profile,
        p.carrier = q.carrier ∪ (trimTip s tip h hh).closed ∧ IsSimpleProfile p ∧
        p.carrier ⊆ q.carrier ∪ s.closed ∧
        q.carrier ⊆ p.carrier ∧ {z ∈ s.closed | o tip ≤ z tip} ⊆ p.carrier := by
  have hot := hos
  rw [GlueGeom.rect_interior_eq_pi] at hot
  have hmargin := (hot tip (Set.mem_univ tip)).1
  refine ⟨(o tip - s.lo tip) / 2, by linarith, ?_⟩
  intro h hpos hbound
  have hstem : s.lo tip + h < o tip := by linarith
  have hh : s.lo tip + h < s.hi tip := hstem.trans (hot tip (Set.mem_univ tip)).2
  let t := trimTip s tip h hh
  have htlo : k ≤ t.lo j := hsk.trans (trimTip_lo_mono s tip h hh hpos j)
  have hot' : o ∈ interior t.closed := trimTip_interior s tip h hh o hos hstem
  have hts : t.closed ⊆ s.closed := trimTip_subset s tip h hh hpos
  obtain ⟨p, hp, hps⟩ := upperEnd_extension_profile q r t E j k hklo hkhi htlo o
    hor hot' hE hCE (hsE.mono_left hts) hq hqs
  refine ⟨hh, p, hp, hps, ?_, ?_, ?_⟩
  · rw [hp]
    exact Set.union_subset_union_right _ hts
  · rw [hp]
    exact Set.subset_union_left
  · rw [hp]
    exact (trimTip_retains_stem s tip h hh o hstem.le).trans Set.subset_union_right

#print axioms upperEnd_trimmed_profile

end Conj1.LetterA.Rectilinear
