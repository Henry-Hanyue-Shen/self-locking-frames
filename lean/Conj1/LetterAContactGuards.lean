import Conj1.LetterATerminals

/-! Entire distinct contact segments are disjoint, including their endpoints.
This supplies the separation needed for compatible tip edits. -/
noncomputable section
namespace Conj1.LetterA.ZeroRepresentation
variable {V : Type*} {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  (r : ZeroRepresentation G χ s)

def edgeContact (e : OrderedEdge G χ) : Set Point :=
  polygonSet (χ e.val.1) (s e.val.1) (r.profile e.val.1) ∩
    polygonSet (χ e.val.2) (s e.val.2) (r.profile e.val.2)

theorem edgeContact_compact (e : OrderedEdge G χ) : IsCompact (r.edgeContact e) :=
  (polygonSet_compact _ _ _).inter_right (polygonSet_compact _ _ _).isClosed

theorem edgeContact_third (e : OrderedEdge G χ) (v : V)
    (hv1 : v ≠ e.val.1) (hv2 : v ≠ e.val.2) :
    Disjoint (r.edgeContact e) (polygonSet (χ v) (s v) (r.profile v)) := by
  apply Set.disjoint_left.mpr
  intro p hp hv
  have he := r.no_triple e.val.1 e.val.2 v e.property.1.ne hv1.symm hv2.symm
  have hh : p ∈ polygonSet (χ e.val.1) (s e.val.1) (r.profile e.val.1) ∩
      polygonSet (χ e.val.2) (s e.val.2) (r.profile e.val.2) ∩
      polygonSet (χ v) (s v) (r.profile v) := ⟨hp, hv⟩
  rw [he] at hh
  exact hh

theorem edgeContact_pairwise (e f : OrderedEdge G χ) (hef : e ≠ f) :
    Disjoint (r.edgeContact e) (r.edgeContact f) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hfirst : f.val.1 = e.val.1 ∨ f.val.1 = e.val.2 := by
    by_contra hn
    push_neg at hn
    exact Set.disjoint_left.mp (r.edgeContact_third e f.val.1 hn.1 hn.2) hp hq.1
  have hsecond : f.val.2 = e.val.1 ∨ f.val.2 = e.val.2 := by
    by_contra hn
    push_neg at hn
    exact Set.disjoint_left.mp (r.edgeContact_third e f.val.2 hn.1 hn.2) hp hq.2
  rcases hfirst with hf | hf <;> rcases hsecond with hs | hs
  · exact f.property.1.ne (hf.trans hs.symm)
  · exact hef (Subtype.ext (Prod.ext hf.symm hs.symm))
  · have heo := e.property.2
    have hfo := f.property.2
    rw [hf, hs] at hfo
    exact (not_lt_of_gt heo) hfo
  · exact f.property.1.ne (hf.trans hs.symm)

theorem edgeContact_box (e : OrderedEdge G χ) :
    ∃ b : ContactSegment (χ e.val.1) (χ e.val.2), r.edgeContact e = b.box.closed := by
  obtain ⟨b, hb, _, _⟩ := r.edge e.val.1 e.val.2 e.property.1 e.property.2
  exact ⟨b, hb⟩

#print axioms edgeContact_pairwise
#print axioms edgeContact_third
end Conj1.LetterA.ZeroRepresentation
end
