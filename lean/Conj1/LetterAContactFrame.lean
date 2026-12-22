import Conj1.LetterAContactRegions

/-! Coordinate identities and the positive-area common-thickness contact
patch in an arbitrary ordered pair of different normal directions. -/
noncomputable section
namespace Conj1.LetterA

theorem project_traceIndex {a b : Axis} (hab : a ≠ b) (p : Point) :
    b.project p (Trace.traceIndex b a) = p a := by
  cases a <;> cases b <;> simp_all [Trace.traceIndex, Axis.project, Axis.tangent]

theorem project_other_traceIndex {a b : Axis} (hab : a ≠ b) (p : Point) :
    b.project p (Trace.other (Trace.traceIndex b a)) = p (Trace.remaining a b) := by
  cases a <;> cases b <;>
    simp_all [Trace.traceIndex, Trace.other, Trace.remaining, Axis.project, Axis.tangent]

theorem lift_project_foot (a : Axis) (t : ℝ) (p : Point) :
    planeLift a t (a.project p) = normalFoot a t p := by
  apply Trace.eq_of_plane_project_eq (b := a)
  · simp
  · simp

namespace BoxGuard

theorem foot_open (b : Box) (a : Axis) (s : ℝ) (hl : b.lo a = s) (hu : b.hi a = s)
    {ε : ℝ} (hε : 0 < ε) {p : Point} (hp : p ∈ opened b ε) :
    normalFoot a s p ∈ opened b ε := by
  intro d
  by_cases hda : d = a
  · subst d
    simp only [normalFoot_normal, hl, hu]
    constructor <;> linarith
  · simpa [normalFoot, hda] using hp d

theorem open_subset_closed (b : Box) (ε : ℝ) : opened b ε ⊆ closed b ε :=
  fun _ hp a => ⟨(hp a).1.le, (hp a).2.le⟩

theorem closed_subset_open (b : Box) {ε δ : ℝ} (h : ε < δ) : closed b ε ⊆ opened b δ := by
  intro p hp a
  constructor <;> linarith [(hp a).1, (hp a).2]

end BoxGuard

def contactFace {a b : Axis} (hab : a ≠ b) (s t l u h : ℝ)
    (hlu : l < u) (hh : 0 < h) : FacePatch a where
  box := {
    lo d := if d = a then s + h else if d = b then t - h else l
    hi d := if d = a then s + h else if d = b then t + h else u
    ordered d := by split_ifs <;> linarith }
  flat := by simp
  positive d hda := by simp only [if_neg hda]; split_ifs <;> linarith

theorem contactFace_first {a b : Axis} (hab : a ≠ b) (s t l u h : ℝ)
    (hlu : l < u) (hh : 0 < h) {p : Point}
    (hp : p ∈ (contactFace hab s t l u h hlu hh).box.closed) : p a = s + h := by
  have hx := hp a
  simp only [contactFace, if_pos rfl, ite_true] at hx
  exact le_antisymm hx.2 hx.1

theorem contactFace_second {a b : Axis} (hab : a ≠ b) (s t l u h : ℝ)
    (hlu : l < u) (hh : 0 < h) {p : Point}
    (hp : p ∈ (contactFace hab s t l u h hlu hh).box.closed) : t - h ≤ p b ∧ p b ≤ t + h := by
  simpa [contactFace, Ne.symm hab] using hp b

theorem contactFace_remaining {a b : Axis} (hab : a ≠ b) (s t l u h : ℝ)
    (hlu : l < u) (hh : 0 < h) {p : Point}
    (hp : p ∈ (contactFace hab s t l u h hlu hh).box.closed) :
    l ≤ p (Trace.remaining a b) ∧ p (Trace.remaining a b) ≤ u := by
  simpa [contactFace, Trace.remaining_ne_first hab, Trace.remaining_ne_second hab]
    using hp (Trace.remaining a b)

theorem contactFace_near_segment {a b : Axis} (hab : a ≠ b) (s t l u h : ℝ)
    (hlu : l < u) (hh : 0 < h) :
    (contactFace hab s t l u h hlu hh).box.closed ⊆
      BoxGuard.closed (Trace.sectionSegment hab s t l u hlu).box h := by
  intro p hp d
  have hd := hp d
  by_cases hda : d = a
  · subst d
    simp only [contactFace, if_pos rfl, ite_true] at hd
    change Trace.jointPoint a b s t l a - h ≤ p a ∧ p a ≤ Trace.jointPoint a b s t u a + h
    simp only [Trace.jointPoint_first]
    constructor <;> linarith [hd.1, hd.2]
  · by_cases hdb : d = b
    · subst d
      simpa [BoxGuard.closed, contactFace, Trace.sectionSegment, Trace.jointPoint, hda] using hd
    · simp only [contactFace, if_neg hda, if_neg hdb] at hd
      change Trace.jointPoint a b s t l d - h ≤ p d ∧ p d ≤ Trace.jointPoint a b s t u d + h
      simp only [Trace.jointPoint, if_neg hda, if_neg hdb]
      constructor <;> linarith [hd.1, hd.2]

#print axioms contactFace_near_segment
#print axioms project_traceIndex
#print axioms project_other_traceIndex
end Conj1.LetterA
end

