import Mathlib
import Conj1.GadgetsIntervals
import Conj1.GlueGeomProfiles

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

theorem profileSet_perm {rs ss : List Rect} (hp : List.Perm rs ss) :
    profileSet rs = profileSet ss := by
  ext x
  constructor
  · rintro ⟨r, hr, hx⟩
    exact ⟨r, hp.mem_iff.mp hr, hx⟩
  · rintro ⟨r, hr, hx⟩
    exact ⟨r, hp.mem_iff.mpr hr, hx⟩

def RectOverlap (r s : Rect) : Prop :=
  ∀ j, max (r.lo j) (s.lo j) < min (r.hi j) (s.hi j)

theorem rectOverlap_interiors {r s : Rect} (h : RectOverlap r s) :
    (interior r.closed ∩ interior s.closed).Nonempty := by
  let x : PlanePoint := fun j =>
    (max (r.lo j) (s.lo j) + min (r.hi j) (s.hi j)) / 2
  have hm j : max (r.lo j) (s.lo j) < x j ∧
      x j < min (r.hi j) (s.hi j) := by
    dsimp [x]
    constructor <;> linarith [h j]
  refine ⟨x, ?_, ?_⟩
  · rw [GlueGeom.rect_interior_eq_pi]
    intro j _
    exact ⟨lt_of_le_of_lt (le_max_left _ _) (hm j).1,
      lt_of_lt_of_le (hm j).2 (min_le_left _ _)⟩
  · rw [GlueGeom.rect_interior_eq_pi]
    intro j _
    exact ⟨lt_of_le_of_lt (le_max_right _ _) (hm j).1,
      lt_of_lt_of_le (hm j).2 (min_le_right _ _)⟩

def appendRect (p : Profile) (r s : Rect) (hs : s ∈ p.rectangles)
    (hov : RectOverlap s r) : Profile :=
  GlueGeom.mergeProfiles p (GlueGeom.rectangleProfile r) (by
    obtain ⟨x, hxs, hxr⟩ := rectOverlap_interiors hov
    have hsub : s.closed ⊆ p.carrier := by
      intro y hy
      exact ⟨s, hs, hy⟩
    exact ⟨x, interior_mono hsub hxs, by simpa using hxr⟩)

@[simp] theorem appendRect_rectangles (p : Profile) (r s : Rect)
    (hs : s ∈ p.rectangles) (hov : RectOverlap s r) :
    (appendRect p r s hs hov).rectangles = p.rectangles ++ [r] := rfl

@[simp] theorem appendRect_carrier (p : Profile) (r s : Rect)
    (hs : s ∈ p.rectangles) (hov : RectOverlap s r) :
    (appendRect p r s hs hov).carrier = p.carrier ∪ r.closed := by
  simp only [appendRect, GlueGeom.mergeProfiles_carrier, GlueGeom.rectangleProfile_carrier]

def appendSeamRect (p : Profile) (r s bridge : Rect) (hs : s ∈ p.rectangles)
    (hleft : RectOverlap s bridge) (hright : RectOverlap bridge r)
    (hcontained : bridge.closed ⊆ s.closed ∪ r.closed) : Profile := by
  let q := appendRect p bridge s hs hleft
  have hb : bridge ∈ q.rectangles := by simp [q]
  let q' := appendRect q r bridge hb hright
  have he : q'.carrier = p.carrier ∪ r.closed := by
    simp only [q', q, appendRect_carrier]
    ext x
    constructor
    · rintro ((hp | hb') | hr)
      · exact Or.inl hp
      · rcases hcontained hb' with hs' | hr
        · exact Or.inl ⟨s, hs, hs'⟩
        · exact Or.inr hr
      · exact Or.inr hr
    · rintro (hp | hr)
      · exact Or.inl (Or.inl hp)
      · exact Or.inr hr
  have he' : profileSet (p.rectangles ++ [r]) = q'.carrier := by
    rw [GlueGeom.profileSet_append, he]
    congr 1
    ext x
    simp [profileSet]
  exact {
    rectangles := p.rectangles ++ [r]
    connected_interior := by rw [he']; exact q'.connected_interior
    regular := by rw [he']; exact q'.regular }

@[simp] theorem appendSeamRect_rectangles (p : Profile) (r s bridge : Rect)
    (hs : s ∈ p.rectangles) (hleft : RectOverlap s bridge) (hright : RectOverlap bridge r)
    (hcontained : bridge.closed ⊆ s.closed ∪ r.closed) :
    (appendSeamRect p r s bridge hs hleft hright hcontained).rectangles =
      p.rectangles ++ [r] := rfl

@[simp] theorem appendSeamRect_carrier (p : Profile) (r s bridge : Rect)
    (hs : s ∈ p.rectangles) (hleft : RectOverlap s bridge) (hright : RectOverlap bridge r)
    (hcontained : bridge.closed ⊆ s.closed ∪ r.closed) :
    (appendSeamRect p r s bridge hs hleft hright hcontained).carrier =
      p.carrier ∪ r.closed := by
  change profileSet (p.rectangles ++ [r]) = p.carrier ∪ r.closed
  rw [GlueGeom.profileSet_append]
  congr 1
  ext x
  simp [profileSet]

def relistProfile (p : Profile) (rs : List Rect) (he : profileSet rs = p.carrier) : Profile where
  rectangles := rs
  connected_interior := by rw [he]; exact p.connected_interior
  regular := by rw [he]; exact p.regular

def uv (x y : ℝ) : PlanePoint := ![x, y]

def rawRect (o₀ o₁ xl xu yl yu : ℝ) (hx : xl < xu) (hy : yl < yu) : Rect where
  lo := uv (o₀ + xl) (o₁ + yl)
  hi := uv (o₀ + xu) (o₁ + yu)
  positive := by
    intro j
    fin_cases j <;> simp [uv] <;> linarith

#print axioms rawRect

end Gadgets
end Conj1

