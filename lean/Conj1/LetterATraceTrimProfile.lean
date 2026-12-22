import Conj1.LetterATraceClipping

/- -/

noncomputable section

namespace Conj1.LetterA.Forest.LeafTipZone

variable {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}

def trimRectangles (Z : LeafTipZone q I J) (h : ℝ) : List Rect :=
  Trace.clipAboveList q.rectangles I.axis (I.level + h) ++
    Trace.outsideWindowList q.rectangles Z.window

theorem trimRectangles_carrier (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4)
    (hcut : ∀ r ∈ q.rectangles, I.level + h ≠ r.hi I.axis)
    (hlo : ∀ r ∈ q.rectangles, ∀ j, Z.window.lo j ≠ r.lo j)
    (hhi : ∀ r ∈ q.rectangles, ∀ j, Z.window.hi j ≠ r.hi j) :
    profileSet (Z.trimRectangles h) = Z.trimCarrier h hh := by
  rw [trimRectangles, GlueGeom.profileSet_append,
    Trace.clipAboveList_carrier _ _ _ hcut,
    Trace.outsideWindowList_carrier _ _ hlo hhi, Z.trimCarrier_eq h hpos hh]
  rfl

theorem trimCarrier_connected_interior (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    IsConnected (interior (Z.trimCarrier h hh)) := by
  obtain ⟨e, he, _⟩ := Z.exists_trim_ambient h hpos hh
  have hs : e.symm '' q.carrier = Z.trimCarrier h hh := by
    rw [← he, Set.image_image]
    simp only [Function.comp_def, e.symm_apply_apply, Set.image_id']
  rw [← hs, ← e.symm.image_interior]
  exact q.connected_interior.image e.symm e.symm.continuous.continuousOn

theorem trimCarrier_regular (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    closure (interior (Z.trimCarrier h hh)) = Z.trimCarrier h hh := by
  obtain ⟨e, he, _⟩ := Z.exists_trim_ambient h hpos hh
  have hs : e.symm '' q.carrier = Z.trimCarrier h hh := by
    rw [← he, Set.image_image]
    simp only [Function.comp_def, e.symm_apply_apply, Set.image_id']
  rw [← hs, ← e.symm.image_interior, ← e.symm.image_closure]
  have hq : closure (interior q.carrier) = q.carrier := q.regular
  rw [hq]

def trimmedProfile (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4)
    (hcut : ∀ r ∈ q.rectangles, I.level + h ≠ r.hi I.axis)
    (hlo : ∀ r ∈ q.rectangles, ∀ j, Z.window.lo j ≠ r.lo j)
    (hhi : ∀ r ∈ q.rectangles, ∀ j, Z.window.hi j ≠ r.hi j) : Profile where
  rectangles := Z.trimRectangles h
  connected_interior := by
    rw [Z.trimRectangles_carrier h hpos hh hcut hlo hhi]
    exact Z.trimCarrier_connected_interior h hpos hh
  regular := by
    rw [Z.trimRectangles_carrier h hpos hh hcut hlo hhi]
    exact Z.trimCarrier_regular h hpos hh

theorem trimmedProfile_carrier (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4)
    (hcut : ∀ r ∈ q.rectangles, I.level + h ≠ r.hi I.axis)
    (hlo : ∀ r ∈ q.rectangles, ∀ j, Z.window.lo j ≠ r.lo j)
    (hhi : ∀ r ∈ q.rectangles, ∀ j, Z.window.hi j ≠ r.hi j) :
    (Z.trimmedProfile h hpos hh hcut hlo hhi).carrier = Z.trimCarrier h hh :=
  Z.trimRectangles_carrier h hpos hh hcut hlo hhi

theorem trimmedProfile_simple (Z : LeafTipZone q I J) (hsimple : IsSimpleProfile q)
    (h : ℝ) (hpos : 0 ≤ h) (hh : h < Z.depth / 4)
    (hcut : ∀ r ∈ q.rectangles, I.level + h ≠ r.hi I.axis)
    (hlo : ∀ r ∈ q.rectangles, ∀ j, Z.window.lo j ≠ r.lo j)
    (hhi : ∀ r ∈ q.rectangles, ∀ j, Z.window.hi j ≠ r.hi j) :
    IsSimpleProfile (Z.trimmedProfile h hpos hh hcut hlo hhi) := by
  obtain ⟨e, he, _⟩ := Z.exists_trim_ambient h hpos hh
  obtain ⟨hq⟩ := hsimple
  unfold IsSimpleProfile
  rw [Z.trimmedProfile_carrier]
  exact ⟨((e.image _).trans (Homeomorph.setCongr he)).trans hq⟩

#print axioms trimmedProfile
#print axioms trimmedProfile_simple

end Conj1.LetterA.Forest.LeafTipZone

end
