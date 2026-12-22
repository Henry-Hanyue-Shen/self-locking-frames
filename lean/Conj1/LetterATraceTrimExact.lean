import Conj1.LetterATraceBoxClipping
import Conj1.LetterATraceTrimProfile

/-! Endpoint-independent exact shortening profiles. Every cut coordinate is
allowed, including coordinates coincident with old rectangle endpoints. -/

noncomputable section

namespace Conj1.LetterA.Forest.LeafTipZone

variable {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}

def trimBoxes (Z : LeafTipZone q I J) (h : ℝ) : List Detour.ClosedBox :=
  Trace.clipAboveBoxList q.rectangles I.axis (I.level + h) ++
    Trace.outsideWindowBoxes q.rectangles Z.window

theorem trimBoxes_carrier (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    Trace.boxListSet (Z.trimBoxes h) = Z.trimCarrier h hh := by
  rw [trimBoxes, Trace.boxListSet_append, Trace.clipAboveBoxList_carrier,
    Trace.outsideWindowBoxes_carrier, Z.trimCarrier_eq h hpos hh]
  rfl

def trimBoxFamily (Z : LeafTipZone q I J) (h : ℝ) :
    Fin (Z.trimBoxes h).length → Detour.ClosedBox := (Z.trimBoxes h).get

theorem trimBoxFamily_carrier (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    Trace.closedBoxUnion (Z.trimBoxFamily h) = Z.trimCarrier h hh :=
  (Trace.boxListSet_eq_union (Z.trimBoxes h)).symm.trans (Z.trimBoxes_carrier h hpos hh)

def exactTrimmedProfile (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) : Profile :=
  Trace.closedBoxesProfile (Z.trimBoxFamily h)
    (by rw [Z.trimBoxFamily_carrier h hpos hh]; exact Z.trimCarrier_connected_interior h hpos hh)
    (by rw [Z.trimBoxFamily_carrier h hpos hh]; exact Z.trimCarrier_regular h hpos hh)

theorem exactTrimmedProfile_carrier (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    (Z.exactTrimmedProfile h hpos hh).carrier = Z.trimCarrier h hh :=
  (Trace.closedBoxesProfile_carrier _ _ _).trans (Z.trimBoxFamily_carrier h hpos hh)

theorem exactTrimmedProfile_simple (Z : LeafTipZone q I J) (hsimple : IsSimpleProfile q)
    (h : ℝ) (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    IsSimpleProfile (Z.exactTrimmedProfile h hpos hh) := by
  obtain ⟨e, he, _⟩ := Z.exists_trim_ambient h hpos hh
  obtain ⟨hq⟩ := hsimple
  unfold IsSimpleProfile
  rw [Z.exactTrimmedProfile_carrier]
  exact ⟨((e.image _).trans (Homeomorph.setCongr he)).trans hq⟩

theorem exactTrimmedProfile_subset (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) :
    (Z.exactTrimmedProfile h hpos hh).carrier ⊆ q.carrier := by
  rw [Z.exactTrimmedProfile_carrier]
  exact Z.trimCarrier_subset h hpos hh

theorem exactTrimmedProfile_unchanged (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) {p : PlanePoint}
    (hp : p ∉ interior Z.window.closed) :
    p ∈ (Z.exactTrimmedProfile h hpos hh).carrier ↔ p ∈ q.carrier := by
  rw [Z.exactTrimmedProfile_carrier]
  exact Z.trimCarrier_unchanged_outside h hpos hh hp

theorem exactTrimmedProfile_local (Z : LeafTipZone q I J) (h : ℝ)
    (hpos : 0 ≤ h) (hh : h < Z.depth / 4) (p : PlanePoint)
    (hn : |p I.axis - I.level| < Z.depth / 2)
    (hlo : J.lo - Z.margin / 2 < p (Trace.other I.axis))
    (hhi : p (Trace.other I.axis) < J.hi + Z.margin / 2) :
    p ∈ (Z.exactTrimmedProfile h hpos hh).carrier ↔ I.level + h ≤ p I.axis ∧
      J.lo ≤ p (Trace.other I.axis) ∧ p (Trace.other I.axis) ≤ J.hi := by
  rw [Z.exactTrimmedProfile_carrier]
  exact Z.trimCarrier_local_picture h hpos hh p hn hlo hhi

#print axioms exactTrimmedProfile
#print axioms exactTrimmedProfile_simple
#print axioms exactTrimmedProfile_local

end Conj1.LetterA.Forest.LeafTipZone

end
