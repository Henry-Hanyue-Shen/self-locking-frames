import Conj1.LetterAContactBoundary

/-! Coordinate descriptions of the exact controlled contact intervals. -/
noncomputable section
namespace Conj1.LetterA.Forest

theorem ContactInterval.carrier_eq_image {I : ObstacleInterval} (J : ContactInterval I) :
    J.carrier = Trace.linePoint I.axis I.level '' Set.Icc J.lo J.hi := by
  apply Set.Subset.antisymm
  · rintro p ⟨hn, ht⟩
    refine ⟨p (Trace.other I.axis), ht, ?_⟩
    rw [← hn]
    exact Trace.linePoint_coordinates I.axis p
  · rintro p ⟨r, hr, rfl⟩
    exact ⟨Trace.linePoint_fixed _ _ _, by simpa using hr⟩

#print axioms ContactInterval.carrier_eq_image
end Conj1.LetterA.Forest
end
