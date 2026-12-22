import Mathlib
import Conj1.GlueMotionB3Release

/-! Pointwise stage composition for the literal global paths. These helpers
are used only after the actual material classifiers prove the finite stages.
The actual cap's final slab release supplies the infinite tail automatically. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom

theorem x_path_of_stages {p q : Plate} {h : ℝ} (hh : 0 < h)
    (hfirst : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 12*h →
      ¬ Collision p q (Dir.posY.displacement τ))
    (htail : ∀ τ : ℝ, 0 ≤ τ →
      ¬ Collision p q (Dir.posY.displacement (12*h)+Dir.posX.displacement τ)) :
    ∀ u ∈ (xPath h hh).trace, ¬ Collision p q u := by
  apply path_safe
  · simpa using hfirst 0 le_rfl (by positivity)
  · change SegmentsSafe (fun u => ¬ Collision p q u) 0 [⟨.posY, 12*h, by positivity⟩]
    refine ⟨?_, trivial⟩
    intro τ ht htop
    simpa using hfirst τ ht htop
  · intro τ ht
    simpa [xPath, prefixEnd, AxisSegment.offset] using htail τ ht

theorem y_path_of_stages {p q : Plate} {Δ : ℝ} (hΔ : 0 < Δ)
    (hfirst : ∀ τ : ℝ, 0 ≤ τ → τ ≤ Δ →
      ¬ Collision p q (Dir.negX.displacement τ))
    (htail : ∀ τ : ℝ, 0 ≤ τ →
      ¬ Collision p q (Dir.negX.displacement Δ+Dir.posY.displacement τ)) :
    ∀ u ∈ (yPath Δ hΔ).trace, ¬ Collision p q u := by
  apply path_safe
  · simpa using hfirst 0 le_rfl hΔ.le
  · change SegmentsSafe (fun u => ¬ Collision p q u) 0 [⟨.negX, Δ, hΔ⟩]
    refine ⟨?_, trivial⟩
    intro τ ht htop
    simpa using hfirst τ ht htop
  · intro τ ht
    simpa [yPath, prefixEnd, AxisSegment.offset] using htail τ ht

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

theorem cap_X_path_of_first (R : t.RoutedCores) (z x : V)
    (hx : (frame.rectangle x).normal = .x)
    (hfirst : ∀ τ : ℝ, 0 ≤ τ → τ ≤ globalDelta frame →
      ¬ Collision (s.capPlate z) (R.originalPlate x) (Dir.negX.displacement τ)) :
    ∀ u ∈ (zPath s.h (globalDelta frame) (globalDelta frame) s.hpos
      (globalDelta_pos frame) (globalDelta_pos frame)).trace,
      ¬ Collision (s.capPlate z) (R.originalPlate x) u := by
  apply path_safe
  · simpa using hfirst 0 le_rfl (globalDelta_pos frame).le
  · change SegmentsSafe (fun u => ¬ Collision (s.capPlate z) (R.originalPlate x) u) 0
      [⟨.negX, globalDelta frame, globalDelta_pos frame⟩,
       ⟨.posZ, 5*s.h, mul_pos (by norm_num) s.hpos⟩, ⟨.negY, globalDelta frame, globalDelta_pos frame⟩]
    refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
    · intro τ ht htop
      simpa using hfirst τ ht htop
    · intro τ _ _
      apply actual_cap_X_released R z x hx
      simp [AxisSegment.offset, GlueMotion.xyz, Gadgets.xyz]
    · intro τ _ _
      apply actual_cap_X_released R z x hx
      simp [AxisSegment.offset, GlueMotion.xyz, Gadgets.xyz]
  · intro τ _
    apply actual_cap_X_released R z x hx
    simp [zPath, prefixEnd, AxisSegment.offset, GlueMotion.xyz, Gadgets.xyz]

theorem root_cap_X_path_of_first (R : t.RoutedCores) (z x : V)
    (hx : (frame.rectangle x).normal = .x)
    (hlift : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 5*s.h →
      ¬ Collision (s.capPlate z) (R.originalPlate x) (Dir.posZ.displacement τ))
    (hshift : ∀ τ : ℝ, 0 ≤ τ → τ ≤ globalDelta frame →
      ¬ Collision (s.capPlate z) (R.originalPlate x)
        (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement τ)) :
    ∀ u ∈ (rootZPath s.h (globalDelta frame) (globalDelta frame) s.hpos
      (globalDelta_pos frame) (globalDelta_pos frame)).trace,
      ¬ Collision (s.capPlate z) (R.originalPlate x) u := by
  apply path_safe
  · simpa using hlift 0 le_rfl (mul_nonneg (by norm_num) s.hpos.le)
  · change SegmentsSafe (fun u => ¬ Collision (s.capPlate z) (R.originalPlate x) u) 0
      [⟨.posZ, 5*s.h, mul_pos (by norm_num) s.hpos⟩,
       ⟨.negX, globalDelta frame, globalDelta_pos frame⟩,
       ⟨.negY, globalDelta frame, globalDelta_pos frame⟩]
    refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
    · intro τ ht htop
      simpa using hlift τ ht htop
    · intro τ ht htop
      simpa [AxisSegment.offset] using hshift τ ht htop
    · intro τ _ _
      apply actual_cap_X_released R z x hx
      simp [AxisSegment.offset, GlueMotion.xyz, Gadgets.xyz]
  · intro τ _
    apply actual_cap_X_released R z x hx
    simp [rootZPath, prefixEnd, AxisSegment.offset, GlueMotion.xyz, Gadgets.xyz]

theorem cap_Y_path_of_prefixes (R : t.RoutedCores) (z y : V)
    (hy : (frame.rectangle y).normal = .y)
    (hfirst : ∀ τ : ℝ, 0 ≤ τ → τ ≤ globalDelta frame →
      ¬ Collision (s.capPlate z) (R.originalPlate y) (Dir.negX.displacement τ))
    (hlift : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 5*s.h →
      ¬ Collision (s.capPlate z) (R.originalPlate y)
        (Dir.negX.displacement (globalDelta frame)+Dir.posZ.displacement τ))
    (hslide : ∀ τ : ℝ, 0 ≤ τ → τ ≤ globalDelta frame →
      ¬ Collision (s.capPlate z) (R.originalPlate y)
        (Dir.negX.displacement (globalDelta frame)+Dir.posZ.displacement (5*s.h)+
          Dir.negY.displacement τ)) :
    ∀ u ∈ (zPath s.h (globalDelta frame) (globalDelta frame) s.hpos
      (globalDelta_pos frame) (globalDelta_pos frame)).trace,
      ¬ Collision (s.capPlate z) (R.originalPlate y) u := by
  apply path_safe
  · simpa using hfirst 0 le_rfl (globalDelta_pos frame).le
  · change SegmentsSafe (fun u => ¬ Collision (s.capPlate z) (R.originalPlate y) u) 0
      [⟨.negX, globalDelta frame, globalDelta_pos frame⟩,
       ⟨.posZ, 5*s.h, mul_pos (by norm_num) s.hpos⟩, ⟨.negY, globalDelta frame, globalDelta_pos frame⟩]
    refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
    · intro τ ht htop
      simpa using hfirst τ ht htop
    · intro τ ht htop
      simpa [AxisSegment.offset] using hlift τ ht htop
    · intro τ ht htop
      simpa [AxisSegment.offset] using hslide τ ht htop
  · intro τ _
    apply actual_cap_Y_released R z y hy
    simp [zPath, prefixEnd, AxisSegment.offset, GlueMotion.xyz, Gadgets.xyz]

theorem root_cap_Y_path_of_prefixes (R : t.RoutedCores) (z y : V)
    (hy : (frame.rectangle y).normal = .y)
    (hlift : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 5*s.h →
      ¬ Collision (s.capPlate z) (R.originalPlate y) (Dir.posZ.displacement τ))
    (hshift : ∀ τ : ℝ, 0 ≤ τ → τ ≤ globalDelta frame →
      ¬ Collision (s.capPlate z) (R.originalPlate y)
        (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement τ))
    (hslide : ∀ τ : ℝ, 0 ≤ τ → τ ≤ globalDelta frame →
      ¬ Collision (s.capPlate z) (R.originalPlate y)
        (Dir.posZ.displacement (5*s.h)+Dir.negX.displacement (globalDelta frame)+
          Dir.negY.displacement τ)) :
    ∀ u ∈ (rootZPath s.h (globalDelta frame) (globalDelta frame) s.hpos
      (globalDelta_pos frame) (globalDelta_pos frame)).trace,
      ¬ Collision (s.capPlate z) (R.originalPlate y) u := by
  apply path_safe
  · simpa using hlift 0 le_rfl (mul_nonneg (by norm_num) s.hpos.le)
  · change SegmentsSafe (fun u => ¬ Collision (s.capPlate z) (R.originalPlate y) u) 0
      [⟨.posZ, 5*s.h, mul_pos (by norm_num) s.hpos⟩,
       ⟨.negX, globalDelta frame, globalDelta_pos frame⟩,
       ⟨.negY, globalDelta frame, globalDelta_pos frame⟩]
    refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
    · intro τ ht htop
      simpa using hlift τ ht htop
    · intro τ ht htop
      simpa [AxisSegment.offset] using hshift τ ht htop
    · intro τ ht htop
      simpa [AxisSegment.offset] using hslide τ ht htop
  · intro τ _
    apply actual_cap_Y_released R z y hy
    simp [rootZPath, prefixEnd, AxisSegment.offset, GlueMotion.xyz, Gadgets.xyz]

#print axioms x_path_of_stages
#print axioms y_path_of_stages
#print axioms cap_X_path_of_first
#print axioms root_cap_X_path_of_first
#print axioms cap_Y_path_of_prefixes
#print axioms root_cap_Y_path_of_prefixes

end
end GlueMotionB3
end Conj1
