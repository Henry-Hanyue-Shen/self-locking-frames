import Mathlib
import Conj1.BlockTwoNormalCycleFamily

/- -/

namespace Conj1.BlockTwoNormalCycle.Motion

noncomputable section

/-- The finite Pi metric is the supremum metric. A pure vertical displacement
in an X projection therefore has distance exactly its absolute height. -/
theorem x_projected_dist (u : Point) (hy : u .y = 0) :
    dist (0 : PlanePoint) (Axis.x.project u) = |u .z| := by
  apply le_antisymm
  · apply (dist_pi_le_iff (abs_nonneg (u .z))).mpr
    intro j
    fin_cases j <;> simp [Axis.project, Axis.tangent, hy, Real.dist_eq]
  · have hd := dist_le_pi_dist (0 : PlanePoint) (Axis.x.project u) 1
    simpa [Axis.project, Axis.tangent, Real.dist_eq] using hd

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- The actual X profiles inherit the uniform envelope gap. -/
theorem XX_profile_gap (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x)
    (hj : (frame.rectangle j).normal = .x) (hij : i ≠ j) :
    ∀ a ∈ (Family.plate frame K c g i).profile.carrier,
      ∀ b ∈ (Family.plate frame K c g j).profile.carrier, g.rho ≤ dist a b := by
  intro a ha b hb
  rw [Family.plate_profile_X frame K c g hi] at ha
  rw [Family.plate_profile_X frame K c g hj] at hb
  exact g.clearance i j hij a (Family.xProfile_subset_D frame K c g i ha)
    b (Family.xProfile_subset_D frame K c g j hb)

/-- Horizontal normal motion is arbitrary. Only the vertical projected
displacement is compared with the common gap. -/
theorem XX_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x)
    (hj : (frame.rectangle j).normal = .x) (hij : i ≠ j)
    (u : Point) (hy : u .y = 0) (hz : |u .z| < g.rho) :
    ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j) u := by
  apply projected_motion_clear_of_gap (ρ := g.rho)
    (by simp only [Family.plate_normal, hi, hj])
    (XX_profile_gap frame K c g hi hj hij)
  rw [Family.plate_normal, hi, x_projected_dist u hy]
  exact hz

theorem XX_lift_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x)
    (hj : (frame.rectangle j).normal = .x) (hij : i ≠ j)
    (t : ℝ) (ht : 0 ≤ t) (ht12 : t ≤ 12 * g.h) :
    ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
      (Dir.posZ.displacement t) := by
  apply XX_clear frame K c g hi hj hij
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  · have htρ : t < g.rho := lt_of_le_of_lt ht12 g.lift_lt
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, abs_of_nonneg ht] using htρ

/-- All real tail parameters are safe, so there is no finite-tail restriction. -/
theorem XX_tail_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x)
    (hj : (frame.rectangle j).normal = .x) (hij : i ≠ j) (t : ℝ) :
    ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
      (Dir.posZ.displacement (12 * g.h) + Dir.posX.displacement t) := by
  have hh12 : 0 ≤ 12 * g.h := mul_nonneg (by norm_num) g.h_pos.le
  apply XX_clear frame K c g hi hj hij
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
      abs_of_nonneg hh12] using g.lift_lt

/-- An adapter from the actual Family plate to its complete Y height band. -/
theorem Y_profile_in_band (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {j : V}
    (hj : (frame.rectangle j).normal = .y) {p : PlanePoint}
    (hp : p ∈ (Family.plate frame K c g j).profile.carrier) :
    Coordinates.bandLo (Coordinates.index j) ≤ p 1 ∧
      p 1 ≤ Coordinates.bandHi (Coordinates.index j) := by
  rw [Family.plate_Y frame K c g hj] at hp
  exact YProfiles.carrier_in_band frame K c g.h g.h_pos g.h_small j hp

theorem YY_profiles_disjoint (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .y)
    (hj : (frame.rectangle j).normal = .y) (hij : i ≠ j) :
    Disjoint (Family.plate frame K c g i).profile.carrier
      (Family.plate frame K c g j).profile.carrier := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hindex : Coordinates.index i ≠ Coordinates.index j :=
    fun h => hij (Coordinates.index.injective h)
  have hne := Coordinates.bands_lift_apart hindex
    (Y_profile_in_band frame K c g hi hp)
    (Y_profile_in_band frame K c g hj hq)
    (t := 0) (by norm_num) (by norm_num)
  exact hne (by simp)

/-- Strict closed noncontact, including repeated Y support coordinates. -/
theorem YY_not_touching (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .y)
    (hj : (frame.rectangle j).normal = .y) (hij : i ≠ j) :
    ¬ Touching (Family.plate frame K c g i) (Family.plate frame K c g j) := by
  exact same_normal_not_touching (by simp only [Family.plate_normal, hi, hj])
    (YY_profiles_disjoint frame K c g hi hj hij)

/-- Every horizontal displacement is allowed; only the vertical component
must lie in the unit interval separating the complete Y bands. -/
theorem YY_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .y)
    (hj : (frame.rectangle j).normal = .y) (hij : i ≠ j)
    (u : Point) (hz₀ : 0 ≤ u .z) (hz₁ : u .z < 1) :
    ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j) u := by
  apply same_normal_clear (by simp only [Family.plate_normal, hi, hj])
  intro a ha b hb he
  have hindex : Coordinates.index i ≠ Coordinates.index j :=
    fun h => hij (Coordinates.index.injective h)
  have hne := Coordinates.bands_lift_apart hindex
    (Y_profile_in_band frame K c g hi ha)
    (Y_profile_in_band frame K c g hj hb) hz₀ hz₁
  apply hne
  have hz := congrArg (fun p : PlanePoint => p 1) he
  simpa [Family.plate_normal, hi, Axis.project, Axis.tangent] using hz

theorem YY_lift_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .y)
    (hj : (frame.rectangle j).normal = .y) (hij : i ≠ j)
    (t : ℝ) (ht : 0 ≤ t) (ht12 : t ≤ 12 * g.h) :
    ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
      (Dir.posZ.displacement t) := by
  apply YY_clear frame K c g hi hj hij
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht
  · have ht1 : t < 1 := by linarith [g.h_small]
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht1

/-- The actual rear-spine profiles remain separated for the whole left tail. -/
theorem YY_tail_clear (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .y)
    (hj : (frame.rectangle j).normal = .y) (hij : i ≠ j) (t : ℝ) :
    ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
      (Dir.posZ.displacement (12 * g.h) + Dir.negX.displacement t) := by
  apply YY_clear frame K c g hi hj hij
  · have hh12 : 0 ≤ 12 * g.h := mul_nonneg (by norm_num) g.h_pos.le
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hh12
  · have hh12 : 12 * g.h < 1 := by linarith [g.h_small]
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using hh12

/-- Ready-to-use same-normal half of the common extraction schedule. -/
theorem same_normal_schedule (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (g : Geometry.Data frame) {i j : V}
    (hi : (frame.rectangle i).normal = .x ∨ (frame.rectangle i).normal = .y)
    (hn : (frame.rectangle i).normal = (frame.rectangle j).normal) (hij : i ≠ j) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 12 * g.h →
      ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
        (Dir.posZ.displacement t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      ¬ Collision (Family.plate frame K c g i) (Family.plate frame K c g j)
        (Dir.posZ.displacement (12 * g.h) +
          (if (frame.rectangle i).normal = .x then Dir.posX else Dir.negX).displacement t)) := by
  rcases hi with hi | hi
  · have hj : (frame.rectangle j).normal = .x := hn.symm.trans hi
    constructor
    · exact fun t ht ht12 => XX_lift_clear frame K c g hi hj hij t ht ht12
    · intro t _
      simpa [hi] using XX_tail_clear frame K c g hi hj hij t
  · have hj : (frame.rectangle j).normal = .y := hn.symm.trans hi
    constructor
    · exact fun t ht ht12 => YY_lift_clear frame K c g hi hj hij t ht ht12
    · intro t _
      simpa [hi] using YY_tail_clear frame K c g hi hj hij t

#print axioms x_projected_dist
#print axioms XX_lift_clear
#print axioms XX_tail_clear
#print axioms YY_not_touching
#print axioms YY_lift_clear
#print axioms YY_tail_clear
#print axioms same_normal_schedule

end
end Conj1.BlockTwoNormalCycle.Motion
