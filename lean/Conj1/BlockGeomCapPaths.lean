import Mathlib
import Conj1.BlockGeomCapAssembly
import Conj1.BlockGeomStretch
import Conj1.GlueGeomMaterial

/-!
# Complete cap-versus-cap sweeps for the actual graph-indexed material

The complete first negative-x segment and every subsequent z displacement
are checked against every remaining cap. No relation between cap depth and
the st order, and no distinctness of z supports, is used.
-/

namespace Conj1
namespace BlockGeom

theorem macroCapEnvelope_gap {N k l : ℕ} {aMin aMax bMin bMax : ℝ}
    {ha : aMin ≤ aMax} {hb : bMin ≤ bMax} (hkl : k < l) :
    (macroCapEnvelope N k aMin aMax bMin bMax ha hb).u + macroWidth N < aMin-2 ∧
    (macroCapEnvelope N l aMin aMax bMin bMax ha hb).u + macroWidth N < aMin-2 ∧
    (macroCapEnvelope N l aMin aMax bMin bMax ha hb).u + macroWidth N + 1 ≤
      (macroCapEnvelope N k aMin aMax bMin bMax ha hb).u ∧
    (macroCapEnvelope N l aMin aMax bMin bMax ha hb).v + macroWidth N <
      (macroCapEnvelope N k aMin aMax bMin bMax ha hb).v := by
  have hleftk := capOrigin_far_left (base := aMin) (macroWidth_pos N)
    (show (0 : ℝ) ≤ (k : ℝ) by positivity)
  have hleftl := capOrigin_far_left (base := aMin) (macroWidth_pos N)
    (show (0 : ℝ) ≤ (l : ℝ) by positivity)
  have hkl' : (k : ℝ)+1 ≤ l := by exact_mod_cast (Nat.add_one_le_iff.mpr hkl)
  have hw : (100 : ℝ) ≤ macroWidth N := by
    unfold macroWidth
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hmul := mul_le_mul_of_nonneg_left hkl' (macroWidth_pos N).le
  refine ⟨by exact lt_trans hleftk (by linarith),
    by exact lt_trans hleftl (by linarith), ?_, ?_⟩
  · change capOrigin aMin (macroWidth N) l + macroWidth N + 1 ≤
      capOrigin aMin (macroWidth N) k
    unfold capOrigin
    nlinarith
  · exact capOrigin_diagonal_gap (macroWidth_pos N) hkl'

theorem macroCapEnvelope_sweep {N k l : ℕ} {aMin aMax bMin bMax lam delta t : ℝ}
    {ha : aMin ≤ aMax} {hb : bMin ≤ bMax} (hkl : k ≠ l)
    (hlam : 0 < lam) (hdelta : delta < 1) (ht : 0 ≤ t) (htop : t ≤ lam*delta) :
    Disjoint
      ((fun p => slide2 t (stretch2 (aMin-2) lam p)) ''
        (macroCapEnvelope N k aMin aMax bMin bMax ha hb).fibreSet)
      (stretch2 (aMin-2) lam ''
        (macroCapEnvelope N l aMin aMax bMin bMax ha hb).fibreSet) := by
  rcases lt_or_gt_of_ne hkl with hkl | hlk
  · obtain ⟨hk, hl, hx, hy⟩ := macroCapEnvelope_gap (N := N)
      (aMin := aMin) (aMax := aMax) (bMin := bMin) (bMax := bMax)
      (ha := ha) (hb := hb) hkl
    exact CapEnvelope.stretched_slide_disjoint hlam (by norm_num) hdelta ht htop hk hl hx hy
  · obtain ⟨hl, hk, hx, hy⟩ := macroCapEnvelope_gap (N := N)
      (aMin := aMin) (aMax := aMax) (bMin := bMin) (bMax := bMax)
      (ha := ha) (hb := hb) hlk
    exact CapEnvelope.stretched_slide_disjoint_rev hlam (by norm_num) hdelta ht htop hl hk hx hy

/-- A direct bridge from actual three-dimensional closed material to the
stretched envelope comparison. The z component of u is unrestricted. -/
theorem stretched_caps_noCollision_of_envelopes (p q : Plate) (e f : CapEnvelope)
    (hpz : p.normal = .z) (hqz : q.normal = .z)
    (hp : p.profile.carrier ⊆ e.carrier) (hq : q.profile.carrier ⊆ f.carrier)
    (L lam t : ℝ) (hlam : 0 < lam) (u : Point)
    (hux : u .x = -t) (huy : u .y = 0)
    (hsep : Disjoint ((fun v => slide2 t (stretch2 L lam v)) '' e.fibreSet)
      (stretch2 L lam '' f.fibreSet)) :
    ¬ Collision (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) u := by
  have hpreg : InStretchRegion L p := by simp [InStretchRegion, hpz]
  have hqreg : InStretchRegion L q := by simp [InStretchRegion, hqz]
  intro hc
  obtain ⟨w, hwP, hwQ⟩ := GlueGeom.collision_gives_solid_intersection hc
  rw [stretchPlate_solid L lam hlam p hpreg] at hwP
  rw [stretchPlate_solid L lam hlam q hqreg] at hwQ
  obtain ⟨x, hx, hxe⟩ := hwP
  obtain ⟨y, hy, hye⟩ := hwQ
  have hxproj := ((GlueGeom.mem_solid_iff p x).mp hx).2.2
  have hyproj := ((GlueGeom.mem_solid_iff q y).mp hy).2.2
  have hxenv : (x .x, x .y) ∈ e.fibreSet := by
    apply hp
    have he : p.normal.project x = ![x .x, x .y] := by
      rw [hpz]
      funext j
      fin_cases j <;> rfl
    rwa [he] at hxproj
  have hyenv : (y .x, y .y) ∈ f.fibreSet := by
    apply hq
    have he : q.normal.project y = ![y .x, y .y] := by
      rw [hqz]
      funext j
      fin_cases j <;> rfl
    rwa [he] at hyproj
  have hximage : (w .x, w .y) ∈
      ((fun v => slide2 t (stretch2 L lam v)) '' e.fibreSet) := by
    refine ⟨(x .x, x .y), hxenv, ?_⟩
    have hxx := congrFun hxe Axis.x
    have hxy := congrFun hxe Axis.y
    simp only [Pi.sub_apply, xStretch_apply_x, xStretch_apply_y, hux, huy,
      sub_neg_eq_add, sub_zero] at hxx hxy
    apply Prod.ext
    · change leftStretch L lam (x .x)-t = w .x
      linarith
    · exact hxy
  have hyimage : (w .x, w .y) ∈ stretch2 L lam '' f.fibreSet := by
    refine ⟨(y .x, y .y), hyenv, ?_⟩
    apply Prod.ext
    · exact congrFun hye Axis.x
    · exact congrFun hye Axis.y
  exact Set.disjoint_left.mp hsep hximage hyimage

section ActualCaps

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Actual ordinary and key caps from the input graph. Every permanent core,
arm and local tooth is covered by the proved material-containment theorem. -/
theorem CapAssembly.Setup.cap_sweep_safe (s : CapAssembly.Setup frame) {z w : V}
    (hzw : z ≠ w) (lam t : ℝ) (hlam : 0 < lam)
    (ht : 0 ≤ t) (htop : t ≤ lam*(12*s.h)) (u : Point)
    (hux : u .x = -t) (huy : u .y = 0) :
    ¬ Collision
      (stretchPlate (s.axisMin .x-2) lam hlam (s.plate z))
      (stretchPlate (s.axisMin .x-2) lam hlam (s.plate w)) u := by
  apply stretched_caps_noCollision_of_envelopes (s.plate z) (s.plate w)
    (macroCapEnvelope (Fintype.card V) (s.index z).val
      (s.axisMin .x) (s.axisMax .x) (s.axisMin .y) (s.axisMax .y)
      (s.min_le_max .x) (s.min_le_max .y))
    (macroCapEnvelope (Fintype.card V) (s.index w).val
      (s.axisMin .x) (s.axisMax .x) (s.axisMin .y) (s.axisMax .y)
      (s.min_le_max .x) (s.min_le_max .y))
    rfl rfl (s.profile_in_macroEnvelope z) (s.profile_in_macroEnvelope w)
    _ _ _ hlam u hux huy
  apply macroCapEnvelope_sweep (delta := 12*s.h)
  · intro he
    exact hzw (s.index.injective (Fin.ext he))
  · exact hlam
  · linarith [s.hsmall]
  · exact ht
  · exact htop

#print axioms macroCapEnvelope_sweep
#print axioms stretched_caps_noCollision_of_envelopes
#print axioms CapAssembly.Setup.cap_sweep_safe

end ActualCaps

end BlockGeom
end Conj1
