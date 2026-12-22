import Conj1.LetterACombCap
import Conj1.LetterACollar
import Conj1.LetterACombSpineTopology

/-!
# Numerical leaf collars for the Z comb

Left teeth use their y interval and upper teeth use their x interval as the
selected collar band. Each selected band is strictly inside the core, and
is separated from every other tooth in that same coordinate. The statements
refer to the actual incidence rectangles, not to abstract contact data.
-/

noncomputable section

namespace Conj1.LetterA.GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

def zBand (_D : GraphCombData G color p) (v : V) : Fin 2 :=
  if color v = .x then 1 else 0

theorem z_tooth_band_inside (u v : V) (hu : color u = .z) (huv : G.Adj u v) :
    (D.core u).lo (D.zBand v) < (D.tooth u v huv).lo (D.zBand v) ∧
      (D.tooth u v huv).hi (D.zBand v) < (D.core u).hi (D.zBand v) := by
  have hb := p.support_bounds (D.support v).property
  cases hv : color v
  · have h : -10 * p.R < p.eta (D.support v).val - p.rho / 2 ∧
        p.eta (D.support v).val + p.rho / 2 < -2 * p.R := by
      dsimp [CombParameters.eta]
      constructor <;> linarith [p.radius, p.width_le]
    simpa [zBand, core, tooth, hu, hv, CombParameters.zCore,
      CombParameters.zXZ, combRect] using h
  · have h : 2 * p.R < p.xi (D.support v).val - p.rho / 2 ∧
        p.xi (D.support v).val + p.rho / 2 < 10 * p.R := by
      dsimp [CombParameters.xi]
      constructor <;> linarith [p.radius, p.width_le]
    simpa [zBand, core, tooth, hu, hv, CombParameters.zCore,
      CombParameters.zYZ, combRect] using h
  · exact (D.proper u v huv (hu.trans hv.symm)).elim

/-- In the selected coordinate of the first leaf, the entire second leaf
is strictly on one side of its band. This also handles different sides of
the Z core, rather than assuming that all leaves are parallel. -/
theorem z_tooth_band_separated (hsep : D.CapSupportSeparation)
    (u v w : V) (hu : color u = .z) (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) :
    (D.tooth u v huv).hi (D.zBand v) < (D.tooth u w huw).lo (D.zBand v) ∨
      (D.tooth u w huw).hi (D.zBand v) < (D.tooth u v huv).lo (D.zBand v) := by
  have hvB := p.support_bounds (D.support v).property
  have hwB := p.support_bounds (D.support w).property
  cases hv : color v
  · cases hw : color w
    · have hgap := hsep v w hvw (hv.trans hw.symm)
      rcases le_total (D.support v).val (D.support w).val with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hgap
        have h : p.eta (D.support v).val + p.rho / 2 <
            p.eta (D.support w).val - p.rho / 2 := by
          dsimp [CombParameters.eta]
          linarith [p.width_pos]
        left
        simpa [zBand, tooth, hu, hv, hw, CombParameters.zXZ, combRect] using h
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
        have h : p.eta (D.support w).val + p.rho / 2 <
            p.eta (D.support v).val - p.rho / 2 := by
          dsimp [CombParameters.eta]
          linarith [p.width_pos]
        right
        simpa [zBand, tooth, hu, hv, hw, CombParameters.zXZ, combRect] using h
    · have h : p.eta (D.support v).val + p.rho / 2 < -2 * p.R - p.rho := by
        dsimp [CombParameters.eta]
        linarith [p.radius, p.width_le]
      left
      simpa [zBand, tooth, hu, hv, hw, CombParameters.zXZ, CombParameters.zYZ,
        combRect] using h
    · exact (D.proper u w huw (hu.trans hw.symm)).elim
  · cases hw : color w
    · have h : 2 * p.R + p.rho < p.xi (D.support v).val - p.rho / 2 := by
        dsimp [CombParameters.xi]
        linarith [p.radius, p.width_le]
      right
      simpa [zBand, tooth, hu, hv, hw, CombParameters.zXZ, CombParameters.zYZ,
        combRect] using h
    · have hgap := hsep v w hvw (hv.trans hw.symm)
      rcases le_total (D.support v).val (D.support w).val with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hgap
        have h : p.xi (D.support v).val + p.rho / 2 <
            p.xi (D.support w).val - p.rho / 2 := by
          dsimp [CombParameters.xi]
          linarith [p.width_pos]
        left
        simpa [zBand, tooth, hu, hv, hw, CombParameters.zYZ, combRect] using h
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap
        have h : p.xi (D.support w).val + p.rho / 2 <
            p.xi (D.support v).val - p.rho / 2 := by
          dsimp [CombParameters.xi]
          linarith [p.width_pos]
        right
        simpa [zBand, tooth, hu, hv, hw, CombParameters.zYZ, combRect] using h
    · exact (D.proper u w huw (hu.trans hw.symm)).elim
  · exact (D.proper u v huv (hu.trans hv.symm)).elim

theorem z_tooth_strip_disjoint (hsep : D.CapSupportSeparation)
    (u v w : V) (hu : color u = .z) (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) :
    Disjoint
      (Leaf.intervalReplace (D.core u) (D.zBand v)
        ((D.tooth u v huv).lo (D.zBand v)) ((D.tooth u v huv).hi (D.zBand v))
        ((D.tooth u v huv).positive (D.zBand v))).closed
      (D.tooth u w huw).closed := by
  rcases D.z_tooth_band_separated hsep u v w hu huv huw hvw with hh | hh
  · exact Leaf.strip_disjoint_of_high _ _ _ _ _ _ hh
  · exact Leaf.strip_disjoint_of_low _ _ _ _ _ _ hh

theorem z_teeth_disjoint (hsep : D.CapSupportSeparation)
    (u v w : V) (hu : color u = .z) (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) : Disjoint (D.tooth u v huv).closed (D.tooth u w huw).closed := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hvx := hx (D.zBand v)
  have hwx := hy (D.zBand v)
  rcases D.z_tooth_band_separated hsep u v w hu huv huw hvw with hh | hh
  · linarith [hvx.2, hwx.1]
  · linarith [hwx.2, hvx.1]

/-- Trimming changes only the other coordinate, so the collar band itself
is exactly the same before and after positive-thickness trimming. -/
theorem z_thickTooth_band (u v : V) (hu : color u = .z) (huv : G.Adj u v) :
    (D.thickTooth u v huv).lo (D.zBand v) = (D.tooth u v huv).lo (D.zBand v) ∧
      (D.thickTooth u v huv).hi (D.zBand v) = (D.tooth u v huv).hi (D.zBand v) := by
  cases hv : color v
  · simp [zBand, thickTooth, tooth, hu, hv, CombParameters.zXZThick,
      CombParameters.zXZ, combRect]
  · simp [zBand, thickTooth, tooth, hu, hv, CombParameters.zYZThick,
      CombParameters.zYZ, combRect]
  · exact (D.proper u v huv (hu.trans hv.symm)).elim

theorem z_thickTooth_band_inside (u v : V) (hu : color u = .z) (huv : G.Adj u v) :
    (D.core u).lo (D.zBand v) < (D.thickTooth u v huv).lo (D.zBand v) ∧
      (D.thickTooth u v huv).hi (D.zBand v) < (D.core u).hi (D.zBand v) := by
  rw [(D.z_thickTooth_band u v hu huv).1, (D.z_thickTooth_band u v hu huv).2]
  exact D.z_tooth_band_inside u v hu huv

theorem z_thickTooth_strip_disjoint (hsep : D.CapSupportSeparation)
    (u v w : V) (hu : color u = .z) (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) :
    Disjoint
      (Leaf.intervalReplace (D.core u) (D.zBand v)
        ((D.thickTooth u v huv).lo (D.zBand v))
        ((D.thickTooth u v huv).hi (D.zBand v))
        ((D.thickTooth u v huv).positive (D.zBand v))).closed
      (D.thickTooth u w huw).closed := by
  have he := D.z_thickTooth_band u v hu huv
  have hd := (D.z_tooth_strip_disjoint hsep u v w hu huv huw hvw).mono_right
    (D.thickTooth_subset_tooth u w huw)
  simpa only [he.1, he.2] using hd

theorem z_thickTeeth_disjoint (hsep : D.CapSupportSeparation)
    (u v w : V) (hu : color u = .z) (huv : G.Adj u v) (huw : G.Adj u w)
    (hvw : v ≠ w) :
    Disjoint (D.thickTooth u v huv).closed (D.thickTooth u w huw).closed :=
  (D.z_teeth_disjoint hsep u v w hu huv huw hvw).mono
    (D.thickTooth_subset_tooth u v huv) (D.thickTooth_subset_tooth u w huw)

#print axioms z_tooth_band_inside
#print axioms z_tooth_strip_disjoint
#print axioms z_teeth_disjoint
#print axioms z_thickTooth_band_inside
#print axioms z_thickTooth_strip_disjoint
#print axioms z_thickTeeth_disjoint

end Conj1.LetterA.GraphCombData

end
