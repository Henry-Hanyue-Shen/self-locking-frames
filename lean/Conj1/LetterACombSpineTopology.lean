import Conj1.LetterACombCap
import Conj1.LetterACollar

/- -/

noncomputable section

namespace Conj1.LetterA

namespace CombParameters

theorem height_band_inside (p : CombParameters) (e : Fin p.q) :
    p.bottom < p.height e - p.rho ∧ p.height e + p.rho < p.R + p.rho := by
  have he : (e.val : ℝ) < p.q := by exact_mod_cast e.isLt
  have he0 : (0 : ℝ) ≤ e.val := by positivity
  dsimp [bottom, height]
  constructor <;> linarith [p.radius, p.width_le]

theorem support_band_inside (p : CombParameters) (c : ℝ) (hc : |c| < p.R) :
    p.bottom < c - p.rho ∧ c + p.rho < p.R + p.rho := by
  have hb := p.support_bounds hc
  have hq : (0 : ℝ) ≤ p.q := by positivity
  dsimp [bottom]
  constructor <;> linarith [p.radius, p.width_le]

theorem height_bands_separated (p : CombParameters) (e f : Fin p.q) (hef : e ≠ f) :
    p.height e + p.rho < p.height f - p.rho ∨
      p.height f + p.rho < p.height e - p.rho := by
  have hne : e.val ≠ f.val := fun h => hef (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    have hgap : (e.val : ℝ) + 1 ≤ f.val := by exact_mod_cast Nat.succ_le_of_lt hlt
    dsimp [height]
    linarith [p.width_le]
  · left
    have hgap : (f.val : ℝ) + 1 ≤ e.val := by exact_mod_cast Nat.succ_le_of_lt hgt
    dsimp [height]
    linarith [p.width_le]

theorem height_support_bands_separated (p : CombParameters) (e : Fin p.q)
    (c : ℝ) (hc : |c| < p.R) : p.height e + p.rho < c - p.rho := by
  have hc' := p.support_bounds hc
  have he : (0 : ℝ) ≤ e.val := by positivity
  dsimp [height]
  linarith [p.radius, p.width_le]

theorem support_bands_separated (p : CombParameters) (a b : ℝ)
    (hgap : 2 * p.rho < |a - b|) :
    a + p.rho < b - p.rho ∨ b + p.rho < a - p.rho := by
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hgap
    left
    linarith
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hgap
    right
    linarith

end CombParameters

namespace GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

/-- Tip trimming only removes material, in all six ordered colour cases. -/
theorem thickTooth_subset_tooth (u v : V) (huv : G.Adj u v) :
    (D.thickTooth u v huv).closed ⊆ (D.tooth u v huv).closed := by
  have hlo : ∀ j, (D.tooth u v huv).lo j ≤ (D.thickTooth u v huv).lo j := by
    intro j
    cases hu : color u <;> cases hv : color v <;> fin_cases j <;>
      simp [tooth, thickTooth, hu, hv, CombParameters.xXY, CombParameters.xXZ,
        CombParameters.yXY, CombParameters.yXYThick, CombParameters.yYZ,
        CombParameters.zXZ, CombParameters.zXZThick, CombParameters.zYZ,
        CombParameters.zYZThick, combRect] <;> linarith [p.halfThickness_pos]
  have hhi : ∀ j, (D.thickTooth u v huv).hi j ≤ (D.tooth u v huv).hi j := by
    intro j
    cases hu : color u <;> cases hv : color v <;> fin_cases j <;>
      simp [tooth, thickTooth, hu, hv, CombParameters.xXY, CombParameters.xXZ,
        CombParameters.yXY, CombParameters.yXYThick, CombParameters.yYZ,
        CombParameters.zXZ, CombParameters.zXZThick, CombParameters.zYZ,
        CombParameters.zYZThick, combRect] <;> linarith [p.halfThickness_pos]
  intro w hw j
  exact ⟨(hlo j).trans (hw j).1, (hw j).2.trans (hhi j)⟩

theorem spine_core_band (u : V) (hu : color u = .x ∨ color u = .y) :
    (D.core u).lo 1 = p.bottom ∧ (D.core u).hi 1 = p.R + p.rho := by
  rcases hu with hu | hu <;>
    simp [core, hu, CombParameters.xCore, CombParameters.yCore, combRect]

theorem spine_thickTooth_band (u v : V) (huv : G.Adj u v)
    (hu : color u = .x ∨ color u = .y) :
    (D.thickTooth u v huv).lo 1 = (D.tooth u v huv).lo 1 ∧
      (D.thickTooth u v huv).hi 1 = (D.tooth u v huv).hi 1 := by
  rcases hu with hu | hu <;> cases hv : color v <;>
    simp [tooth, thickTooth, hu, hv, CombParameters.xXY, CombParameters.xXZ,
      CombParameters.yXY, CombParameters.yXYThick, CombParameters.yYZ, combRect]

theorem spine_tooth_band_inside (u v : V) (huv : G.Adj u v)
    (hu : color u = .x ∨ color u = .y) :
    (D.core u).lo 1 < (D.tooth u v huv).lo 1 ∧
      (D.tooth u v huv).hi 1 < (D.core u).hi 1 := by
  obtain ⟨hlo, hhi⟩ := D.spine_core_band u hu
  rw [hlo, hhi]
  rcases hu with hu | hu
  · cases hv : color v
    · exact (D.proper u v huv (hu.trans hv.symm)).elim
    · simpa [tooth, hu, hv, CombParameters.xXY, combRect] using
        p.height_band_inside (D.index ⟨(u, v), huv, hu, hv⟩)
    · simpa [tooth, hu, hv, CombParameters.xXZ, combRect] using
        p.support_band_inside (D.support v).val (D.support v).property
  · cases hv : color v
    · have hh := p.height_band_inside (D.index ⟨(v, u), huv.symm, hv, hu⟩)
      simp [tooth, hu, hv, CombParameters.yXY, combRect]
      constructor <;> linarith [p.width_pos, hh.1, hh.2]
    · exact (D.proper u v huv (hu.trans hv.symm)).elim
    · simpa [tooth, hu, hv, CombParameters.yYZ, combRect] using
        p.support_band_inside (D.support v).val (D.support v).property

theorem x_tooth_bands_separated (hsep : D.CapSupportSeparation)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w)
    (hu : color u = .x) (hvw : v ≠ w) :
    (D.tooth u v huv).hi 1 < (D.tooth u w huw).lo 1 ∨
      (D.tooth u w huw).hi 1 < (D.tooth u v huv).lo 1 := by
  cases hv : color v
  · exact (D.proper u v huv (hu.trans hv.symm)).elim
  · cases hw : color w
    · exact (D.proper u w huw (hu.trans hw.symm)).elim
    · have he : D.index ⟨(u, v), huv, hu, hv⟩ ≠ D.index ⟨(u, w), huw, hu, hw⟩ := by
        intro he
        exact hvw (congrArg (fun e : XYEdge G color => e.val.2) (D.index_injective he))
      simpa [tooth, hu, hv, hw, CombParameters.xXY, combRect] using
        p.height_bands_separated _ _ he
    · left
      simpa [tooth, hu, hv, hw, CombParameters.xXY, CombParameters.xXZ, combRect] using
        p.height_support_bands_separated (D.index ⟨(u, v), huv, hu, hv⟩)
          (D.support w).val (D.support w).property
  · cases hw : color w
    · exact (D.proper u w huw (hu.trans hw.symm)).elim
    · right
      simpa [tooth, hu, hv, hw, CombParameters.xXY, CombParameters.xXZ, combRect] using
        p.height_support_bands_separated (D.index ⟨(u, w), huw, hu, hw⟩)
          (D.support v).val (D.support v).property
    · simpa [tooth, hu, hv, hw, CombParameters.xXZ, combRect] using
        p.support_bands_separated (D.support v).val (D.support w).val
          (hsep v w hvw (hv.trans hw.symm))

theorem y_tooth_bands_separated (hsep : D.CapSupportSeparation)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w)
    (hu : color u = .y) (hvw : v ≠ w) :
    (D.tooth u v huv).hi 1 < (D.tooth u w huw).lo 1 ∨
      (D.tooth u w huw).hi 1 < (D.tooth u v huv).lo 1 := by
  cases hv : color v
  · cases hw : color w
    · have he : D.index ⟨(v, u), huv.symm, hv, hu⟩ ≠
          D.index ⟨(w, u), huw.symm, hw, hu⟩ := by
        intro he
        exact hvw (congrArg (fun e : XYEdge G color => e.val.1) (D.index_injective he))
      have hh := p.height_bands_separated _ _ he
      simp [tooth, hu, hv, hw, CombParameters.yXY, combRect]
      rcases hh with hh | hh
      · left; linarith [p.width_pos]
      · right; linarith [p.width_pos]
    · exact (D.proper u w huw (hu.trans hw.symm)).elim
    · left
      have hh := p.height_support_bands_separated (D.index ⟨(v, u), huv.symm, hv, hu⟩)
        (D.support w).val (D.support w).property
      simp [tooth, hu, hv, hw, CombParameters.yXY, CombParameters.yYZ, combRect]
      linarith [p.width_pos]
  · exact (D.proper u v huv (hu.trans hv.symm)).elim
  · cases hw : color w
    · right
      have hh := p.height_support_bands_separated (D.index ⟨(w, u), huw.symm, hw, hu⟩)
        (D.support v).val (D.support v).property
      simp [tooth, hu, hv, hw, CombParameters.yXY, CombParameters.yYZ, combRect]
      linarith [p.width_pos]
    · exact (D.proper u w huw (hu.trans hw.symm)).elim
    · simpa [tooth, hu, hv, hw, CombParameters.yYZ, combRect] using
        p.support_bands_separated (D.support v).val (D.support w).val
          (hsep v w hvw (hv.trans hw.symm))

theorem spine_tooth_bands_separated (hsep : D.CapSupportSeparation)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w)
    (hu : color u = .x ∨ color u = .y) (hvw : v ≠ w) :
    (D.tooth u v huv).hi 1 < (D.tooth u w huw).lo 1 ∨
      (D.tooth u w huw).hi 1 < (D.tooth u v huv).lo 1 := by
  rcases hu with hu | hu
  · exact D.x_tooth_bands_separated hsep u v w huv huw hu hvw
  · exact D.y_tooth_bands_separated hsep u v w huv huw hu hvw

theorem spine_teeth_disjoint (hsep : D.CapSupportSeparation)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w)
    (hu : color u = .x ∨ color u = .y) (hvw : v ≠ w) :
    Disjoint (D.tooth u v huv).closed (D.tooth u w huw).closed := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  rcases D.spine_tooth_bands_separated hsep u v w huv huw hu hvw with h | h
  · linarith [(hq 1).2, (hq' 1).1]
  · linarith [(hq' 1).2, (hq 1).1]

theorem spine_minimal_strip_clear (hsep : D.CapSupportSeparation)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w)
    (hu : color u = .x ∨ color u = .y) (hvw : v ≠ w) :
    Disjoint (Leaf.intervalReplace (D.core u) 1
      ((D.tooth u v huv).lo 1) ((D.tooth u v huv).hi 1)
      ((D.tooth u v huv).positive 1)).closed (D.tooth u w huw).closed := by
  rcases D.spine_tooth_bands_separated hsep u v w huv huw hu hvw with h | h
  · exact Leaf.strip_disjoint_of_high _ _ _ _ _ _ h
  · exact Leaf.strip_disjoint_of_low _ _ _ _ _ _ h

theorem spine_thickTooth_band_inside (u v : V) (huv : G.Adj u v)
    (hu : color u = .x ∨ color u = .y) :
    (D.core u).lo 1 < (D.thickTooth u v huv).lo 1 ∧
      (D.thickTooth u v huv).hi 1 < (D.core u).hi 1 := by
  rw [(D.spine_thickTooth_band u v huv hu).1, (D.spine_thickTooth_band u v huv hu).2]
  exact D.spine_tooth_band_inside u v huv hu

theorem spine_thickTooth_bands_separated (hsep : D.CapSupportSeparation)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w)
    (hu : color u = .x ∨ color u = .y) (hvw : v ≠ w) :
    (D.thickTooth u v huv).hi 1 < (D.thickTooth u w huw).lo 1 ∨
      (D.thickTooth u w huw).hi 1 < (D.thickTooth u v huv).lo 1 := by
  rw [(D.spine_thickTooth_band u v huv hu).1, (D.spine_thickTooth_band u v huv hu).2,
    (D.spine_thickTooth_band u w huw hu).1, (D.spine_thickTooth_band u w huw hu).2]
  exact D.spine_tooth_bands_separated hsep u v w huv huw hu hvw

theorem spine_thickTeeth_disjoint (hsep : D.CapSupportSeparation)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w)
    (hu : color u = .x ∨ color u = .y) (hvw : v ≠ w) :
    Disjoint (D.thickTooth u v huv).closed (D.thickTooth u w huw).closed := by
  apply Set.disjoint_left.mpr
  intro q hq hq'
  exact Set.disjoint_left.mp (D.spine_teeth_disjoint hsep u v w huv huw hu hvw)
    (D.thickTooth_subset_tooth u v huv hq) (D.thickTooth_subset_tooth u w huw hq')

theorem spine_thick_minimal_strip_clear (hsep : D.CapSupportSeparation)
    (u v w : V) (huv : G.Adj u v) (huw : G.Adj u w)
    (hu : color u = .x ∨ color u = .y) (hvw : v ≠ w) :
    Disjoint (Leaf.intervalReplace (D.core u) 1
      ((D.thickTooth u v huv).lo 1) ((D.thickTooth u v huv).hi 1)
      ((D.thickTooth u v huv).positive 1)).closed (D.thickTooth u w huw).closed := by
  rcases D.spine_thickTooth_bands_separated hsep u v w huv huw hu hvw with h | h
  · exact Leaf.strip_disjoint_of_high _ _ _ _ _ _ h
  · exact Leaf.strip_disjoint_of_low _ _ _ _ _ _ h

#print axioms thickTooth_subset_tooth
#print axioms spine_tooth_band_inside
#print axioms spine_teeth_disjoint
#print axioms spine_minimal_strip_clear
#print axioms spine_thickTooth_band_inside
#print axioms spine_thickTeeth_disjoint
#print axioms spine_thick_minimal_strip_clear

end GraphCombData
end Conj1.LetterA

end
