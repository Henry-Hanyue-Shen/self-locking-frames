import Conj1.LetterACombCap
import Conj1.LetterACombXYThick

/-! Exact full-solid XZ and YZ face contacts for the trimmed comb. -/

noncomputable section

namespace Conj1.LetterA.GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

theorem x_thick_profile_lower (u : V) (hu : color u = .x) (w : PlanePoint)
    (hw : w ∈ (D.thickProfile u).carrier) :
    p.eta (D.support u).val - p.rho ≤ w 0 := by
  have ha := p.support_bounds (D.support u).property
  rcases (D.mem_thickProfile_iff u w).mp hw with hw | ⟨v, huv, hw⟩
  · have hc : w ∈ p.xCore.closed := by simpa [core, hu] using hw
    have hlo := (hc 0).1
    change -4 * p.R - p.rho ≤ w 0 at hlo
    dsimp [CombParameters.eta]
    linarith [p.radius]
  · cases hv : color v
    · exact (D.proper u v huv (hu.trans hv.symm)).elim
    · have ht : w ∈ (p.xXY (D.support v).val (D.support v).property
          (D.index ⟨(u, v), huv, hu, hv⟩)).closed := by
        simpa [thickTooth, hu, hv] using hw
      have hlo := (ht 0).1
      change -4 * p.R - p.rho ≤ w 0 at hlo
      dsimp [CombParameters.eta]
      linarith [p.radius]
    · have ht : w ∈ (p.xXZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by simpa [thickTooth, hu, hv] using hw
      exact (ht 0).1

theorem y_thick_profile_upper (u : V) (hu : color u = .y) (w : PlanePoint)
    (hw : w ∈ (D.thickProfile u).carrier) :
    w 0 ≤ p.xi (D.support u).val + p.rho := by
  have hb := p.support_bounds (D.support u).property
  rcases (D.mem_thickProfile_iff u w).mp hw with hw | ⟨v, huv, hw⟩
  · have hc : w ∈ p.yCore.closed := by simpa [core, hu] using hw
    have hhi := (hc 0).2
    change w 0 ≤ 4 * p.R + p.rho at hhi
    dsimp [CombParameters.xi]
    linarith [p.radius]
  · cases hv : color v
    · have ht : w ∈ (p.yXYThick (D.support v).val (D.support v).property
          (D.index ⟨(v, u), huv.symm, hv, hu⟩)).closed := by
        simpa [thickTooth, hu, hv] using hw
      have hhi := (ht 0).2
      change w 0 ≤ 4 * p.R + p.rho at hhi
      dsimp [CombParameters.xi]
      linarith [p.radius]
    · exact (D.proper u v huv (hu.trans hv.symm)).elim
    · have ht : w ∈ (p.yYZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by simpa [thickTooth, hu, hv] using hw
      exact (ht 0).2

theorem z_thick_left_trace_tooth (v : V) (hv : color v = .z) (w : PlanePoint)
    (hw : w ∈ (D.thickProfile v).carrier) (hcoord : w 0 < p.R + p.rho) :
    ∃ u, ∃ hvu : G.Adj v u, color u = .x ∧
      w ∈ (p.zXZThick (D.support u).val (D.support u).property).closed := by
  rcases (D.mem_thickProfile_iff v w).mp hw with hw | ⟨u, hvu, hw⟩
  · have hc : w ∈ p.zCore.closed := by simpa [core, hv] using hw
    have hlo := (hc 0).1
    change 2 * p.R ≤ w 0 at hlo
    linarith [p.radius, p.width_le]
  · cases hu : color u
    · exact ⟨u, hvu, hu, by simpa [thickTooth, hv, hu] using hw⟩
    · have ht : w ∈ (p.zYZThick (D.support u).val (D.support u).property).closed := by
        simpa [thickTooth, hv, hu] using hw
      have hlo := (ht 0).1
      change p.xi (D.support u).val - p.rho / 2 ≤ w 0 at hlo
      have hb := p.support_bounds (D.support u).property
      dsimp [CombParameters.xi] at hlo
      linarith [p.radius, p.width_le]
    · exact (D.proper v u hvu (hv.trans hu.symm)).elim

theorem z_thick_upper_trace_tooth (v : V) (hv : color v = .z) (w : PlanePoint)
    (hw : w ∈ (D.thickProfile v).carrier) (hcoord : -p.R - p.rho < w 1) :
    ∃ u, ∃ hvu : G.Adj v u, color u = .y ∧
      w ∈ (p.zYZThick (D.support u).val (D.support u).property).closed := by
  rcases (D.mem_thickProfile_iff v w).mp hw with hw | ⟨u, hvu, hw⟩
  · have hc : w ∈ p.zCore.closed := by simpa [core, hv] using hw
    have hhi := (hc 1).2
    change w 1 ≤ -2 * p.R at hhi
    linarith [p.radius, p.width_le]
  · cases hu : color u
    · have ht : w ∈ (p.zXZThick (D.support u).val (D.support u).property).closed := by
        simpa [thickTooth, hv, hu] using hw
      have hhi := (ht 1).2
      change w 1 ≤ p.eta (D.support u).val + p.rho / 2 at hhi
      have ha := p.support_bounds (D.support u).property
      dsimp [CombParameters.eta] at hhi
      linarith [p.radius, p.width_le]
    · exact ⟨u, hvu, hu, by simpa [thickTooth, hv, hu] using hw⟩
    · exact (D.proper v u hvu (hv.trans hu.symm)).elim

theorem xz_thick_mem_inter_iff (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) (w : Point) :
    w ∈ (D.thickPlate u).solid ∩ (D.thickPlate v).solid ↔
    G.Adj u v ∧ w .x = (D.support u).val + p.halfThickness ∧
      (p.eta (D.support u).val - p.rho / 2 ≤ w .y ∧
        w .y ≤ p.eta (D.support u).val + p.rho / 2) ∧
      ((D.support v).val - p.halfThickness ≤ w .z ∧
        w .z ≤ (D.support v).val + p.halfThickness) := by
  have hmu := D.mem_thickPlate_solid u w
  have hmv := D.mem_thickPlate_solid v w
  simp only [hu] at hmu
  simp only [hv] at hmv
  constructor
  · rintro ⟨hwu, hwv⟩
    obtain ⟨hxn, hx⟩ := hmu.mp hwu
    obtain ⟨hzn, hz⟩ := hmv.mp hwv
    have hcoord : Axis.z.project w 0 < p.R + p.rho := by
      change w .x < p.R + p.rho
      have ha := p.support_bounds (D.support u).property
      linarith [hxn.2, p.halfThickness_le_width]
    obtain ⟨u', hvu', hu', ht⟩ := D.z_thick_left_trace_tooth v hv
      (Axis.z.project w) hz hcoord
    have hxlo := D.x_thick_profile_lower u hu (Axis.x.project w) hx
    change p.eta (D.support u).val - p.rho ≤ w .y at hxlo
    have hstart := (ht 0).1
    have hband := ht 1
    change (D.support u').val + p.halfThickness ≤ w .x at hstart
    change p.eta (D.support u').val - p.rho / 2 ≤ w .y ∧
      w .y ≤ p.eta (D.support u').val + p.rho / 2 at hband
    have hsu : (D.support u').val ≤ (D.support u).val := by linarith [hxn.2]
    have heq : u = u' := by
      by_contra hne
      have hgap := hsep u u' hne (hu.trans hu'.symm)
      rw [abs_of_nonneg (sub_nonneg.mpr hsu)] at hgap
      dsimp [CombParameters.eta] at hxlo hband
      linarith [p.width_pos]
    subst u'
    exact ⟨hvu'.symm, le_antisymm hxn.2 hstart, hband, hzn⟩
  · rintro ⟨huv, hx, hy, hz⟩
    have ha := p.support_bounds (D.support u).property
    refine ⟨hmu.mpr ⟨?_, D.thickTooth_subset_profile u v huv ?_⟩,
      hmv.mpr ⟨hz, D.thickTooth_subset_profile v u huv.symm ?_⟩⟩
    · rw [hx]
      constructor <;> linarith [p.halfThickness_pos]
    · have ht : Axis.x.project w ∈ (p.xXZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by
        rw [CombParameters.xXZ, mem_combRect_closed]
        change ((p.eta (D.support u).val - p.rho ≤ w .y ∧ w .y ≤ -4 * p.R + p.rho) ∧
          ((D.support v).val - p.rho ≤ w .z ∧ w .z ≤ (D.support v).val + p.rho))
        dsimp [CombParameters.eta] at hy ⊢
        constructor <;> constructor <;>
          linarith [hy.1, hy.2, hz.1, hz.2, p.radius, p.width_pos, p.halfThickness_le_width]
      simpa [thickTooth, hu, hv] using ht
    · have ht : Axis.z.project w ∈ (p.zXZThick (D.support u).val
          (D.support u).property).closed := by
        rw [CombParameters.zXZThick, mem_combRect_closed]
        change (((D.support u).val + p.halfThickness ≤ w .x ∧ w .x ≤ 2 * p.R + p.rho) ∧
          (p.eta (D.support u).val - p.rho / 2 ≤ w .y ∧
            w .y ≤ p.eta (D.support u).val + p.rho / 2))
        rw [hx]
        exact ⟨⟨le_rfl, by linarith [p.radius, p.halfThickness_le_width]⟩, hy⟩
      simpa [thickTooth, hv, hu] using ht

theorem yz_thick_mem_inter_iff (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) (w : Point) :
    w ∈ (D.thickPlate u).solid ∩ (D.thickPlate v).solid ↔
    G.Adj u v ∧ w .y = (D.support u).val - p.halfThickness ∧
      (p.xi (D.support u).val - p.rho / 2 ≤ w .x ∧
        w .x ≤ p.xi (D.support u).val + p.rho / 2) ∧
      ((D.support v).val - p.halfThickness ≤ w .z ∧
        w .z ≤ (D.support v).val + p.halfThickness) := by
  have hmu := D.mem_thickPlate_solid u w
  have hmv := D.mem_thickPlate_solid v w
  simp only [hu] at hmu
  simp only [hv] at hmv
  constructor
  · rintro ⟨hwu, hwv⟩
    obtain ⟨hyn, hy⟩ := hmu.mp hwu
    obtain ⟨hzn, hz⟩ := hmv.mp hwv
    have hcoord : -p.R - p.rho < Axis.z.project w 1 := by
      change -p.R - p.rho < w .y
      have hb := p.support_bounds (D.support u).property
      linarith [hyn.1, p.halfThickness_le_width]
    obtain ⟨u', hvu', hu', ht⟩ := D.z_thick_upper_trace_tooth v hv
      (Axis.z.project w) hz hcoord
    have hyhi := D.y_thick_profile_upper u hu (Axis.y.project w) hy
    change w .x ≤ p.xi (D.support u).val + p.rho at hyhi
    have hend := (ht 1).2
    have hband := ht 0
    change w .y ≤ (D.support u').val - p.halfThickness at hend
    change p.xi (D.support u').val - p.rho / 2 ≤ w .x ∧
      w .x ≤ p.xi (D.support u').val + p.rho / 2 at hband
    have hsu : (D.support u).val ≤ (D.support u').val := by linarith [hyn.1]
    have heq : u = u' := by
      by_contra hne
      have hgap := hsep u' u (fun he => hne he.symm) (hu'.trans hu.symm)
      rw [abs_of_nonneg (sub_nonneg.mpr hsu)] at hgap
      dsimp [CombParameters.xi] at hyhi hband
      linarith [p.width_pos]
    subst u'
    exact ⟨hvu'.symm, le_antisymm hend hyn.1, hband, hzn⟩
  · rintro ⟨huv, hy, hx, hz⟩
    have hb := p.support_bounds (D.support u).property
    refine ⟨hmu.mpr ⟨?_, D.thickTooth_subset_profile u v huv ?_⟩,
      hmv.mpr ⟨hz, D.thickTooth_subset_profile v u huv.symm ?_⟩⟩
    · rw [hy]
      constructor <;> linarith [p.halfThickness_pos]
    · have ht : Axis.y.project w ∈ (p.yYZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by
        rw [CombParameters.yYZ, mem_combRect_closed]
        change ((4 * p.R - p.rho ≤ w .x ∧ w .x ≤ p.xi (D.support u).val + p.rho) ∧
          ((D.support v).val - p.rho ≤ w .z ∧ w .z ≤ (D.support v).val + p.rho))
        dsimp [CombParameters.xi] at hx ⊢
        constructor <;> constructor <;>
          linarith [hx.1, hx.2, hz.1, hz.2, p.radius, p.width_pos, p.halfThickness_le_width]
      simpa [thickTooth, hu, hv] using ht
    · have ht : Axis.z.project w ∈ (p.zYZThick (D.support u).val
          (D.support u).property).closed := by
        rw [CombParameters.zYZThick, mem_combRect_closed]
        change ((p.xi (D.support u).val - p.rho / 2 ≤ w .x ∧
          w .x ≤ p.xi (D.support u).val + p.rho / 2) ∧
          (-2 * p.R - p.rho ≤ w .y ∧ w .y ≤ (D.support u).val - p.halfThickness))
        rw [hy]
        exact ⟨hx, ⟨by linarith [p.radius, p.halfThickness_le_width], le_rfl⟩⟩
      simpa [thickTooth, hv, hu] using ht

theorem xz_thick_nonedge_separated (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) (hn : ¬ G.Adj u v) :
    StrictlySeparated (D.thickPlate u).solid (D.thickPlate v).solid := by
  apply strictlySeparated_plates_of_not_touching
  rintro ⟨w, hwu, hwv⟩
  exact hn ((D.xz_thick_mem_inter_iff hsep u v hu hv w).mp ⟨hwu, hwv⟩).1

theorem yz_thick_nonedge_separated (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) (hn : ¬ G.Adj u v) :
    StrictlySeparated (D.thickPlate u).solid (D.thickPlate v).solid := by
  apply strictlySeparated_plates_of_not_touching
  rintro ⟨w, hwu, hwv⟩
  exact hn ((D.yz_thick_mem_inter_iff hsep u v hu hv w).mp ⟨hwu, hwv⟩).1

theorem xz_thick_interiors_disjoint (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) :
    Disjoint (interior (D.thickPlate u).solid) (interior (D.thickPlate v).solid) := by
  apply interiors_disjoint_of_flat_intersection _ _ .x ((D.support u).val + p.halfThickness)
  intro w hwu hwv
  exact ((D.xz_thick_mem_inter_iff hsep u v hu hv w).mp ⟨hwu, hwv⟩).2.1

theorem yz_thick_interiors_disjoint (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) :
    Disjoint (interior (D.thickPlate u).solid) (interior (D.thickPlate v).solid) := by
  apply interiors_disjoint_of_flat_intersection _ _ .y ((D.support u).val - p.halfThickness)
  intro w hwu hwv
  exact ((D.yz_thick_mem_inter_iff hsep u v hu hv w).mp ⟨hwu, hwv⟩).2.1

def xzFace (u v : V) : FacePatch .x where
  box := {
    lo := fun a => match a with
      | .x => (D.support u).val + p.halfThickness
      | .y => p.eta (D.support u).val - p.rho / 2
      | .z => (D.support v).val - p.halfThickness
    hi := fun a => match a with
      | .x => (D.support u).val + p.halfThickness
      | .y => p.eta (D.support u).val + p.rho / 2
      | .z => (D.support v).val + p.halfThickness
    ordered := by intro a; cases a <;> dsimp <;> linarith [p.width_pos, p.halfThickness_pos] }
  flat := rfl
  positive := by
    intro a ha
    cases a
    · exact (ha rfl).elim
    · dsimp; linarith [p.width_pos]
    · dsimp; linarith [p.halfThickness_pos]

def yzFace (u v : V) : FacePatch .y where
  box := {
    lo := fun a => match a with
      | .x => p.xi (D.support u).val - p.rho / 2
      | .y => (D.support u).val - p.halfThickness
      | .z => (D.support v).val - p.halfThickness
    hi := fun a => match a with
      | .x => p.xi (D.support u).val + p.rho / 2
      | .y => (D.support u).val - p.halfThickness
      | .z => (D.support v).val + p.halfThickness
    ordered := by intro a; cases a <;> dsimp <;> linarith [p.width_pos, p.halfThickness_pos] }
  flat := rfl
  positive := by
    intro a ha
    cases a
    · dsimp; linarith [p.width_pos]
    · exact (ha rfl).elim
    · dsimp; linarith [p.halfThickness_pos]

theorem xz_thick_face_contact (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) (huv : G.Adj u v) :
    FaceContact (D.thickPlate u) (D.thickPlate v) := by
  refine ⟨.x, D.xzFace u v, ?_⟩
  intro w hw
  apply (D.xz_thick_mem_inter_iff hsep u v hu hv w).mpr
  exact ⟨huv, le_antisymm (hw .x).2 (hw .x).1, hw .y, hw .z⟩

theorem yz_thick_face_contact (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) (huv : G.Adj u v) :
    FaceContact (D.thickPlate u) (D.thickPlate v) := by
  refine ⟨.y, D.yzFace u v, ?_⟩
  intro w hw
  apply (D.yz_thick_mem_inter_iff hsep u v hu hv w).mpr
  exact ⟨huv, le_antisymm (hw .y).2 (hw .y).1, hw .x, hw .z⟩

#print axioms xz_thick_mem_inter_iff
#print axioms yz_thick_mem_inter_iff
#print axioms xz_thick_nonedge_separated
#print axioms yz_thick_nonedge_separated
#print axioms xz_thick_interiors_disjoint
#print axioms yz_thick_interiors_disjoint
#print axioms xz_thick_face_contact
#print axioms yz_thick_face_contact

end Conj1.LetterA.GraphCombData

end
