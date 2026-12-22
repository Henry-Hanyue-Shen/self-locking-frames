import Conj1.LetterACombXY

/- -/

noncomputable section

namespace Conj1.LetterA.GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

theorem x_profile_lower (u : V) (hu : color u = .x) (w : PlanePoint)
    (hw : w ∈ (D.profile u).carrier) :
    p.eta (D.support u).val - p.rho ≤ w 0 := by
  have ha := p.support_bounds (D.support u).property
  rcases (D.mem_profile_iff u w).mp hw with hw | ⟨v, huv, hw⟩
  · have hc : w ∈ p.xCore.closed := by simpa [core, hu] using hw
    have hlo := (hc 0).1
    change -4 * p.R - p.rho ≤ w 0 at hlo
    dsimp [CombParameters.eta]
    linarith [p.radius]
  · cases hv : color v
    · exact (D.proper u v huv (hu.trans hv.symm)).elim
    · have ht : w ∈ (p.xXY (D.support v).val (D.support v).property
          (D.index ⟨(u, v), huv, hu, hv⟩)).closed := by
        simpa [tooth, hu, hv] using hw
      have hlo := (ht 0).1
      change -4 * p.R - p.rho ≤ w 0 at hlo
      dsimp [CombParameters.eta]
      linarith [p.radius]
    · have ht : w ∈ (p.xXZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by simpa [tooth, hu, hv] using hw
      exact (ht 0).1

theorem y_profile_upper (u : V) (hu : color u = .y) (w : PlanePoint)
    (hw : w ∈ (D.profile u).carrier) :
    w 0 ≤ p.xi (D.support u).val + p.rho := by
  have hb := p.support_bounds (D.support u).property
  rcases (D.mem_profile_iff u w).mp hw with hw | ⟨v, huv, hw⟩
  · have hc : w ∈ p.yCore.closed := by simpa [core, hu] using hw
    have hhi := (hc 0).2
    change w 0 ≤ 4 * p.R + p.rho at hhi
    dsimp [CombParameters.xi]
    linarith [p.radius]
  · cases hv : color v
    · have ht : w ∈ (p.yXY (D.support v).val (D.support v).property
          (D.index ⟨(v, u), huv.symm, hv, hu⟩)).closed := by
        simpa [tooth, hu, hv] using hw
      have hhi := (ht 0).2
      change w 0 ≤ 4 * p.R + p.rho at hhi
      dsimp [CombParameters.xi]
      linarith [p.radius]
    · exact (D.proper u v huv (hu.trans hv.symm)).elim
    · have ht : w ∈ (p.yYZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by simpa [tooth, hu, hv] using hw
      exact (ht 0).2

theorem z_left_trace_tooth (v : V) (hv : color v = .z) (w : PlanePoint)
    (hw : w ∈ (D.profile v).carrier) (hcoord : w 0 < p.R) :
    ∃ u, ∃ hvu : G.Adj v u, color u = .x ∧
      w ∈ (p.zXZ (D.support u).val (D.support u).property).closed := by
  rcases (D.mem_profile_iff v w).mp hw with hw | ⟨u, hvu, hw⟩
  · have hc : w ∈ p.zCore.closed := by simpa [core, hv] using hw
    have hlo := (hc 0).1
    change 2 * p.R ≤ w 0 at hlo
    linarith [p.radius]
  · cases hu : color u
    · exact ⟨u, hvu, hu, by simpa [tooth, hv, hu] using hw⟩
    · have ht : w ∈ (p.zYZ (D.support u).val (D.support u).property).closed := by
        simpa [tooth, hv, hu] using hw
      have hlo := (ht 0).1
      change p.xi (D.support u).val - p.rho / 2 ≤ w 0 at hlo
      have hb := p.support_bounds (D.support u).property
      dsimp [CombParameters.xi] at hlo
      linarith [p.radius, p.width_le]
    · exact (D.proper v u hvu (hv.trans hu.symm)).elim

theorem z_upper_trace_tooth (v : V) (hv : color v = .z) (w : PlanePoint)
    (hw : w ∈ (D.profile v).carrier) (hcoord : -p.R < w 1) :
    ∃ u, ∃ hvu : G.Adj v u, color u = .y ∧
      w ∈ (p.zYZ (D.support u).val (D.support u).property).closed := by
  rcases (D.mem_profile_iff v w).mp hw with hw | ⟨u, hvu, hw⟩
  · have hc : w ∈ p.zCore.closed := by simpa [core, hv] using hw
    have hhi := (hc 1).2
    change w 1 ≤ -2 * p.R at hhi
    linarith [p.radius]
  · cases hu : color u
    · have ht : w ∈ (p.zXZ (D.support u).val (D.support u).property).closed := by
        simpa [tooth, hv, hu] using hw
      have hhi := (ht 1).2
      change w 1 ≤ p.eta (D.support u).val + p.rho / 2 at hhi
      have ha := p.support_bounds (D.support u).property
      dsimp [CombParameters.eta] at hhi
      linarith [p.radius, p.width_le]
    · exact ⟨u, hvu, hu, by simpa [tooth, hv, hu] using hw⟩
    · exact (D.proper v u hvu (hv.trans hu.symm)).elim

/-- Quantitative support separation used only for the endpoint-normal class. -/
def CapSupportSeparation : Prop :=
  ∀ u v, u ≠ v → color u = color v →
    2 * p.rho < |(D.support u).val - (D.support v).val|

theorem capSupportSeparation_of_delta {δ : ℝ} (hwidth : 2 * p.rho < δ)
    (hsep : ∀ u v, u ≠ v → color u = color v →
      δ ≤ |(D.support u).val - (D.support v).val|) : D.CapSupportSeparation := by
  intro u v huv hc
  exact hwidth.trans_le (hsep u v huv hc)

theorem xz_mem_inter_iff (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) (w : Point) :
    w ∈ polygonSet .x (D.support u).val (D.profile u) ∩
      polygonSet .z (D.support v).val (D.profile v) ↔
    G.Adj u v ∧ w .x = (D.support u).val ∧ w .z = (D.support v).val ∧
      p.eta (D.support u).val - p.rho / 2 ≤ w .y ∧
      w .y ≤ p.eta (D.support u).val + p.rho / 2 := by
  constructor
  · rintro ⟨⟨hxp, hx⟩, ⟨hzp, hz⟩⟩
    have hcoord : Axis.z.project w 0 < p.R := by
      change w .x < p.R
      rw [hxp]
      exact (p.support_bounds (D.support u).property).2
    obtain ⟨u', hvu', hu', hzt⟩ := D.z_left_trace_tooth v hv (Axis.z.project w) hz hcoord
    have hxlo := D.x_profile_lower u hu (Axis.x.project w) hx
    change p.eta (D.support u).val - p.rho ≤ w .y at hxlo
    have hzx := (hzt 0).1
    have hzy := hzt 1
    change (D.support u').val ≤ w .x at hzx
    change p.eta (D.support u').val - p.rho / 2 ≤ w .y ∧
      w .y ≤ p.eta (D.support u').val + p.rho / 2 at hzy
    rw [hxp] at hzx
    have heq : u = u' := by
      by_contra hne
      have hgap := hsep u u' hne (hu.trans hu'.symm)
      rw [abs_of_nonneg (sub_nonneg.mpr hzx)] at hgap
      dsimp [CombParameters.eta] at hxlo hzy
      linarith [p.width_pos]
    subst u'
    exact ⟨hvu'.symm, hxp, hzp, hzy⟩
  · rintro ⟨huv, hxp, hzp, hlo, hhi⟩
    have ha := p.support_bounds (D.support u).property
    refine ⟨⟨hxp, D.tooth_subset_profile u v huv ?_⟩,
      ⟨hzp, D.tooth_subset_profile v u huv.symm ?_⟩⟩
    · have ht : Axis.x.project w ∈ (p.xXZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by
        rw [CombParameters.xXZ, mem_combRect_closed]
        change ((p.eta (D.support u).val - p.rho ≤ w .y ∧
          w .y ≤ -4 * p.R + p.rho) ∧
          ((D.support v).val - p.rho ≤ w .z ∧ w .z ≤ (D.support v).val + p.rho))
        rw [hzp]
        dsimp [CombParameters.eta] at hlo hhi ⊢
        constructor <;> constructor <;> linarith [p.radius, p.width_pos]
      simpa [tooth, hu, hv] using ht
    · have ht : Axis.z.project w ∈ (p.zXZ (D.support u).val
          (D.support u).property).closed := by
        rw [CombParameters.zXZ, mem_combRect_closed]
        change (((D.support u).val ≤ w .x ∧ w .x ≤ 2 * p.R + p.rho) ∧
          (p.eta (D.support u).val - p.rho / 2 ≤ w .y ∧
            w .y ≤ p.eta (D.support u).val + p.rho / 2))
        rw [hxp]
        exact ⟨⟨le_rfl, by linarith [p.radius, p.width_pos]⟩, hlo, hhi⟩
      simpa [tooth, hv, hu] using ht

theorem yz_mem_inter_iff (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) (w : Point) :
    w ∈ polygonSet .y (D.support u).val (D.profile u) ∩
      polygonSet .z (D.support v).val (D.profile v) ↔
    G.Adj u v ∧ w .y = (D.support u).val ∧ w .z = (D.support v).val ∧
      p.xi (D.support u).val - p.rho / 2 ≤ w .x ∧
      w .x ≤ p.xi (D.support u).val + p.rho / 2 := by
  constructor
  · rintro ⟨⟨hyp, hy⟩, ⟨hzp, hz⟩⟩
    have hcoord : -p.R < Axis.z.project w 1 := by
      change -p.R < w .y
      rw [hyp]
      exact (p.support_bounds (D.support u).property).1
    obtain ⟨u', hvu', hu', hzt⟩ := D.z_upper_trace_tooth v hv (Axis.z.project w) hz hcoord
    have hyhi := D.y_profile_upper u hu (Axis.y.project w) hy
    change w .x ≤ p.xi (D.support u).val + p.rho at hyhi
    have hzy := (hzt 1).2
    have hzx := hzt 0
    change w .y ≤ (D.support u').val at hzy
    change p.xi (D.support u').val - p.rho / 2 ≤ w .x ∧
      w .x ≤ p.xi (D.support u').val + p.rho / 2 at hzx
    rw [hyp] at hzy
    have heq : u = u' := by
      by_contra hne
      have hgap := hsep u' u (fun he => hne he.symm) (hu'.trans hu.symm)
      rw [abs_of_nonneg (sub_nonneg.mpr hzy)] at hgap
      dsimp [CombParameters.xi] at hyhi hzx
      linarith [p.width_pos]
    subst u'
    exact ⟨hvu'.symm, hyp, hzp, hzx⟩
  · rintro ⟨huv, hyp, hzp, hlo, hhi⟩
    have hb := p.support_bounds (D.support u).property
    refine ⟨⟨hyp, D.tooth_subset_profile u v huv ?_⟩,
      ⟨hzp, D.tooth_subset_profile v u huv.symm ?_⟩⟩
    · have ht : Axis.y.project w ∈ (p.yYZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by
        rw [CombParameters.yYZ, mem_combRect_closed]
        change ((4 * p.R - p.rho ≤ w .x ∧
          w .x ≤ p.xi (D.support u).val + p.rho) ∧
          ((D.support v).val - p.rho ≤ w .z ∧ w .z ≤ (D.support v).val + p.rho))
        rw [hzp]
        dsimp [CombParameters.xi] at hlo hhi ⊢
        constructor <;> constructor <;> linarith [p.radius, p.width_pos]
      simpa [tooth, hu, hv] using ht
    · have ht : Axis.z.project w ∈ (p.zYZ (D.support u).val
          (D.support u).property).closed := by
        rw [CombParameters.zYZ, mem_combRect_closed]
        change ((p.xi (D.support u).val - p.rho / 2 ≤ w .x ∧
          w .x ≤ p.xi (D.support u).val + p.rho / 2) ∧
          (-2 * p.R - p.rho ≤ w .y ∧ w .y ≤ (D.support u).val))
        rw [hyp]
        exact ⟨⟨hlo, hhi⟩, ⟨by linarith [p.radius, p.width_pos], le_rfl⟩⟩
      simpa [tooth, hv, hu] using ht

theorem xz_nonedge_disjoint (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) (hn : ¬ G.Adj u v) :
    Disjoint (polygonSet .x (D.support u).val (D.profile u))
      (polygonSet .z (D.support v).val (D.profile v)) := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  exact hn ((D.xz_mem_inter_iff hsep u v hu hv w).mp ⟨hw, hw'⟩).1

theorem yz_nonedge_disjoint (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) (hn : ¬ G.Adj u v) :
    Disjoint (polygonSet .y (D.support u).val (D.profile u))
      (polygonSet .z (D.support v).val (D.profile v)) := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  exact hn ((D.yz_mem_inter_iff hsep u v hu hv w).mp ⟨hw, hw'⟩).1

theorem xz_intersection_eq (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) (huv : G.Adj u v) :
    polygonSet .x (D.support u).val (D.profile u) ∩
      polygonSet .z (D.support v).val (D.profile v) =
      {w | w .x = (D.support u).val ∧ w .z = (D.support v).val ∧
        p.eta (D.support u).val - p.rho / 2 ≤ w .y ∧
        w .y ≤ p.eta (D.support u).val + p.rho / 2} := by
  ext w
  rw [D.xz_mem_inter_iff hsep u v hu hv w]
  simp only [huv, true_and, Set.mem_setOf_eq]

theorem yz_intersection_eq (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) (huv : G.Adj u v) :
    polygonSet .y (D.support u).val (D.profile u) ∩
      polygonSet .z (D.support v).val (D.profile v) =
      {w | w .y = (D.support u).val ∧ w .z = (D.support v).val ∧
        p.xi (D.support u).val - p.rho / 2 ≤ w .x ∧
        w .x ≤ p.xi (D.support u).val + p.rho / 2} := by
  ext w
  rw [D.yz_mem_inter_iff hsep u v hu hv w]
  simp only [huv, true_and, Set.mem_setOf_eq]

theorem z_left_of_target_empty (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) (w : PlanePoint)
    (hx : w 0 < (D.support u).val)
    (hy : p.eta (D.support u).val - p.rho / 2 ≤ w 1) :
    w ∉ (D.profile v).carrier := by
  intro hw
  obtain ⟨u', hvu', hu', ht⟩ := D.z_left_trace_tooth v hv w hw
    (hx.trans (p.support_bounds (D.support u).property).2)
  have hstart := (ht 0).1
  have hend := (ht 1).2
  change (D.support u').val ≤ w 0 at hstart
  change w 1 ≤ p.eta (D.support u').val + p.rho / 2 at hend
  have hlt : (D.support u').val < (D.support u).val := hstart.trans_lt hx
  have hne : u ≠ u' := by intro he; subst u'; exact (lt_irrefl _ hlt)
  have hgap := hsep u u' hne (hu.trans hu'.symm)
  rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hgap
  dsimp [CombParameters.eta] at hy hend
  linarith [p.width_pos]

theorem z_above_target_empty (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) (w : PlanePoint)
    (hy : (D.support u).val < w 1)
    (hx : w 0 ≤ p.xi (D.support u).val + p.rho / 2) :
    w ∉ (D.profile v).carrier := by
  intro hw
  obtain ⟨u', hvu', hu', ht⟩ := D.z_upper_trace_tooth v hv w hw
    ((p.support_bounds (D.support u).property).1.trans hy)
  have hend := (ht 1).2
  have hstart := (ht 0).1
  change w 1 ≤ (D.support u').val at hend
  change p.xi (D.support u').val - p.rho / 2 ≤ w 0 at hstart
  have hlt : (D.support u).val < (D.support u').val := hy.trans_le hend
  have hne : u' ≠ u := by intro he; subst u'; exact (lt_irrefl _ hlt)
  have hgap := hsep u' u hne (hu'.trans hu.symm)
  rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)] at hgap
  dsimp [CombParameters.xi] at hx hstart
  linarith [p.width_pos]

theorem not_interior_of_upper_empty (S : Set PlanePoint) (w : PlanePoint)
    (hempty : ∀ r : PlanePoint, w 1 < r 1 → r 0 = w 0 → r ∉ S) :
    w ∉ interior S := by
  intro hi
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  let r : PlanePoint := ![w 0, w 1 + ε / 2]
  have hdist : dist r w ≤ ε / 2 := by
    apply (dist_pi_le_iff (by linarith : 0 ≤ ε / 2)).mpr
    intro j
    fin_cases j
    · change dist (w 0) (w 0) ≤ ε / 2
      rw [dist_self]
      linarith
    · change |w 1 + ε / 2 - w 1| ≤ ε / 2
      rw [show w 1 + ε / 2 - w 1 = ε / 2 by ring,
        abs_of_nonneg (by linarith : 0 ≤ ε / 2)]
  have hr : r ∈ Metric.ball w ε := lt_of_le_of_lt hdist (by linarith)
  exact hempty r (by dsimp [r]; linarith) rfl (interior_subset (hb hr))

def xzSegment (u v : V) : ContactSegment .x .z where
  box := {
    lo := fun a => match a with
      | .x => (D.support u).val
      | .y => p.eta (D.support u).val - p.rho / 2
      | .z => (D.support v).val
    hi := fun a => match a with
      | .x => (D.support u).val
      | .y => p.eta (D.support u).val + p.rho / 2
      | .z => (D.support v).val
    ordered := by intro a; cases a <;> dsimp <;> linarith [p.width_pos] }
  transverse := by decide
  flat_first := rfl
  flat_second := rfl
  positive := by
    intro a hax haz
    cases a
    · exact (hax rfl).elim
    · dsimp; linarith [p.width_pos]
    · exact (haz rfl).elim

def yzSegment (u v : V) : ContactSegment .y .z where
  box := {
    lo := fun a => match a with
      | .x => p.xi (D.support u).val - p.rho / 2
      | .y => (D.support u).val
      | .z => (D.support v).val
    hi := fun a => match a with
      | .x => p.xi (D.support u).val + p.rho / 2
      | .y => (D.support u).val
      | .z => (D.support v).val
    ordered := by intro a; cases a <;> dsimp <;> linarith [p.width_pos] }
  transverse := by decide
  flat_first := rfl
  flat_second := rfl
  positive := by
    intro a hay haz
    cases a
    · dsimp; linarith [p.width_pos]
    · exact (hay rfl).elim
    · exact (haz rfl).elim

theorem mem_xzSegment (u v : V) (w : Point) :
    w ∈ (D.xzSegment u v).box.closed ↔
      w .x = (D.support u).val ∧ w .z = (D.support v).val ∧
        p.eta (D.support u).val - p.rho / 2 ≤ w .y ∧
        w .y ≤ p.eta (D.support u).val + p.rho / 2 := by
  constructor
  · intro hw
    exact ⟨le_antisymm (hw .x).2 (hw .x).1,
      le_antisymm (hw .z).2 (hw .z).1, hw .y⟩
  · rintro ⟨hx, hz, hy⟩ a
    cases a
    · change (D.support u).val ≤ w .x ∧ w .x ≤ (D.support u).val
      simp [hx]
    · exact hy
    · change (D.support v).val ≤ w .z ∧ w .z ≤ (D.support v).val
      simp [hz]

theorem mem_yzSegment (u v : V) (w : Point) :
    w ∈ (D.yzSegment u v).box.closed ↔
      w .y = (D.support u).val ∧ w .z = (D.support v).val ∧
        p.xi (D.support u).val - p.rho / 2 ≤ w .x ∧
        w .x ≤ p.xi (D.support u).val + p.rho / 2 := by
  constructor
  · intro hw
    exact ⟨le_antisymm (hw .y).2 (hw .y).1,
      le_antisymm (hw .z).2 (hw .z).1, hw .x⟩
  · rintro ⟨hy, hz, hx⟩ a
    cases a
    · exact hx
    · change (D.support u).val ≤ w .y ∧ w .y ≤ (D.support u).val
      simp [hy]
    · change (D.support v).val ≤ w .z ∧ w .z ≤ (D.support v).val
      simp [hz]

theorem xz_oriented_contact (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .x) (hv : color v = .z) (huv : G.Adj u v) :
    OrientedSegmentContact .x .z (D.support u).val (D.support v).val
      (D.profile u) (D.profile v) := by
  have he : polygonSet .x (D.support u).val (D.profile u) ∩
      polygonSet .z (D.support v).val (D.profile v) = (D.xzSegment u v).box.closed := by
    ext w
    rw [D.xz_mem_inter_iff hsep u v hu hv w, D.mem_xzSegment u v w]
    simp only [huv, true_and]
  refine ⟨D.xzSegment u v, he, ?_, ?_⟩
  · intro w hw
    obtain ⟨hx, hz, hlo, hhi⟩ := (D.mem_xzSegment u v w).mp hw
    refine ⟨hx, interior_mono (D.tooth_subset_profile u v huv) ?_⟩
    have ht : Axis.x.project w ∈ interior (p.xXZ (D.support u).val
        (D.support v).val (D.support u).property).closed := by
      rw [CombParameters.xXZ, mem_combRect_interior]
      change ((p.eta (D.support u).val - p.rho < w .y ∧ w .y < -4 * p.R + p.rho) ∧
        ((D.support v).val - p.rho < w .z ∧ w .z < (D.support v).val + p.rho))
      rw [hz]
      have ha := p.support_bounds (D.support u).property
      dsimp [CombParameters.eta] at hlo hhi ⊢
      constructor <;> constructor <;> linarith [p.radius, p.width_pos]
    simpa [tooth, hu, hv] using ht
  · intro w hw
    obtain ⟨hx, hz, hy⟩ := (D.mem_xzSegment u v w).mp hw
    have hm : Axis.z.project w ∈ (D.profile v).carrier := by
      have hi := (D.xz_mem_inter_iff hsep u v hu hv w).mpr ⟨huv, hx, hz, hy⟩
      exact hi.2.2
    have hn : Axis.z.project w ∉ interior (D.profile v).carrier := by
      apply not_interior_of_left_empty
      intro r hr0 hr1
      apply D.z_left_of_target_empty hsep u v hu hv r
      · change r 0 < w .x at hr0
        simpa only [hx] using hr0
      · change r 1 = w .y at hr1
        simpa only [hr1] using hy.1
    refine ⟨hz, ?_⟩
    have hc : IsClosed (D.profile v).carrier :=
      (BlockTwoNormalCycle.profileSet_compact (D.profile v).rectangles).isClosed
    change Axis.z.project w ∈ closure (D.profile v).carrier \ interior (D.profile v).carrier
    rw [hc.closure_eq]
    exact ⟨hm, hn⟩

theorem yz_oriented_contact (hsep : D.CapSupportSeparation)
    (u v : V) (hu : color u = .y) (hv : color v = .z) (huv : G.Adj u v) :
    OrientedSegmentContact .y .z (D.support u).val (D.support v).val
      (D.profile u) (D.profile v) := by
  have he : polygonSet .y (D.support u).val (D.profile u) ∩
      polygonSet .z (D.support v).val (D.profile v) = (D.yzSegment u v).box.closed := by
    ext w
    rw [D.yz_mem_inter_iff hsep u v hu hv w, D.mem_yzSegment u v w]
    simp only [huv, true_and]
  refine ⟨D.yzSegment u v, he, ?_, ?_⟩
  · intro w hw
    obtain ⟨hy, hz, hlo, hhi⟩ := (D.mem_yzSegment u v w).mp hw
    refine ⟨hy, interior_mono (D.tooth_subset_profile u v huv) ?_⟩
    have ht : Axis.y.project w ∈ interior (p.yYZ (D.support u).val
        (D.support v).val (D.support u).property).closed := by
      rw [CombParameters.yYZ, mem_combRect_interior]
      change ((4 * p.R - p.rho < w .x ∧ w .x < p.xi (D.support u).val + p.rho) ∧
        ((D.support v).val - p.rho < w .z ∧ w .z < (D.support v).val + p.rho))
      rw [hz]
      have hb := p.support_bounds (D.support u).property
      dsimp [CombParameters.xi] at hlo hhi ⊢
      constructor <;> constructor <;> linarith [p.radius, p.width_pos]
    simpa [tooth, hu, hv] using ht
  · intro w hw
    obtain ⟨hy, hz, hx⟩ := (D.mem_yzSegment u v w).mp hw
    have hm : Axis.z.project w ∈ (D.profile v).carrier := by
      have hi := (D.yz_mem_inter_iff hsep u v hu hv w).mpr ⟨huv, hy, hz, hx⟩
      exact hi.2.2
    have hn : Axis.z.project w ∉ interior (D.profile v).carrier := by
      apply not_interior_of_upper_empty
      intro r hr1 hr0
      apply D.z_above_target_empty hsep u v hu hv r
      · change w .y < r 1 at hr1
        simpa only [hy] using hr1
      · change r 0 = w .x at hr0
        simpa only [hr0] using hx.2
    refine ⟨hz, ?_⟩
    have hc : IsClosed (D.profile v).carrier :=
      (BlockTwoNormalCycle.profileSet_compact (D.profile v).rectangles).isClosed
    change Axis.z.project w ∈ closure (D.profile v).carrier \ interior (D.profile v).carrier
    rw [hc.closure_eq]
    exact ⟨hm, hn⟩

#print axioms xz_mem_inter_iff
#print axioms yz_mem_inter_iff
#print axioms xz_nonedge_disjoint
#print axioms yz_nonedge_disjoint
#print axioms xz_intersection_eq
#print axioms yz_intersection_eq
#print axioms xz_oriented_contact
#print axioms yz_oriented_contact

end Conj1.LetterA.GraphCombData

end
