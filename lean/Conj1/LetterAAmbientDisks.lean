import Conj1.LetterADetourFinite
import Conj1.LetterAGuards
import Conj1.LetterAFreeTerminals

/-! Complement paths for a finite disjoint family of individually embedded
ambient disks. The charts need not be restrictions of one common homeomorphism.
All larger protecting disks are constructed from compact clearances. -/

noncomputable section

namespace Conj1.LetterA.Detour

theorem ambientBall_eq_image (h : PlanePoint ≃ₜ PlanePoint) (r : ℝ) :
    ambientBall h r = h.symm '' Metric.closedBall (0 : PlanePoint) r := by
  ext x
  constructor
  · intro hx
    exact ⟨h x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx,
      h.symm_apply_apply x⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [ambientBall, Metric.mem_closedBall, dist_zero_right] using hz

theorem ambientBall_compact (h : PlanePoint ≃ₜ PlanePoint) (r : ℝ) :
    IsCompact (ambientBall h r) := by
  rw [ambientBall_eq_image]
  exact (isCompact_closedBall (0 : PlanePoint) r).image h.symm.continuous

/-- Every open neighbourhood of the closed unit ball contains a slightly
larger closed concentric ball. The proof constructs the radial comparison
point, so no compactness of an unbounded surrounding region is required. -/
theorem exists_larger_ball {U : Set PlanePoint} (hU : IsOpen U)
    (hsub : Metric.closedBall (0 : PlanePoint) 1 ⊆ U) :
    ∃ R : ℝ, 1 < R ∧ Metric.closedBall (0 : PlanePoint) R ⊆ U := by
  obtain ⟨δ, hδ, hg⟩ := compact_guard_margin
    (isCompact_closedBall (0 : PlanePoint) 1) hU hsub
  let R : ℝ := 1 + δ / 2
  have hR : 1 < R := by dsimp [R]; linarith
  have hR0 : 0 < R := lt_trans zero_lt_one hR
  have hi : 0 < R⁻¹ := inv_pos.mpr hR0
  have hi1 : R⁻¹ ≤ 1 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hR0).mpr (by linarith)
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  let q : PlanePoint := R⁻¹ • z
  have hq : q ∈ Metric.closedBall (0 : PlanePoint) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right]
    change ‖R⁻¹ • z‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi]
    calc R⁻¹ * ‖z‖ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hn hi.le
      _ = 1 := inv_mul_cancel₀ hR0.ne'
  have he : z - q = (1 - R⁻¹) • z := by dsimp [q]; module
  have hd : dist z q ≤ R - 1 := by
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi1)]
    calc (1 - R⁻¹) * ‖z‖ ≤ (1 - R⁻¹) * R :=
        mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hi1)
      _ = R - 1 := by rw [sub_mul, one_mul, inv_mul_cancel₀ hR0.ne']
  apply hg q hq z
  dsimp [R] at hd
  linarith

/-- The larger support is obtained from the actual chart of each disk. -/
theorem ambientBall_enlarge_inside (h : PlanePoint ≃ₜ PlanePoint)
    {U : Set PlanePoint} (hU : IsOpen U) (hsub : ambientBall h 1 ⊆ U) :
    ∃ R : ℝ, 1 < R ∧ ambientBall h R ⊆ U := by
  have hopen : IsOpen (h '' U) := h.isOpenMap U hU
  have hunit : Metric.closedBall (0 : PlanePoint) 1 ⊆ h '' U := by
    intro z hz
    refine ⟨h.symm z, hsub ?_, h.apply_symm_apply z⟩
    simpa [ambientBall, Metric.mem_closedBall, dist_zero_right] using hz
  obtain ⟨R, hR, hinside⟩ := exists_larger_ball hopen hunit
  refine ⟨R, hR, ?_⟩
  intro x hx
  have hm : h x ∈ h '' U := hinside (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
  obtain ⟨y, hy, he⟩ := hm
  exact h.injective he ▸ hy

def openNear (r : ℝ) (K : Set PlanePoint) : Set PlanePoint :=
  ⋃ p ∈ K, Metric.ball p r

theorem openNear_isOpen (r : ℝ) (K : Set PlanePoint) : IsOpen (openNear r K) :=
  isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))

theorem mem_openNear {r : ℝ} {K : Set PlanePoint} {x : PlanePoint} :
    x ∈ openNear r K ↔ ∃ p ∈ K, dist x p < r := by
  simp [openNear, Metric.mem_ball]

theorem subset_openNear {r : ℝ} (hr : 0 < r) (K : Set PlanePoint) : K ⊆ openNear r K := by
  intro x hx
  exact mem_openNear.mpr ⟨x, hx, by simpa using hr⟩

theorem finite_compact_neighbourhoods {I : Type*} [Fintype I]
    (K : I → Set PlanePoint) (hK : ∀ i, IsCompact (K i))
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (x y : PlanePoint) (hx : ∀ i, x ∉ K i) (hy : ∀ i, y ∉ K i) :
    ∃ U : I → Set PlanePoint,
      (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (∀ i, x ∉ U i) ∧ (∀ i, y ∉ U i) := by
  classical
  let E := {ij : I × I // ij.1 ≠ ij.2}
  have hex (e : E) := compact_closed_clearance (hK e.val.1) (hK e.val.2).isClosed
    (hd e.val.1 e.val.2 e.property)
  choose d hdpos hgap using hex
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hdpos
  have hpx (i : I) := compact_closed_clearance (hK i) isClosed_singleton
    (show Disjoint (K i) {x} from Set.disjoint_left.mpr (fun p hp he => hx i (he ▸ hp)))
  choose dx hdx hdistx using hpx
  obtain ⟨δx, hδx, hminx⟩ := BlockTwoNormalCycle.finite_positive_lower_bound dx hdx
  have hpy (i : I) := compact_closed_clearance (hK i) isClosed_singleton
    (show Disjoint (K i) {y} from Set.disjoint_left.mpr (fun p hp he => hy i (he ▸ hp)))
  choose dy hdy hdisty using hpy
  obtain ⟨δy, hδy, hminy⟩ := BlockTwoNormalCycle.finite_positive_lower_bound dy hdy
  let ε := min δ (min δx δy) / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  have heδ : 2 * ε < δ := by
    have hm := min_le_left δ (min δx δy)
    dsimp [ε]
    linarith
  have heδx : ε < δx := by
    have hm := (min_le_right δ (min δx δy)).trans (min_le_left δx δy)
    dsimp [ε]
    linarith
  have heδy : ε < δy := by
    have hm := (min_le_right δ (min δx δy)).trans (min_le_right δx δy)
    dsimp [ε]
    linarith
  refine ⟨fun i => openNear ε (K i), fun i => openNear_isOpen _ _,
    fun i => subset_openNear hε _, ?_, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    obtain ⟨p, hp, hzp⟩ := mem_openNear.mp hzi
    obtain ⟨q, hq, hzq⟩ := mem_openNear.mp hzj
    have hg := (hmin ⟨(i, j), hij⟩).trans (hgap ⟨(i, j), hij⟩ p hp q hq)
    have ht := dist_triangle p z q
    rw [dist_comm p z] at ht
    linarith
  · intro i hi
    obtain ⟨p, hp, hxp⟩ := mem_openNear.mp hi
    have hg := (hminx i).trans (hdistx i p hp x rfl)
    rw [dist_comm p x] at hg
    linarith
  · intro i hi
    obtain ⟨p, hp, hyp⟩ := mem_openNear.mp hi
    have hg := (hminy i).trans (hdisty i p hp y rfl)
    rw [dist_comm p y] at hg
    linarith

/- -/
theorem joinedIn_disjoint_ambient_disks {I : Type*} [Fintype I]
    (h : I → PlanePoint ≃ₜ PlanePoint)
    (hd : ∀ i j, i ≠ j → Disjoint (ambientBall (h i) 1) (ambientBall (h j) 1))
    (x y : PlanePoint)
    (hx : x ∉ ⋃ i, ambientBall (h i) 1) (hy : y ∉ ⋃ i, ambientBall (h i) 1) :
    JoinedIn (⋃ i, ambientBall (h i) 1)ᶜ x y := by
  obtain ⟨U, hU, hKU, hUU, hxU, hyU⟩ := finite_compact_neighbourhoods
    (fun i => ambientBall (h i) 1) (fun i => ambientBall_compact (h i) 1) hd x y
    (fun i hi => hx (Set.mem_iUnion.mpr ⟨i, hi⟩))
    (fun i hi => hy (Set.mem_iUnion.mpr ⟨i, hi⟩))
  choose R hR hsub using (fun i => ambientBall_enlarge_inside (h i) (hU i) (hKU i))
  apply joinedIn_ambient_disks_complement h (fun _ => 1) R (fun _ => zero_le_one) hR
  · intro i j hij
    exact (hUU i j hij).mono (hsub i) (hsub j)
  · intro i
    exact lt_of_not_ge (fun hi => hxU i (hsub i hi))
  · intro i
    exact lt_of_not_ge (fun hi => hyU i (hsub i hi))

theorem disjoint_ambient_disks_complement_pathConnected {I : Type*} [Fintype I]
    (h : I → PlanePoint ≃ₜ PlanePoint)
    (hd : ∀ i j, i ≠ j → Disjoint (ambientBall (h i) 1) (ambientBall (h j) 1)) :
    IsPathConnected (⋃ i, ambientBall (h i) 1)ᶜ := by
  classical
  have hcompact : IsCompact (⋃ i, ambientBall (h i) 1) :=
    isCompact_iUnion (fun i => ambientBall_compact (h i) 1)
  obtain ⟨r, hr, _, _⟩ := exists_free_terminal_rectangles (I := Unit)
    (⋃ i, ambientBall (h i) 1) hcompact (fun _ => ∅)
  let z : PlanePoint := (r ()).lo
  have hz : z ∉ ⋃ i, ambientBall (h i) 1 := by
    intro hm
    exact Set.disjoint_left.mp (hr ())
      (show z ∈ (r ()).closed from fun j => ⟨le_rfl, (r ()).positive j |>.le⟩) hm
  apply isPathConnected_iff.mpr
  exact ⟨⟨z, hz⟩, fun x hx y hy => joinedIn_disjoint_ambient_disks h hd x y hx hy⟩

#print axioms ambientBall_compact
#print axioms ambientBall_enlarge_inside
#print axioms finite_compact_neighbourhoods
#print axioms joinedIn_disjoint_ambient_disks
#print axioms disjoint_ambient_disks_complement_pathConnected

end Conj1.LetterA.Detour

end
