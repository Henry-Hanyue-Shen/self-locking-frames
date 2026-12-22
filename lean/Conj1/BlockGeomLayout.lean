import Mathlib

/- -/

namespace Conj1
namespace BlockGeom

/-- The single left-half-space stretch used for both Y and Z. -/
noncomputable def leftStretch (L lam x : ℝ) : ℝ :=
  if x ≤ L then L + lam * (x - L) else x

theorem leftStretch_of_le {L lam x : ℝ} (hx : x ≤ L) :
    leftStretch L lam x = L + lam * (x - L) := by
  simp [leftStretch, hx]

theorem leftStretch_of_ge {L lam x : ℝ} (hx : L ≤ x) :
    leftStretch L lam x = x := by
  by_cases h : x ≤ L
  · have he : x = L := le_antisymm h hx
    subst x
    simp [leftStretch]
  · simp [leftStretch, h]

theorem leftStretch_le_self {L lam x : ℝ} (hlam : 1 ≤ lam) :
    leftStretch L lam x ≤ x := by
  by_cases hx : x ≤ L
  · rw [leftStretch_of_le hx]
    nlinarith
  · rw [leftStretch_of_ge (le_of_not_ge hx)]

theorem leftStretch_strictMono {L lam : ℝ} (hlam : 0 < lam) :
    StrictMono (leftStretch L lam) := by
  intro x y hxy
  by_cases hx : x ≤ L <;> by_cases hy : y ≤ L
  · rw [leftStretch_of_le hx, leftStretch_of_le hy]
    nlinarith
  · rw [leftStretch_of_le hx, leftStretch_of_ge (le_of_not_ge hy)]
    have := mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hx)
    linarith
  · exact (hx (le_trans hxy.le hy)).elim
  · rw [leftStretch_of_ge (le_of_not_ge hx), leftStretch_of_ge (le_of_not_ge hy)]
    exact hxy

/-- A negative displacement in the affine half-space pulls back EXACTLY.
This does not assert conjugacy of general rigid translations. -/
theorem leftStretch_sub {L lam x t : ℝ} (hlam : 0 < lam)
    (hx : x ≤ L) (ht : 0 ≤ t) :
    leftStretch L lam x - t = leftStretch L lam (x - t / lam) := by
  have hdiv : 0 ≤ t / lam := div_nonneg ht hlam.le
  rw [leftStretch_of_le hx, leftStretch_of_le (by linarith)]
  field_simp [ne_of_gt hlam]
  <;> ring

theorem scaled_prefix_bound {lam delta t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) (htop : t ≤ lam * delta) :
    0 ≤ t / lam ∧ t / lam ≤ delta := by
  constructor
  · exact div_nonneg ht hlam.le
  · apply (div_le_iff₀ hlam).mpr
    nlinarith

theorem stretch_left_gap {L lam rho x y : ℝ} (hlam : 0 ≤ lam)
    (hx : x ≤ L) (hy : y ≤ L) (hgap : x + rho ≤ y) :
    leftStretch L lam x + lam * rho ≤ leftStretch L lam y := by
  rw [leftStretch_of_le hx, leftStretch_of_le hy]
  nlinarith

/-- The filled boundary point, not merely initial disjointness, supplies
the gap in the mixed left/right case of the partial expansion lemma. -/
theorem stretch_cross_gap {L lam rho x y : ℝ} (hlam : 0 ≤ lam)
    (hrho : 0 ≤ rho) (hgap : x + rho ≤ L) (hy : L ≤ y) :
    leftStretch L lam x + lam * rho ≤ leftStretch L lam y := by
  have hx : x ≤ L := by linarith
  rw [leftStretch_of_le hx, leftStretch_of_ge hy]
  nlinarith

/-- A complete, closed horizontal sweep stays disjoint once its length is
strictly smaller than the stretched fibre gap. -/
theorem slide_ne_of_gap {a b lam rho delta t : ℝ} (hlam : 0 < lam)
    (hdelta : delta < rho) (ht : 0 ≤ t) (htop : t ≤ lam * delta)
    (hgap : a + lam * rho ≤ b ∨ b + lam * rho ≤ a) : a - t ≠ b := by
  have hlen : lam * delta < lam * rho := mul_lt_mul_of_pos_left hdelta hlam
  rcases hgap with hgap | hgap <;> intro heq <;> linarith

/-- Ordered fibre version of the envelope expansion lemma. The hypotheses
are ordinary pointwise gap, boundary filling, and disjoint right fibres.
In particular, the desired stretched separation is a conclusion. -/
theorem stretched_ordered_fibre_gap {A B : Set (ℝ × ℝ)} {L lam rho : ℝ}
    (hlam : 0 ≤ lam) (hrho : 0 ≤ rho)
    (hgap : ∀ p ∈ A, ∀ q ∈ B, p.2 = q.2 → rho ≤ |p.1 - q.1|)
    (hfillB : ∀ q ∈ B, L ≤ q.1 → (L, q.2) ∈ B)
    (hright : ∀ p ∈ A, ∀ q ∈ B, p.2 = q.2 → ¬ (L ≤ p.1 ∧ L ≤ q.1))
    {p q : ℝ × ℝ} (hp : p ∈ A) (hq : q ∈ B)
    (hfibre : p.2 = q.2) (horder : p.1 ≤ q.1) :
    leftStretch L lam p.1 + lam * rho ≤ leftStretch L lam q.1 := by
  have hpL : p.1 ≤ L := by
    by_contra h
    have hLp : L ≤ p.1 := le_of_not_ge h
    exact hright p hp q hq hfibre ⟨hLp, hLp.trans horder⟩
  by_cases hqL : q.1 ≤ L
  · have h := hgap p hp q hq hfibre
    rw [abs_of_nonpos (sub_nonpos.mpr horder)] at h
    exact stretch_left_gap hlam hpL hqL (by linarith)
  · have hLq : L ≤ q.1 := le_of_not_ge hqL
    have hb := hfillB q hq hLq
    have h := hgap p hp (L, q.2) hb hfibre
    change rho ≤ |p.1 - L| at h
    rw [abs_of_nonpos (sub_nonpos.mpr hpL)] at h
    exact stretch_cross_gap hlam hrho (by linarith) hLq

theorem stretched_fibre_gap {A B : Set (ℝ × ℝ)} {L lam rho : ℝ}
    (hlam : 0 ≤ lam) (hrho : 0 ≤ rho)
    (hgap : ∀ p ∈ A, ∀ q ∈ B, p.2 = q.2 → rho ≤ |p.1 - q.1|)
    (hfillA : ∀ p ∈ A, L ≤ p.1 → (L, p.2) ∈ A)
    (hfillB : ∀ q ∈ B, L ≤ q.1 → (L, q.2) ∈ B)
    (hright : ∀ p ∈ A, ∀ q ∈ B, p.2 = q.2 → ¬ (L ≤ p.1 ∧ L ≤ q.1))
    {p q : ℝ × ℝ} (hp : p ∈ A) (hq : q ∈ B) (hfibre : p.2 = q.2) :
    leftStretch L lam p.1 + lam * rho ≤ leftStretch L lam q.1 ∨
    leftStretch L lam q.1 + lam * rho ≤ leftStretch L lam p.1 := by
  rcases le_total p.1 q.1 with hpq | hqp
  · exact Or.inl (stretched_ordered_fibre_gap hlam hrho hgap hfillB hright
      hp hq hfibre hpq)
  · right
    apply stretched_ordered_fibre_gap hlam hrho (A := B) (B := A)
      (hfillB := hfillA) (p := q) (q := p) (hp := hq) (hq := hp)
      (hfibre := hfibre.symm) (horder := hqp)
    · intro v hv w hw heq
      simpa only [abs_sub_comm] using hgap w hw v hv heq.symm
    · intro v hv w hw heq hboth
      exact hright w hw v hv heq.symm ⟨hboth.2, hboth.1⟩

noncomputable def stretch2 (L lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (leftStretch L lam p.1, p.2)
def slide2 (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 - t, p.2)

/-- Entire closed envelopes, not just interiors, are disjoint at EVERY
time in the long first segment. This is usable for both Y and Z. -/
theorem stretched_envelopes_disjoint_during_slide {A B : Set (ℝ × ℝ)}
    {L lam rho delta t : ℝ} (hlam : 0 < lam) (hrho : 0 ≤ rho)
    (hdelta : delta < rho) (ht : 0 ≤ t) (htop : t ≤ lam * delta)
    (hgap : ∀ p ∈ A, ∀ q ∈ B, p.2 = q.2 → rho ≤ |p.1 - q.1|)
    (hfillA : ∀ p ∈ A, L ≤ p.1 → (L, p.2) ∈ A)
    (hfillB : ∀ q ∈ B, L ≤ q.1 → (L, q.2) ∈ B)
    (hright : ∀ p ∈ A, ∀ q ∈ B, p.2 = q.2 → ¬ (L ≤ p.1 ∧ L ≤ q.1)) :
    Disjoint ((fun p => slide2 t (stretch2 L lam p)) '' A) (stretch2 L lam '' B) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
  have hfibre : p.2 = q.2 := (congrArg Prod.snd heq).symm
  have hcoord : leftStretch L lam p.1 - t = leftStretch L lam q.1 :=
    (congrArg Prod.fst heq).symm
  exact slide_ne_of_gap hlam hdelta ht htop
    (stretched_fibre_gap hlam.le hrho hgap hfillA hfillB hright hp hq hfibre) hcoord

/-- Finite positive constraints admit a common strictly smaller scale. -/
theorem finite_positive_margin (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x) :
    ∃ eps : ℝ, 0 < eps ∧ ∀ x ∈ s, eps < x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨eps, heps, hsmall⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    have hapos : 0 < a := hs a (Finset.mem_insert_self a s)
    refine ⟨min a eps / 2, by positivity, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with hxa | hx
    · subst x
      have : 0 < min a eps := lt_min hapos heps
      linarith [min_le_left a eps]
    · have := hsmall x hx
      have : 0 < min a eps := lt_min hapos heps
      linarith [min_le_right a eps]

/-- Repeated supports are excluded from the positive-gap set. This also
covers a singleton support value and an empty indexing type. -/
theorem finite_support_gap {I : Type*} [Fintype I] (c : I → ℝ) :
    ∃ gamma : ℝ, 0 < gamma ∧ ∀ i j, c i ≠ c j → gamma ≤ |c i - c j| := by
  classical
  let gaps : Finset ℝ :=
    ((Finset.univ : Finset (I × I)).image (fun ij => |c ij.1 - c ij.2|)).filter
      (fun x => 0 < x)
  obtain ⟨gamma, hg, hsmall⟩ := finite_positive_margin gaps
    (fun x hx => (Finset.mem_filter.mp hx).2)
  refine ⟨gamma, hg, ?_⟩
  intro i j hij
  apply (hsmall _ ?_).le
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, ?_⟩
  exact abs_pos.mpr (sub_ne_zero.mpr hij)

/-- One common h meets support, routing-clearance and fixed-window scales. -/
theorem exists_halfThickness {gamma rho : ℝ} (hg : 0 < gamma) (hr : 0 < rho) :
    ∃ h : ℝ, 0 < h ∧ h < 1 / 1000 ∧ 20 * h < gamma ∧ 1200 * h < rho := by
  let h : ℝ := min (min (gamma / 40) (rho / 2400)) (1 / 2000)
  have hh : 0 < h := by dsimp [h]; positivity
  have h1 : h ≤ gamma / 40 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h2 : h ≤ rho / 2400 :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h3 : h ≤ 1 / 2000 := min_le_right _ _
  exact ⟨h, hh, by linarith, by linarith, by linarith⟩

/-- The endpoint of the 5h lift avoids every stationary Z slab, including
equal supports. Bounds are strict: this proves closed-set separation. -/
theorem small_lift_separates {c d h gamma : ℝ} (hh : 0 < h)
    (hscale : 20 * h < gamma) (hgap : c ≠ d → gamma ≤ |c - d|) :
    c + 6 * h < d - h ∨ d + h < c + 4 * h := by
  by_cases heq : c = d
  · right
    linarith
  · have hg := hgap heq
    rcases lt_or_gt_of_ne heq with hcd | hdc
    · rw [abs_of_neg (sub_neg.mpr hcd)] at hg
      left
      linarith
    · right
      linarith

/-- Unequal supports are separated during the ENTIRE lift sweep. Equal
supports instead require the xy-projection argument. -/
theorem unequal_support_lift_sweep {c d h gamma t : ℝ} (hh : 0 < h)
    (hscale : 20 * h < gamma) (hne : c ≠ d) (hgap : gamma ≤ |c - d|)
    (ht : 0 ≤ t) (htop : t ≤ 5 * h) :
    c + h + t < d - h ∨ d + h < c - h + t := by
  rcases lt_or_gt_of_ne hne with hcd | hdc
  · rw [abs_of_neg (sub_neg.mpr hcd)] at hgap
    left
    linarith
  · rw [abs_of_pos (sub_pos.mpr hdc)] at hgap
    right
    linarith

theorem lift_stays_in_window {c h t z : ℝ} (hh : 0 < h)
    (hsmall : h < 1 / 1000) (ht : 0 ≤ t) (htop : t ≤ 5 * h)
    (hzlo : c - h ≤ z) (hzhi : z ≤ c + h) :
    c - 1 / 2 < z + t ∧ z + t < c + 1 / 2 := by
  constructor <;> linarith

theorem normal_prefix_pos {a A h : ℝ} (ha : a ≤ A) (hh : 0 < h) :
    0 < A - a + 5 * h := by linarith

theorem normal_prefix_end (a A h : ℝ) :
    a - h + (A - a + 5 * h) = A + 4 * h ∧
    a + h + (A - a + 5 * h) = A + 6 * h := by
  constructor <;> ring

theorem negative_prefix_left {aMin aMax h x : ℝ} (hsmall : h < 1 / 4)
    (hx : x ≤ aMax + 3 * h) :
    x - (aMax - aMin + 1) < aMin - h := by linarith

theorem long_prefix_pos {aMin aMax : ℝ} (ha : aMin ≤ aMax) :
    0 < aMax - aMin + 1 := by linarith

theorem stretch_factor_gt_one {aMin aMax h : ℝ} (ha : aMin ≤ aMax)
    (hh : 0 < h) (hsmall : h < 1 / 1000) :
    1 < (aMax - aMin + 1) / (12 * h) := by
  apply (lt_div_iff₀ (by positivity : 0 < 12 * h)).mpr
  linarith

theorem x_slab_in_identity_region {aMin a h x : ℝ}
    (ha : aMin ≤ a) (hsmall : h < 1 / 1000) (hx : a - h ≤ x) :
    aMin - 2 < x := by linarith

#print axioms finite_support_gap
#print axioms small_lift_separates
#print axioms leftStretch_sub

end BlockGeom
end Conj1
