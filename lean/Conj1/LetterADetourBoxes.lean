import Conj1.LetterADetourFinite
import Conj1.LetterAParameters

/-! Complement paths for finitely many disjoint rectangles, allowing degenerate
rectangles (in particular axis-parallel obstacle intervals and points). -/

noncomputable section

namespace Conj1.LetterA.Detour

structure ClosedBox where
  lo : PlanePoint
  hi : PlanePoint
  ordered : ∀ j, lo j ≤ hi j

def ClosedBox.carrier (b : ClosedBox) : Set PlanePoint :=
  {x | ∀ j, b.lo j ≤ x j ∧ x j ≤ b.hi j}

def ClosedBox.center (b : ClosedBox) : PlanePoint := fun j => (b.lo j + b.hi j) / 2

theorem ClosedBox.center_mem (b : ClosedBox) : b.center ∈ b.carrier := by
  intro j
  dsimp [ClosedBox.center]
  constructor <;> linarith [b.ordered j]

def ClosedBox.enlarge (b : ClosedBox) (ε : ℝ) (hε : 0 < ε) : Rect where
  lo j := b.lo j - ε
  hi j := b.hi j + ε
  positive j := by linarith [b.ordered j]

theorem ClosedBox.disjoint_iff_gap (b c : ClosedBox) :
    Disjoint b.carrier c.carrier ↔ ∃ j, b.hi j < c.lo j ∨ c.hi j < b.lo j := by
  constructor
  · intro hd
    by_contra hn
    simp only [not_exists, not_or, not_lt] at hn
    let x : PlanePoint := fun j => max (b.lo j) (c.lo j)
    have hb : x ∈ b.carrier := fun j =>
      ⟨le_max_left _ _, max_le (b.ordered j) (hn j).1⟩
    have hc : x ∈ c.carrier := fun j =>
      ⟨le_max_right _ _, max_le (hn j).2 (c.ordered j)⟩
    exact Set.disjoint_left.mp hd hb hc
  · rintro ⟨j, hg | hg⟩
    · apply Set.disjoint_left.mpr
      intro x hx hy
      linarith [(hx j).2, (hy j).1]
    · apply Set.disjoint_left.mpr
      intro x hx hy
      linarith [(hx j).1, (hy j).2]

def rectCenter (r : Rect) : PlanePoint := fun j => (r.lo j + r.hi j) / 2
def rectRadius (r : Rect) : PlanePoint := fun j => (r.hi j - r.lo j) / 2

theorem rectRadius_pos (r : Rect) (j : Fin 2) : 0 < rectRadius r j := by
  dsimp [rectRadius]
  linarith [r.positive j]

/-- Ambient affine chart sending a rectangle to the closed unit sup-norm ball. -/
def rectChart (r : Rect) : PlanePoint ≃ₜ PlanePoint where
  toFun x j := (x j - rectCenter r j) / rectRadius r j
  invFun x j := rectCenter r j + rectRadius r j * x j
  left_inv x := by
    funext j
    dsimp
    field_simp [(rectRadius_pos r j).ne']
    <;> ring
  right_inv x := by
    funext j
    dsimp
    field_simp [(rectRadius_pos r j).ne']
    <;> ring
  continuous_toFun := by
    apply continuous_pi
    intro j
    exact ((continuous_apply j).sub continuous_const).div_const _
  continuous_invFun := by
    apply continuous_pi
    intro j
    exact continuous_const.add (continuous_const.mul (continuous_apply j))

theorem rectChart_norm_le_iff (r : Rect) (x : PlanePoint) :
    ‖rectChart r x‖ ≤ 1 ↔ x ∈ r.closed := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  constructor
  · intro h j
    have hj := abs_le.mp (show |(x j - rectCenter r j) / rectRadius r j| ≤ 1 from h j)
    have hl := (le_div_iff₀ (rectRadius_pos r j)).mp hj.1
    have hu := (div_le_iff₀ (rectRadius_pos r j)).mp hj.2
    dsimp [rectCenter, rectRadius] at hl hu
    constructor <;> linarith
  · intro h j
    change |(x j - rectCenter r j) / rectRadius r j| ≤ 1
    apply abs_le.mpr
    constructor
    · apply (le_div_iff₀ (rectRadius_pos r j)).mpr
      dsimp [rectCenter, rectRadius]
      linarith [(h j).1]
    · apply (div_le_iff₀ (rectRadius_pos r j)).mpr
      dsimp [rectCenter, rectRadius]
      linarith [(h j).2]

theorem ClosedBox.enlarge_chart_strict (b : ClosedBox) (ε : ℝ) (hε : 0 < ε)
    (x : PlanePoint) (hx : x ∈ b.carrier) : ‖rectChart (b.enlarge ε hε) x‖ < 1 := by
  rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
  intro j
  change |(x j - rectCenter (b.enlarge ε hε) j) / rectRadius (b.enlarge ε hε) j| < 1
  apply abs_lt.mpr
  constructor
  · apply (lt_div_iff₀ (rectRadius_pos _ j)).mpr
    dsimp [rectCenter, rectRadius, ClosedBox.enlarge]
    linarith [(hx j).1]
  · apply (div_lt_iff₀ (rectRadius_pos _ j)).mpr
    dsimp [rectCenter, rectRadius, ClosedBox.enlarge]
    linarith [(hx j).2]

/-- Each possibly degenerate rectangle has an explicit detour supported in an
arbitrarily small positive rectangular enlargement. -/
def ClosedBox.localPush (b : ClosedBox) (ε : ℝ) (hε : 0 < ε) :
    LocalPush b.carrier (b.enlarge ε hε).closed where
  center := (rectChart (b.enlarge ε hε)).symm 0
  center_mem := by
    have he : (rectChart (b.enlarge ε hε)).symm 0 = b.center := by
      funext j
      change rectCenter (b.enlarge ε hε) j + rectRadius (b.enlarge ε hε) j * 0 =
        (b.lo j + b.hi j) / 2
      dsimp [rectCenter, ClosedBox.enlarge]
      ring
    rw [he]
    exact b.center_mem
  subset := by
    intro x hx j
    change b.lo j - ε ≤ x j ∧ x j ≤ b.hi j + ε
    constructor <;> linarith [(hx j).1, (hx j).2]
  map := ambientPush (rectChart (b.enlarge ε hε)) 1
  continuous := ambientPush_continuousOn _ 1
  avoids := by
    intro x hx hm
    let H := rectChart (b.enlarge ε hε)
    have hn : H x ≠ 0 := fun he => hx (by rw [← he, H.symm_apply_apply])
    have hge : 1 ≤ ‖radialPush 1 (H x)‖ := by
      rw [radialPush_norm 1 (H x) hn]
      exact le_max_right _ _
    have hlt := b.enlarge_chart_strict ε hε _ hm
    change ‖H (H.symm (radialPush 1 (H x)))‖ < 1 at hlt
    rw [H.apply_symm_apply] at hlt
    exact (not_lt_of_ge hge) hlt
  fixed := by
    intro x hx
    let H := rectChart (b.enlarge ε hε)
    have hgt : 1 < ‖H x‖ := lt_of_not_ge (fun he => hx ((rectChart_norm_le_iff _ _).mp he))
    have hn : H x ≠ 0 := by
      intro he
      rw [he, norm_zero] at hgt
      norm_num at hgt
    change H.symm (radialPush 1 (H x)) = x
    rw [radialPush_fixed 1 (H x) hgt.le hn, H.symm_apply_apply]
  mapsWithin := by
    intro x hx hm
    let H := rectChart (b.enlarge ε hε)
    have hn : H x ≠ 0 := fun he => hx (by rw [← he, H.symm_apply_apply])
    apply (rectChart_norm_le_iff _ _).mp
    change ‖H (H.symm (radialPush 1 (H x)))‖ ≤ 1
    rw [H.apply_symm_apply]
    exact radialPush_local 1 (H x) hn ((rectChart_norm_le_iff _ _).mpr hm)

#print axioms ClosedBox.disjoint_iff_gap
#print axioms rectChart_norm_le_iff
#print axioms ClosedBox.localPush

end Conj1.LetterA.Detour

end
