import Mathlib
import Conj1.Model
import Conj1.GlueGeom

/-!
# Global cap motion and whole-front exclusion

Quantitative consequences used in ARBITRARY_CAP_DEPTH §§2--3 and
GENERAL_GLOBAL_REBUILD §§7--8. No cap ordering or separation of Z supports
is assumed. The geometric premise is separation of ALL final boxes in xy,
not merely separation of the cores. All real times on the infinite tails
are included. The front lemmas use Model.Side, including closed face edges.
-/

namespace Conj1
namespace GlueGeom

def CapDisplacement (Δ Θ : ℝ) (u : Point) : Prop :=
  -Δ ≤ u .x ∧ u .x ≤ 0 ∧ -Θ ≤ u .y ∧ u .y ≤ 0

theorem ordinary_cap_displacement (h Δ Θ : ℝ)
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) :
    ∀ u ∈ (zPath h Δ Θ hh hΔ hΘ).trace, CapDisplacement Δ Θ u := by
  apply path_safe
  · dsimp [CapDisplacement]
    constructor
    · linarith
    constructor
    · exact le_rfl
    constructor
    · linarith
    · exact le_rfl
  · change SegmentsSafe (CapDisplacement Δ Θ) 0
      [⟨.negX, Δ, hΔ⟩, ⟨.posZ, 5 * h, by positivity⟩, ⟨.negY, Θ, hΘ⟩]
    refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
    all_goals
      intro t ht htop
      dsimp only at htop
      simp only [CapDisplacement, AxisSegment.offset, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, reduceCtorEq, ite_true, ite_false, zero_add, add_zero, mul_zero,
        mul_one, mul_neg_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro t ht
    simp only [zPath, prefixEnd, AxisSegment.offset, CapDisplacement,
      Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, reduceCtorEq, ite_true, ite_false,
      zero_add, add_zero, mul_zero, mul_one, mul_neg_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem root_cap_displacement (h Δ Θ : ℝ)
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) :
    ∀ u ∈ (rootZPath h Δ Θ hh hΔ hΘ).trace, CapDisplacement Δ Θ u := by
  apply path_safe
  · dsimp [CapDisplacement]
    constructor
    · linarith
    constructor
    · exact le_rfl
    constructor
    · linarith
    · exact le_rfl
  · change SegmentsSafe (CapDisplacement Δ Θ) 0
      [⟨.posZ, 5 * h, by positivity⟩, ⟨.negX, Δ, hΔ⟩, ⟨.negY, Θ, hΘ⟩]
    refine ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩
    all_goals
      intro t ht htop
      dsimp only at htop
      simp only [CapDisplacement, AxisSegment.offset, Dir.displacement,
        Dir.vec, Dir.axis, Dir.sign, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply, reduceCtorEq, ite_true, ite_false, zero_add, add_zero, mul_zero,
        mul_one, mul_neg_one]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro t ht
    simp only [rootZPath, prefixEnd, AxisSegment.offset, CapDisplacement,
      Dir.displacement, Dir.vec, Dir.axis, Dir.sign, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, reduceCtorEq, ite_true, ite_false,
      zero_add, add_zero, mul_zero, mul_one, mul_neg_one]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- A margin in either tangent coordinate; no normal-coordinate restriction. -/
def TangentGap (a b : Box) (M : ℝ) : Prop :=
  ∃ i : Axis, i ≠ .z ∧ (a.hi i + M < b.lo i ∨ b.hi i + M < a.lo i)

theorem clear_of_tangentGap {a b : Box} {Δ Θ : ℝ} {u : Point}
    (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hgap : TangentGap a b (max Δ Θ)) (hu : CapDisplacement Δ Θ u) :
    BoxClear a b u := by
  obtain ⟨i, hi, hsep⟩ := hgap
  have hx : Δ ≤ max Δ Θ := le_max_left _ _
  have hy : Θ ≤ max Δ Θ := le_max_right _ _
  rcases hu with ⟨hux, hux', huy, huy'⟩
  refine ⟨i, ?_⟩
  cases i with
  | z => exact (hi rfl).elim
  | x => rcases hsep with hs | hs
         · left; linarith
         · right; linarith
  | y => rcases hsep with hs | hs
         · left; linarith
         · right; linarith

/-- Cap--cap safety over the complete ordinary path, including its z tail. -/
theorem ordinary_cap_collision_free {p q : Plate} (h Δ Θ : ℝ)
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hgap : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, TangentGap a b (max Δ Θ)) :
    ∀ u ∈ (zPath h Δ Θ hh hΔ hΘ).trace, ¬ Collision p q u := by
  intro u hu
  apply not_collision_of_clear
  intro a ha b hb
  exact clear_of_tangentGap hΔ hΘ (hgap a ha b hb)
    (ordinary_cap_displacement h Δ Θ hh hΔ hΘ u hu)

/-- The same comparison for an arbitrarily deep selected Z root. -/
theorem root_cap_collision_free {p q : Plate} (h Δ Θ : ℝ)
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hgap : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, TangentGap a b (max Δ Θ)) :
    ∀ u ∈ (rootZPath h Δ Θ hh hΔ hΘ).trace, ¬ Collision p q u := by
  intro u hu
  apply not_collision_of_clear
  intro a ha b hb
  exact clear_of_tangentGap hΔ hΘ (hgap a ha b hb)
    (root_cap_displacement h Δ Θ hh hΔ hΘ u hu)

/-- Includes the enlarged +6h permanent-material bound of ordinary bridges. -/
theorem six_h_negative_prefix {aMin aMax h x : ℝ}
    (hsmall : 7 * h < 1) (hx : x ≤ aMax + 6 * h) :
    x - (aMax - aMin + 1) < aMin - h := by
  linarith

theorem side_subset_solid (p : Plate) (d : Dir) : Side p d ⊆ p.solid := by
  rintro x ⟨f, hf, hx⟩
  exact hf.1 hx

/-- Private transverse windows protect the WHOLE unbounded front. -/
theorem front_transverse_bound {p : Plate} {d : Dir} {i : Axis} {lo hi : ℝ}
    (hne : i ≠ d.axis) (hbound : ∀ x ∈ p.solid, lo ≤ x i ∧ x i ≤ hi) :
    ∀ x ∈ FrontRegion p d, lo ≤ x i ∧ x i ≤ hi := by
  rintro x ⟨y, hy, t, ht, rfl⟩
  have hb := hbound y (side_subset_solid p d hy)
  simpa [Dir.displacement, Dir.vec, hne] using hb

theorem front_disjoint_of_transverse_gap {p q : Plate} {d : Dir} {i : Axis}
    {lo hi c : ℝ} (hne : i ≠ d.axis)
    (hp : ∀ x ∈ p.solid, lo ≤ x i ∧ x i ≤ hi)
    (hq : ∀ x ∈ q.solid, c ≤ x i) (hgap : hi < c) :
    Disjoint (FrontRegion p d) q.solid := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hf := front_transverse_bound hne hp x hx
  have hg := hq x hy
  linarith [hf.2]

/-- Material behind a positive-direction front cannot meet it at any time.
This is separate from transverse-window exclusion and includes t = 0. -/
theorem front_disjoint_of_behind {p q : Plate} {d : Dir} {c : ℝ}
    (hpositive : d.sign = 1)
    (hside : ∀ x ∈ Side p d, c ≤ x d.axis)
    (hbehind : ∀ x ∈ q.solid, x d.axis < c) :
    Disjoint (FrontRegion p d) q.solid := by
  rw [Set.disjoint_left]
  rintro x ⟨y, hy, t, ht, rfl⟩ hq
  have hs := hside y hy
  have hb := hbehind _ hq
  simp only [Pi.add_apply, Dir.displacement, Pi.smul_apply, smul_eq_mul,
    Dir.vec, ite_true, hpositive, mul_one] at hb
  linarith

#print axioms ordinary_cap_collision_free
#print axioms root_cap_collision_free
#print axioms front_disjoint_of_transverse_gap

end GlueGeom
end Conj1
