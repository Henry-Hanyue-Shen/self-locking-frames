import Conj1.LetterAModel
import Conj1.GlueGeomProfiles

/-!
# Letter A: explicit disk topology for rectangles

The homeomorphism below scales each nondegenerate coordinate interval to
`[0,1]`. Thus the simplicity proof is independent of connected-interior
arguments. No assertion about a union of attached rectangles is assumed.
-/

noncomputable section

namespace Conj1.LetterA

def normalizeRectangle (r : Rect) (p : PlanePoint) : PlanePoint :=
  fun j => (p j - r.lo j) / (r.hi j - r.lo j)

def denormalizeRectangle (r : Rect) (p : PlanePoint) : PlanePoint :=
  fun j => r.lo j + (r.hi j - r.lo j) * p j

theorem normalizeRectangle_mem (r : Rect) {p : PlanePoint} (hp : p ∈ r.closed) :
    normalizeRectangle r p ∈ unitSquare := by
  intro j
  have hd : 0 < r.hi j - r.lo j := sub_pos.mpr (r.positive j)
  constructor
  · exact div_nonneg (sub_nonneg.mpr (hp j).1) hd.le
  · apply (div_le_iff₀ hd).mpr
    linarith [(hp j).2]

theorem denormalizeRectangle_mem (r : Rect) {p : PlanePoint} (hp : p ∈ unitSquare) :
    denormalizeRectangle r p ∈ r.closed := by
  intro j
  have hd : 0 ≤ r.hi j - r.lo j := (sub_pos.mpr (r.positive j)).le
  have hlo := mul_nonneg hd (hp j).1
  have hhi := mul_le_mul_of_nonneg_left (hp j).2 hd
  change r.lo j ≤ r.lo j + (r.hi j - r.lo j) * p j ∧
    r.lo j + (r.hi j - r.lo j) * p j ≤ r.hi j
  constructor <;> linarith

theorem denormalize_normalize (r : Rect) (p : PlanePoint) :
    denormalizeRectangle r (normalizeRectangle r p) = p := by
  funext j
  have hd : r.hi j - r.lo j ≠ 0 := ne_of_gt (sub_pos.mpr (r.positive j))
  dsimp [normalizeRectangle, denormalizeRectangle]
  field_simp [hd] <;> ring

theorem normalize_denormalize (r : Rect) (p : PlanePoint) :
    normalizeRectangle r (denormalizeRectangle r p) = p := by
  funext j
  have hd : r.hi j - r.lo j ≠ 0 := ne_of_gt (sub_pos.mpr (r.positive j))
  dsimp [normalizeRectangle, denormalizeRectangle]
  field_simp [hd] <;> ring

theorem continuous_normalizeRectangle (r : Rect) : Continuous (normalizeRectangle r) := by
  unfold normalizeRectangle
  apply continuous_pi
  intro j
  exact ((continuous_apply j).sub continuous_const).div_const _

theorem continuous_denormalizeRectangle (r : Rect) : Continuous (denormalizeRectangle r) := by
  unfold denormalizeRectangle
  apply continuous_pi
  intro j
  exact continuous_const.add (continuous_const.mul (continuous_apply j))

/-- Coordinatewise affine homeomorphism from the closed rectangle to the
closed unit square, with inverse `lo + (hi-lo) * y`. -/
def rectangleHomeomorphUnitSquare (r : Rect) : r.closed ≃ₜ unitSquare where
  toFun p := ⟨normalizeRectangle r p, normalizeRectangle_mem r p.property⟩
  invFun p := ⟨denormalizeRectangle r p, denormalizeRectangle_mem r p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact denormalize_normalize r p
  right_inv p := by
    apply Subtype.ext
    exact normalize_denormalize r p
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_normalizeRectangle r).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_denormalizeRectangle r).comp continuous_subtype_val

theorem rectangleProfile_simple (r : Rect) :
    IsSimpleProfile (GlueGeom.rectangleProfile r) := by
  unfold IsSimpleProfile
  rw [GlueGeom.rectangleProfile_carrier]
  exact ⟨rectangleHomeomorphUnitSquare r⟩

theorem isSimpleProfile_of_carrier_eq {p q : Profile} (he : p.carrier = q.carrier)
    (hq : IsSimpleProfile q) : IsSimpleProfile p := by
  unfold IsSimpleProfile at *
  rw [he]
  exact hq

#print axioms rectangleHomeomorphUnitSquare
#print axioms rectangleProfile_simple
#print axioms isSimpleProfile_of_carrier_eq

end Conj1.LetterA

end
