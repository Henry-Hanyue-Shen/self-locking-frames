import Mathlib
import Conj1.Model
import Conj1.Separation
import Conj1.BlockGeomLayout
import Conj1.GadgetsCore

/- -/

namespace Conj1
namespace BlockGeom

theorem leftStretch_inv {L lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    leftStretch L lam⁻¹ (leftStretch L lam x) = x := by
  by_cases hx : x ≤ L
  · have hy : L + lam * (x - L) ≤ L := by
      have := mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr hx)
      linarith
    rw [leftStretch_of_le hx, leftStretch_of_le hy]
    field_simp [ne_of_gt hlam]
    <;> ring
  · have hx' : L ≤ x := le_of_not_ge hx
    rw [leftStretch_of_ge hx', leftStretch_of_ge hx']

/-- The scalar stretch is an actual order isomorphism; its inverse uses 1/lam. -/
noncomputable def leftStretchOrderIso (L lam : ℝ) (hlam : 0 < lam) : ℝ ≃o ℝ where
  toFun := leftStretch L lam
  invFun := leftStretch L lam⁻¹
  left_inv := leftStretch_inv hlam
  right_inv x := by
    simpa only [inv_inv] using leftStretch_inv (L := L) (inv_pos.mpr hlam) x
  map_rel_iff' := (leftStretch_strictMono hlam).le_iff_le

@[simp] theorem leftStretchOrderIso_apply (L lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    leftStretchOrderIso L lam hlam x = leftStretch L lam x := rfl

noncomputable def leftStretchHomeomorph (L lam : ℝ) (hlam : 0 < lam) : ℝ ≃ₜ ℝ :=
  (leftStretchOrderIso L lam hlam).toHomeomorph

/-- A coordinate-wise order isomorphism on the real product, with no reindexing. -/
noncomputable def coordinateHomeomorph {I : Type*} (e : I → ℝ ≃o ℝ) :
    (I → ℝ) ≃ₜ (I → ℝ) :=
  Homeomorph.piCongrRight (fun i => (e i).toHomeomorph)

@[simp] theorem coordinateHomeomorph_apply {I : Type*} (e : I → ℝ ≃o ℝ)
    (x : I → ℝ) (i : I) : coordinateHomeomorph e x i = e i (x i) := rfl

noncomputable def mapRect (e : Fin 2 → ℝ ≃o ℝ) (r : Rect) : Rect where
  lo j := e j (r.lo j)
  hi j := e j (r.hi j)
  positive j := (e j).strictMono (r.positive j)

theorem mapRect_mem_closed (e : Fin 2 → ℝ ≃o ℝ) (r : Rect) (x : PlanePoint) :
    coordinateHomeomorph e x ∈ (mapRect e r).closed ↔ x ∈ r.closed := by
  change (∀ j, e j (r.lo j) ≤ e j (x j) ∧ e j (x j) ≤ e j (r.hi j)) ↔ _
  simp only [OrderIso.le_iff_le, Rect.closed, Set.mem_setOf_eq]

theorem mapRect_closed (e : Fin 2 → ℝ ≃o ℝ) (r : Rect) :
    (mapRect e r).closed = coordinateHomeomorph e '' r.closed := by
  ext x
  obtain ⟨y, rfl⟩ := (coordinateHomeomorph e).surjective x
  rw [mapRect_mem_closed]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact (coordinateHomeomorph e).injective he ▸ hz

theorem map_profileSet (e : Fin 2 → ℝ ≃o ℝ) (rs : List Rect) :
    profileSet (rs.map (mapRect e)) = coordinateHomeomorph e '' profileSet rs := by
  ext x
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    rw [mapRect_closed] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, ⟨q, hq, hy⟩, rfl⟩
  · rintro ⟨y, ⟨r, hr, hy⟩, rfl⟩
    refine ⟨mapRect e r, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    exact (mapRect_mem_closed e r y).mpr hy

/-- Explicit list construction of the transformed Profile. -/
noncomputable def mapProfile (e : Fin 2 → ℝ ≃o ℝ) (q : Profile) : Profile where
  rectangles := q.rectangles.map (mapRect e)
  connected_interior := by
    rw [map_profileSet, ← (coordinateHomeomorph e).image_interior]
    exact q.connected_interior.image _ (coordinateHomeomorph e).continuous.continuousOn
  regular := by
    rw [map_profileSet, ← (coordinateHomeomorph e).image_interior,
      ← (coordinateHomeomorph e).image_closure, q.regular]

@[simp] theorem mapProfile_rectangles (e : Fin 2 → ℝ ≃o ℝ) (q : Profile) :
    (mapProfile e q).rectangles = q.rectangles.map (mapRect e) := rfl

theorem mapProfile_carrier (e : Fin 2 → ℝ ≃o ℝ) (q : Profile) :
    (mapProfile e q).carrier = coordinateHomeomorph e '' q.carrier :=
  map_profileSet e q.rectangles

noncomputable def mapBox (e : Axis → ℝ ≃o ℝ) (b : Box) : Box where
  lo a := e a (b.lo a)
  hi a := e a (b.hi a)
  ordered a := (e a).monotone (b.ordered a)

theorem mapBox_mem_closed (e : Axis → ℝ ≃o ℝ) (b : Box) (x : Point) :
    coordinateHomeomorph e x ∈ (mapBox e b).closed ↔ x ∈ b.closed := by
  change (∀ a, e a (b.lo a) ≤ e a (x a) ∧ e a (x a) ≤ e a (b.hi a)) ↔ _
  simp only [OrderIso.le_iff_le, Box.closed, Set.mem_setOf_eq]

theorem mapBox_mem_openSet (e : Axis → ℝ ≃o ℝ) (b : Box) (x : Point) :
    coordinateHomeomorph e x ∈ (mapBox e b).openSet ↔ x ∈ b.openSet := by
  change (∀ a, e a (b.lo a) < e a (x a) ∧ e a (x a) < e a (b.hi a)) ↔ _
  simp only [OrderIso.lt_iff_lt, Box.openSet, Set.mem_setOf_eq]

theorem mapBox_closed (e : Axis → ℝ ≃o ℝ) (b : Box) :
    (mapBox e b).closed = coordinateHomeomorph e '' b.closed := by
  ext x
  obtain ⟨y, rfl⟩ := (coordinateHomeomorph e).surjective x
  rw [mapBox_mem_closed]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact (coordinateHomeomorph e).injective he ▸ hz

theorem mapBox_openSet (e : Axis → ℝ ≃o ℝ) (b : Box) :
    (mapBox e b).openSet = coordinateHomeomorph e '' b.openSet := by
  ext x
  obtain ⟨y, rfl⟩ := (coordinateHomeomorph e).surjective x
  rw [mapBox_mem_openSet]
  constructor
  · intro hy
    exact ⟨y, hy, rfl⟩
  · rintro ⟨z, hz, he⟩
    exact (coordinateHomeomorph e).injective he ▸ hz

/-- Only x is stretched in space. -/
noncomputable def xStretchAxes (L lam : ℝ) (hlam : 0 < lam) : Axis → ℝ ≃o ℝ
  | .x => leftStretchOrderIso L lam hlam
  | .y => OrderIso.refl ℝ
  | .z => OrderIso.refl ℝ

/-- Only coordinate 0 is stretched in a y- or z-normal profile. -/
noncomputable def xStretchPlaneAxes (L lam : ℝ) (hlam : 0 < lam) : Fin 2 → ℝ ≃o ℝ :=
  fun j => if j = 0 then leftStretchOrderIso L lam hlam else OrderIso.refl ℝ

noncomputable def xStretch (L lam : ℝ) (hlam : 0 < lam) : Point ≃ₜ Point :=
  coordinateHomeomorph (xStretchAxes L lam hlam)

@[simp] theorem xStretch_apply_x (L lam : ℝ) (hlam : 0 < lam) (x : Point) :
    xStretch L lam hlam x .x = leftStretch L lam (x .x) := rfl

@[simp] theorem xStretch_apply_y (L lam : ℝ) (hlam : 0 < lam) (x : Point) :
    xStretch L lam hlam x .y = x .y := rfl

@[simp] theorem xStretch_apply_z (L lam : ℝ) (hlam : 0 < lam) (x : Point) :
    xStretch L lam hlam x .z = x .z := rfl

noncomputable def stretchProfile (L lam : ℝ) (hlam : 0 < lam) (q : Profile) : Profile :=
  mapProfile (xStretchPlaneAxes L lam hlam) q

private theorem box_eq_of_bounds {b c : Box} (hl : b.lo = c.lo) (hh : b.hi = c.hi) :
    b = c := by
  cases b
  cases c
  cases hl
  cases hh
  rfl

theorem mapBox_extrude_yz (L lam : ℝ) (hlam : 0 < lam) (r : Rect)
    (a : Axis) (ha : a ≠ .x) (s h : ℝ) (hh : 0 ≤ h) :
    mapBox (xStretchAxes L lam hlam) (r.extrude a s h hh) =
      (mapRect (xStretchPlaneAxes L lam hlam) r).extrude a s h hh := by
  apply box_eq_of_bounds <;> funext b
  all_goals
    cases a <;> cases b <;>
      simp_all [mapBox, xStretchAxes, mapRect, xStretchPlaneAxes, Rect.extrude, Axis.tangent]

theorem mapBox_extrude_x (L lam : ℝ) (hlam : 0 < lam) (r : Rect)
    (s h : ℝ) (hh : 0 ≤ h) (hslab : L ≤ s - h) :
    mapBox (xStretchAxes L lam hlam) (r.extrude .x s h hh) =
      r.extrude .x s h hh := by
  have hupper : L ≤ s + h := by linarith
  apply box_eq_of_bounds <;> funext b <;> cases b <;>
    simp [mapBox, xStretchAxes, Rect.extrude, Axis.tangent,
      leftStretch_of_ge hslab, leftStretch_of_ge hupper]

/-- The x plates stay identical; the y/z plates get the explicit mapped profile. -/
noncomputable def stretchPlate (L lam : ℝ) (hlam : 0 < lam) (p : Plate) : Plate where
  normal := p.normal
  support := p.support
  halfThickness := p.halfThickness
  thickness_pos := p.thickness_pos
  profile := if p.normal = .x then p.profile else stretchProfile L lam hlam p.profile

@[simp] theorem stretchPlate_normal (L lam : ℝ) (hlam : 0 < lam) (p : Plate) :
    (stretchPlate L lam hlam p).normal = p.normal := rfl

@[simp] theorem stretchPlate_support (L lam : ℝ) (hlam : 0 < lam) (p : Plate) :
    (stretchPlate L lam hlam p).support = p.support := rfl

@[simp] theorem stretchPlate_halfThickness (L lam : ℝ) (hlam : 0 < lam) (p : Plate) :
    (stretchPlate L lam hlam p).halfThickness = p.halfThickness := rfl

theorem stretchPlate_of_normal_x (L lam : ℝ) (hlam : 0 < lam)
    (p : Plate) (hp : p.normal = .x) : stretchPlate L lam hlam p = p := by
  cases p
  simp_all [stretchPlate]

theorem stretchPlate_profile_yz (L lam : ℝ) (hlam : 0 < lam)
    (p : Plate) (hp : p.normal ≠ .x) :
    (stretchPlate L lam hlam p).profile = stretchProfile L lam hlam p.profile := by
  simp [stretchPlate, hp]

/-- This is the only extra condition required when stretching a whole assembly:
every x-normal thickness slab lies in the fixed half-space. -/
def InStretchRegion (L : ℝ) (p : Plate) : Prop :=
  p.normal = .x → L ≤ p.support - p.halfThickness

theorem stretchPlate_boxes (L lam : ℝ) (hlam : 0 < lam)
    (p : Plate) (hp : InStretchRegion L p) :
    (stretchPlate L lam hlam p).boxes = p.boxes.map (mapBox (xStretchAxes L lam hlam)) := by
  by_cases hn : p.normal = .x
  · rw [stretchPlate_of_normal_x L lam hlam p hn]
    simp only [Plate.boxes, hn, List.map_map]
    apply List.map_congr_left
    intro r hr
    exact (mapBox_extrude_x L lam hlam r p.support p.halfThickness
      p.thickness_pos.le (hp hn)).symm
  · simp only [Plate.boxes, stretchPlate_normal, stretchPlate_support,
      stretchPlate_halfThickness, stretchPlate_profile_yz L lam hlam p hn,
      stretchProfile, mapProfile_rectangles, List.map_map]
    apply List.map_congr_left
    intro r hr
    exact (mapBox_extrude_yz L lam hlam r p.normal hn p.support
      p.halfThickness p.thickness_pos.le).symm

theorem stretchPlate_solid (L lam : ℝ) (hlam : 0 < lam)
    (p : Plate) (hp : InStretchRegion L p) :
    (stretchPlate L lam hlam p).solid = xStretch L lam hlam '' p.solid := by
  ext x
  constructor
  · rintro ⟨b, hb, hx⟩
    rw [stretchPlate_boxes L lam hlam p hp] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    rw [mapBox_closed] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, ⟨a, ha, hy⟩, rfl⟩
  · rintro ⟨y, ⟨a, ha, hy⟩, rfl⟩
    refine ⟨mapBox (xStretchAxes L lam hlam) a, ?_, ?_⟩
    · rw [stretchPlate_boxes L lam hlam p hp]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · exact (mapBox_mem_closed _ a y).mpr hy

theorem stretchPlate_touching_iff (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q) :
    Touching (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) ↔ Touching p q := by
  simp only [Touching, stretchPlate_solid L lam hlam p hp,
    stretchPlate_solid L lam hlam q hq]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, ⟨z, hz, he⟩⟩
    exact ⟨y, hy, (xStretch L lam hlam).injective he ▸ hz⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨xStretch L lam hlam x, ⟨x, hx, rfl⟩, ⟨x, hy, rfl⟩⟩

/-- Positive coordinate face patches remain positive coordinate face patches. -/
noncomputable def mapFacePatch (e : Axis → ℝ ≃o ℝ) {a : Axis}
    (f : FacePatch a) : FacePatch a where
  box := mapBox e f.box
  flat := congrArg (e a) f.flat
  positive b hb := (e b).strictMono (f.positive b hb)

theorem faceContact_of_solid_image (e : Axis → ℝ ≃o ℝ)
    {p q p' q' : Plate}
    (hp : p'.solid = coordinateHomeomorph e '' p.solid)
    (hq : q'.solid = coordinateHomeomorph e '' q.solid)
    (hcontact : FaceContact p q) : FaceContact p' q' := by
  obtain ⟨a, f, hf⟩ := hcontact
  refine ⟨a, mapFacePatch e f, ?_⟩
  intro x hx
  change x ∈ (mapBox e f.box).closed at hx
  rw [mapBox_closed] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Set.mem_inter_iff, hp, hq]
  exact ⟨⟨y, (hf hy).1, rfl⟩, ⟨y, (hf hy).2, rfl⟩⟩

theorem coordinateHomeomorph_symm {I : Type*} (e : I → ℝ ≃o ℝ) :
    coordinateHomeomorph (fun i => (e i).symm) = (coordinateHomeomorph e).symm := by
  ext x i
  rfl

theorem faceContact_iff_of_solid_image (e : Axis → ℝ ≃o ℝ)
    {p q p' q' : Plate}
    (hp : p'.solid = coordinateHomeomorph e '' p.solid)
    (hq : q'.solid = coordinateHomeomorph e '' q.solid) :
    FaceContact p' q' ↔ FaceContact p q := by
  have hinv (s : Set Point) :
      s = (coordinateHomeomorph e).symm '' (coordinateHomeomorph e '' s) := by
    ext x
    constructor
    · intro hx
      exact ⟨coordinateHomeomorph e x, ⟨x, hx, rfl⟩,
        (coordinateHomeomorph e).symm_apply_apply x⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, he⟩
      have hzx : z = x := by simpa only [Homeomorph.symm_apply_apply] using he
      exact hzx ▸ hz
  constructor
  · apply faceContact_of_solid_image (fun a => (e a).symm)
    · rw [coordinateHomeomorph_symm, hp]
      exact hinv _
    · rw [coordinateHomeomorph_symm, hq]
      exact hinv _
  · exact faceContact_of_solid_image e hp hq

theorem stretchPlate_faceContact_iff (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q) :
    FaceContact (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) ↔
      FaceContact p q :=
  faceContact_iff_of_solid_image (xStretchAxes L lam hlam)
    (stretchPlate_solid L lam hlam p hp) (stretchPlate_solid L lam hlam q hq)

/-- Transverse rigid displacements commute with the full nonlinear stretch. -/
theorem xStretch_add_transverse (L lam : ℝ) (hlam : 0 < lam)
    (x u : Point) (hu : u .x = 0) :
    xStretch L lam hlam (x + u) = xStretch L lam hlam x + u := by
  funext a
  cases a <;> simp [Pi.add_apply, hu]

theorem mapBox_translate_transverse (L lam : ℝ) (hlam : 0 < lam)
    (b : Box) (u : Point) (hu : u .x = 0) :
    mapBox (xStretchAxes L lam hlam) (b.translate u) =
      (mapBox (xStretchAxes L lam hlam) b).translate u := by
  apply box_eq_of_bounds <;> funext a <;> cases a <;>
    simp [mapBox, xStretchAxes, Box.translate, Pi.add_apply, hu]

/-- Exact pullback only for a whole box contained in the affine half-space. -/
theorem mapBox_translate_negX (L lam : ℝ) (hlam : 0 < lam)
    (b : Box) (hb : b.hi .x ≤ L) (t : ℝ) (ht : 0 ≤ t) :
    mapBox (xStretchAxes L lam hlam) (b.translate (Dir.negX.displacement (t / lam))) =
      (mapBox (xStretchAxes L lam hlam) b).translate (Dir.negX.displacement t) := by
  apply box_eq_of_bounds
  · funext a
    cases a
    · change leftStretch L lam (b.lo .x + (t / lam) * (-1)) =
        leftStretch L lam (b.lo .x) + t * (-1)
      simpa only [mul_neg_one, ← sub_eq_add_neg] using
        (leftStretch_sub hlam ((b.ordered .x).trans hb) ht).symm
    · simp [mapBox, xStretchAxes, Box.translate, Dir.displacement, Dir.vec, Dir.axis]
    · simp [mapBox, xStretchAxes, Box.translate, Dir.displacement, Dir.vec, Dir.axis]
  · funext a
    cases a
    · change leftStretch L lam (b.hi .x + (t / lam) * (-1)) =
        leftStretch L lam (b.hi .x) + t * (-1)
      simpa only [mul_neg_one, ← sub_eq_add_neg] using
        (leftStretch_sub hlam hb ht).symm
    · simp [mapBox, xStretchAxes, Box.translate, Dir.displacement, Dir.vec, Dir.axis]
    · simp [mapBox, xStretchAxes, Box.translate, Dir.displacement, Dir.vec, Dir.axis]

theorem mapBox_eq_of_right (L lam : ℝ) (hlam : 0 < lam)
    (b : Box) (hb : L ≤ b.lo .x) : mapBox (xStretchAxes L lam hlam) b = b := by
  have hh : L ≤ b.hi .x := hb.trans (b.ordered .x)
  apply box_eq_of_bounds <;> funext a <;> cases a <;>
    simp [mapBox, xStretchAxes, leftStretch_of_ge hb, leftStretch_of_ge hh]

/-- For example, an x-normal plate's positive x exit stays in the identity region. -/
theorem mapBox_translate_right (L lam : ℝ) (hlam : 0 < lam)
    (b : Box) (hb : L ≤ b.lo .x) (u : Point) (hu : 0 ≤ u .x) :
    mapBox (xStretchAxes L lam hlam) (b.translate u) =
      (mapBox (xStretchAxes L lam hlam) b).translate u := by
  have hbu : L ≤ (b.translate u).lo .x := by
    change L ≤ b.lo .x + u .x
    linarith
  rw [mapBox_eq_of_right L lam hlam (b.translate u) hbu,
    mapBox_eq_of_right L lam hlam b hb]

theorem mapped_open_overlap_iff (e : Axis → ℝ ≃o ℝ) (a b : Box) :
    (∃ x, x ∈ (mapBox e a).openSet ∧ x ∈ (mapBox e b).openSet) ↔
      ∃ x, x ∈ a.openSet ∧ x ∈ b.openSet := by
  constructor
  · rintro ⟨x, hx, hy⟩
    obtain ⟨z, rfl⟩ := (coordinateHomeomorph e).surjective x
    exact ⟨z, (mapBox_mem_openSet e a z).mp hx, (mapBox_mem_openSet e b z).mp hy⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨coordinateHomeomorph e x, (mapBox_mem_openSet e a x).mpr hx,
      (mapBox_mem_openSet e b x).mpr hy⟩

/-- A proved boxwise transport identity lifts to the binding-model Collision. -/
theorem stretchPlate_collision_iff_of_transport (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (u v : Point)
    (htransport : ∀ b ∈ p.boxes,
      mapBox (xStretchAxes L lam hlam) (b.translate u) =
        (mapBox (xStretchAxes L lam hlam) b).translate v) :
    Collision (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) v ↔
      Collision p q u := by
  constructor
  · rintro ⟨a, ha, b, hb, hxy⟩
    rw [stretchPlate_boxes L lam hlam p hp] at ha
    rw [stretchPlate_boxes L lam hlam q hq] at hb
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    rw [← htransport a₀ ha₀] at hxy
    exact ⟨a₀, ha₀, b₀, hb₀, (mapped_open_overlap_iff _ _ _).mp hxy⟩
  · rintro ⟨a, ha, b, hb, hxy⟩
    refine ⟨mapBox (xStretchAxes L lam hlam) a, ?_,
      mapBox (xStretchAxes L lam hlam) b, ?_, ?_⟩
    · rw [stretchPlate_boxes L lam hlam p hp]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [stretchPlate_boxes L lam hlam q hq]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
    · rw [← htransport a ha]
      exact (mapped_open_overlap_iff _ _ _).mpr hxy

theorem stretchPlate_collision_iff_transverse (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (u : Point) (hu : u .x = 0) :
    Collision (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) u ↔
      Collision p q u :=
  stretchPlate_collision_iff_of_transport L lam hlam p q hp hq u u
    (fun b _ => mapBox_translate_transverse L lam hlam b u hu)

theorem stretchPlate_collision_zero_iff (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q) :
    Collision (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) 0 ↔
      Collision p q 0 :=
  stretchPlate_collision_iff_transverse L lam hlam p q hp hq 0 rfl

theorem mapFacePatch_mem_relInterior (e : Axis → ℝ ≃o ℝ) {a : Axis}
    (f : FacePatch a) (x : Point) :
    coordinateHomeomorph e x ∈ (mapFacePatch e f).relInterior ↔ x ∈ f.relInterior := by
  constructor
  · intro hx
    refine ⟨(e a).injective hx.1, ?_⟩
    intro b hb
    exact ⟨(e b).lt_iff_lt.mp (hx.2 b hb).1, (e b).lt_iff_lt.mp (hx.2 b hb).2⟩
  · intro hx
    refine ⟨congrArg (e a) hx.1, ?_⟩
    intro b hb
    exact ⟨(e b).lt_iff_lt.mpr (hx.2 b hb).1, (e b).lt_iff_lt.mpr (hx.2 b hb).2⟩

theorem coordinateHomeomorph_add_displacement (e : Axis → ℝ ≃o ℝ)
    (d : Dir) (he : e d.axis = OrderIso.refl ℝ) (x : Point) (t : ℝ) :
    coordinateHomeomorph e (x + d.displacement t) =
      coordinateHomeomorph e x + d.displacement t := by
  funext a
  by_cases ha : a = d.axis
  · subst a
    simp [coordinateHomeomorph_apply, Pi.add_apply, he]
  · simp [coordinateHomeomorph_apply, Pi.add_apply, Dir.displacement, Dir.vec, ha]

theorem coordinateHomeomorph_sub_displacement (e : Axis → ℝ ≃o ℝ)
    (d : Dir) (he : e d.axis = OrderIso.refl ℝ) (x : Point) (t : ℝ) :
    coordinateHomeomorph e (x - d.displacement t) =
      coordinateHomeomorph e x - d.displacement t := by
  funext a
  by_cases ha : a = d.axis
  · subst a
    simp [coordinateHomeomorph_apply, Pi.sub_apply, he]
  · simp [coordinateHomeomorph_apply, Pi.sub_apply, Dir.displacement, Dir.vec, ha]

/-- Whole outward faces are transported, including their complete relative
interiors. This uses the unchanged direction axis, not merely a port bound. -/
theorem isOutwardFace_of_solid_image (e : Axis → ℝ ≃o ℝ)
    (d : Dir) (he : e d.axis = OrderIso.refl ℝ) {p p' : Plate}
    (hp : p'.solid = coordinateHomeomorph e '' p.solid)
    {f : FacePatch d.axis} (hf : IsOutwardFace p d f) :
    IsOutwardFace p' d (mapFacePatch e f) := by
  constructor
  · intro x hx
    change x ∈ (mapBox e f.box).closed at hx
    rw [mapBox_closed] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hp]
    exact ⟨y, hf.1 hy, rfl⟩
  · intro x hx
    obtain ⟨y, rfl⟩ := (coordinateHomeomorph e).surjective x
    have hy := (mapFacePatch_mem_relInterior e f y).mp hx
    obtain ⟨eps, heps, hlocal⟩ := hf.2 y hy
    refine ⟨eps, heps, ?_⟩
    intro t ht hte
    obtain ⟨hin, hout⟩ := hlocal t ht hte
    constructor
    · rw [← coordinateHomeomorph_sub_displacement e d he y t, hp,
        ← (coordinateHomeomorph e).image_interior]
      exact ⟨y - d.displacement t, hin, rfl⟩
    · rw [← coordinateHomeomorph_add_displacement e d he y t, hp]
      rintro ⟨z, hz, hze⟩
      exact hout ((coordinateHomeomorph e).injective hze ▸ hz)

theorem side_image_subset (e : Axis → ℝ ≃o ℝ)
    (d : Dir) (he : e d.axis = OrderIso.refl ℝ) {p p' : Plate}
    (hp : p'.solid = coordinateHomeomorph e '' p.solid) :
    coordinateHomeomorph e '' Side p d ⊆ Side p' d := by
  rintro x ⟨y, ⟨f, hf, hy⟩, rfl⟩
  exact ⟨mapFacePatch e f, isOutwardFace_of_solid_image e d he hp hf,
    (mapBox_mem_closed e f.box y).mpr hy⟩

theorem coordinateHomeomorph_inverse_solid_image (e : Axis → ℝ ≃o ℝ)
    {p p' : Plate} (hp : p'.solid = coordinateHomeomorph e '' p.solid) :
    p.solid = coordinateHomeomorph (fun a => (e a).symm) '' p'.solid := by
  rw [coordinateHomeomorph_symm, hp]
  ext x
  constructor
  · intro hx
    exact ⟨coordinateHomeomorph e x, ⟨x, hx, rfl⟩,
      (coordinateHomeomorph e).symm_apply_apply x⟩
  · rintro ⟨y, ⟨z, hz, rfl⟩, he⟩
    have hzx : z = x := by simpa only [Homeomorph.symm_apply_apply] using he
    exact hzx ▸ hz

theorem side_eq_image_of_solid_image (e : Axis → ℝ ≃o ℝ)
    (d : Dir) (he : e d.axis = OrderIso.refl ℝ) {p p' : Plate}
    (hp : p'.solid = coordinateHomeomorph e '' p.solid) :
    Side p' d = coordinateHomeomorph e '' Side p d := by
  apply Set.Subset.antisymm
  · intro x hx
    have he' : (e d.axis).symm = OrderIso.refl ℝ := by rw [he]; rfl
    have hx' : coordinateHomeomorph (fun a => (e a).symm) x ∈ Side p d :=
      side_image_subset (fun a => (e a).symm) d he'
        (coordinateHomeomorph_inverse_solid_image e hp) ⟨x, hx, rfl⟩
    refine ⟨coordinateHomeomorph (fun a => (e a).symm) x, hx', ?_⟩
    rw [coordinateHomeomorph_symm]
    exact (coordinateHomeomorph e).apply_symm_apply x
  · exact side_image_subset e d he hp

/-- Exact image of the entire binding-model front region. -/
theorem frontRegion_eq_image_of_solid_image (e : Axis → ℝ ≃o ℝ)
    (d : Dir) (he : e d.axis = OrderIso.refl ℝ) {p p' : Plate}
    (hp : p'.solid = coordinateHomeomorph e '' p.solid) :
    FrontRegion p' d = coordinateHomeomorph e '' FrontRegion p d := by
  ext x
  constructor
  · rintro ⟨y, hy, t, ht, rfl⟩
    rw [side_eq_image_of_solid_image e d he hp] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨z + d.displacement t, ⟨z, hz, t, ht, rfl⟩,
      coordinateHomeomorph_add_displacement e d he z t⟩
  · rintro ⟨z, ⟨y, hy, t, ht, rfl⟩, rfl⟩
    refine ⟨coordinateHomeomorph e y, ?_, t, ht, ?_⟩
    · exact side_image_subset e d he hp ⟨y, hy, rfl⟩
    · exact coordinateHomeomorph_add_displacement e d he y t

theorem stretchPlate_side (L lam : ℝ) (hlam : 0 < lam)
    (p : Plate) (hp : InStretchRegion L p) (d : Dir) (hd : d.axis ≠ .x) :
    Side (stretchPlate L lam hlam p) d = xStretch L lam hlam '' Side p d := by
  have he : xStretchAxes L lam hlam d.axis = OrderIso.refl ℝ := by
    cases ha : d.axis <;> simp_all [xStretchAxes]
  exact side_eq_image_of_solid_image _ d he (stretchPlate_solid L lam hlam p hp)

theorem stretchPlate_frontRegion (L lam : ℝ) (hlam : 0 < lam)
    (p : Plate) (hp : InStretchRegion L p) (d : Dir) (hd : d.axis ≠ .x) :
    FrontRegion (stretchPlate L lam hlam p) d =
      xStretch L lam hlam '' FrontRegion p d := by
  have he : xStretchAxes L lam hlam d.axis = OrderIso.refl ℝ := by
    cases ha : d.axis <;> simp_all [xStretchAxes]
  exact frontRegion_eq_image_of_solid_image _ d he (stretchPlate_solid L lam hlam p hp)

theorem stretchPlate_front_disjoint_iff (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (d : Dir) (hd : d.axis ≠ .x) :
    Disjoint (FrontRegion (stretchPlate L lam hlam p) d)
      (stretchPlate L lam hlam q).solid ↔ Disjoint (FrontRegion p d) q.solid := by
  rw [stretchPlate_frontRegion L lam hlam p hp d hd,
    stretchPlate_solid L lam hlam q hq]
  simp only [Set.disjoint_left]
  constructor
  · intro h x hx hy
    exact h ⟨x, hx, rfl⟩ ⟨x, hy, rfl⟩
  · intro h x hx hq'
    obtain ⟨y, hyp, rfl⟩ := hx
    obtain ⟨z, hz, he⟩ := hq'
    exact h hyp ((xStretch L lam hlam).injective he ▸ hz)

/-- The already proved Separation ray criterion depends only on endpoint order. -/
theorem mapBox_ray_criterion_iff (e : Axis → ℝ ≃o ℝ) (a b : Box) (d : Dir) :
    ((∃ c : Axis, c ≠ d.axis ∧
      min ((mapBox e a).hi c) ((mapBox e b).hi c) ≤
        max ((mapBox e a).lo c) ((mapBox e b).lo c)) ∨
      (if d.sign = 1 then (mapBox e b).hi d.axis ≤ (mapBox e a).lo d.axis
        else (mapBox e a).hi d.axis ≤ (mapBox e b).lo d.axis)) ↔
    ((∃ c : Axis, c ≠ d.axis ∧ min (a.hi c) (b.hi c) ≤ max (a.lo c) (b.lo c)) ∨
      (if d.sign = 1 then b.hi d.axis ≤ a.lo d.axis else a.hi d.axis ≤ b.lo d.axis)) := by
  simp only [mapBox, min_le_iff, le_max_iff, OrderIso.le_iff_le]

/-- All six COMPLETE straight rays are preserved, by Separation's box theorem.
This statement is distinct from the locally defined mask F. -/
theorem stretchPlate_ray_free_iff (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q) (d : Dir) :
    (∀ t : ℝ, 0 ≤ t → ¬ Collision (stretchPlate L lam hlam p)
      (stretchPlate L lam hlam q) (d.displacement t)) ↔
      ∀ t : ℝ, 0 ≤ t → ¬ Collision p q (d.displacement t) := by
  rw [plate_ray_free_iff_boxes, plate_ray_free_iff_boxes]
  constructor
  · intro h a ha b hb
    apply (mapBox_ray_criterion_iff (xStretchAxes L lam hlam) a b d).mp
    apply h
    · rw [stretchPlate_boxes L lam hlam p hp]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [stretchPlate_boxes L lam hlam q hq]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
  · intro h a ha b hb
    rw [stretchPlate_boxes L lam hlam p hp] at ha
    rw [stretchPlate_boxes L lam hlam q hq] at hb
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    exact (mapBox_ray_criterion_iff (xStretchAxes L lam hlam) a₀ b₀ d).mpr
      (h a₀ ha₀ b₀ hb₀)

/-- Local freedom allows a strictly positive forward gap. This is the extra
case absent from Separation's complete-ray criterion. -/
def BoxLocalOrder (a b : Box) (d : Dir) : Prop :=
  (∃ c : Axis, c ≠ d.axis ∧ min (a.hi c) (b.hi c) ≤ max (a.lo c) (b.lo c)) ∨
    if d.sign = 1 then
      (b.hi d.axis ≤ a.lo d.axis ∨ a.hi d.axis < b.lo d.axis)
    else (a.hi d.axis ≤ b.lo d.axis ∨ b.hi d.axis < a.lo d.axis)

def BoxLocallyFree (a b : Box) (d : Dir) : Prop :=
  ∃ eta : ℝ, 0 < eta ∧ ∀ t : ℝ, 0 < t → t < eta →
    ¬ ∃ x, x ∈ (a.translate (d.displacement t)).openSet ∧ x ∈ b.openSet

/-- Exact endpoint criterion, valid also for initially colliding boxes. -/
theorem box_locallyFree_iff_order (a b : Box)
    (ha : ∀ c, a.lo c < a.hi c) (hb : ∀ c, b.lo c < b.hi c) (d : Dir) :
    BoxLocallyFree a b d ↔ BoxLocalOrder a b d := by
  constructor
  · rintro ⟨eta, heta, hfree⟩
    by_contra hn
    have htan : ∀ c, c ≠ d.axis → max (a.lo c) (b.lo c) < min (a.hi c) (b.hi c) := by
      intro c hc
      apply lt_of_not_ge
      intro hle
      exact hn (Or.inl ⟨c, hc, hle⟩)
    rcases Dir.sign_eq_one_or_neg_one d with hs | hs
    · have hnormal : ¬ (b.hi d.axis ≤ a.lo d.axis ∨ a.hi d.axis < b.lo d.axis) := by
        intro h
        exact hn (Or.inr (by simpa only [hs, if_pos rfl] using h))
      have hlo : a.lo d.axis < b.hi d.axis := lt_of_not_ge (fun h => hnormal (Or.inl h))
      have hhi : b.lo d.axis ≤ a.hi d.axis := le_of_not_gt (fun h => hnormal (Or.inr h))
      have hgap0 : 0 < b.hi d.axis - a.lo d.axis := sub_pos.mpr hlo
      let t : ℝ := min eta (b.hi d.axis - a.lo d.axis) / 2
      have ht : 0 < t := by dsimp [t]; positivity
      have hteta : t < eta := by dsimp [t]; linarith [min_le_left eta (b.hi d.axis - a.lo d.axis)]
      have htg : t < b.hi d.axis - a.lo d.axis := by
        dsimp [t]
        linarith [min_le_right eta (b.hi d.axis - a.lo d.axis)]
      apply hfree t ht hteta
      apply (Gadgets.box_overlap_iff a b (d.displacement t)).mpr
      intro c
      by_cases hc : c = d.axis
      · subst c
        rw [Dir.displacement_axis, hs, mul_one]
        exact lt_min (max_lt (by linarith [ha d.axis]) (by linarith))
          (max_lt (by linarith) (hb d.axis))
      · rw [Dir.displacement_of_ne d t hc, add_zero, add_zero]
        exact htan c hc
    · have hnormal : ¬ (a.hi d.axis ≤ b.lo d.axis ∨ b.hi d.axis < a.lo d.axis) := by
        intro h
        exact hn (Or.inr (by simpa only [hs, show (-1 : ℝ) ≠ 1 by norm_num, if_false] using h))
      have hlo : b.lo d.axis < a.hi d.axis := lt_of_not_ge (fun h => hnormal (Or.inl h))
      have hhi : a.lo d.axis ≤ b.hi d.axis := le_of_not_gt (fun h => hnormal (Or.inr h))
      have hgap0 : 0 < a.hi d.axis - b.lo d.axis := sub_pos.mpr hlo
      let t : ℝ := min eta (a.hi d.axis - b.lo d.axis) / 2
      have ht : 0 < t := by dsimp [t]; positivity
      have hteta : t < eta := by dsimp [t]; linarith [min_le_left eta (a.hi d.axis - b.lo d.axis)]
      have htg : t < a.hi d.axis - b.lo d.axis := by
        dsimp [t]
        linarith [min_le_right eta (a.hi d.axis - b.lo d.axis)]
      apply hfree t ht hteta
      apply (Gadgets.box_overlap_iff a b (d.displacement t)).mpr
      intro c
      by_cases hc : c = d.axis
      · subst c
        rw [Dir.displacement_axis, hs, mul_neg_one]
        exact lt_min (max_lt (by linarith [ha d.axis]) (by linarith))
          (max_lt (by linarith) (hb d.axis))
      · rw [Dir.displacement_of_ne d t hc, add_zero, add_zero]
        exact htan c hc
  · intro h
    have from_ray (hray : (∃ c : Axis, c ≠ d.axis ∧
        min (a.hi c) (b.hi c) ≤ max (a.lo c) (b.lo c)) ∨
        if d.sign = 1 then b.hi d.axis ≤ a.lo d.axis else a.hi d.axis ≤ b.lo d.axis) :
        BoxLocallyFree a b d :=
      ⟨1, one_pos, fun t ht _ => ((box_ray_free_iff a b ha hb d).mpr hray) t ht.le⟩
    rcases h with htan | haxis
    · exact from_ray (Or.inl htan)
    · rcases Dir.sign_eq_one_or_neg_one d with hs | hs
      · simp only [hs, if_pos rfl] at haxis
        rcases haxis with haway | hgap
        · exact from_ray (Or.inr (by simpa only [hs, if_pos rfl] using haway))
        · refine ⟨b.lo d.axis - a.hi d.axis, sub_pos.mpr hgap, ?_⟩
          intro t ht hlt ⟨x, hx, hy⟩
          have h1 := hx d.axis
          have h2 := hy d.axis
          change a.lo d.axis + d.displacement t d.axis < x d.axis ∧
            x d.axis < a.hi d.axis + d.displacement t d.axis at h1
          rw [Dir.displacement_axis, hs, mul_one] at h1
          linarith [h1.2, h2.1]
      · simp only [hs, show (-1 : ℝ) ≠ 1 by norm_num, if_false] at haxis
        rcases haxis with haway | hgap
        · exact from_ray (Or.inr (by simpa only [hs, show (-1 : ℝ) ≠ 1 by norm_num, if_false] using haway))
        · refine ⟨a.lo d.axis - b.hi d.axis, sub_pos.mpr hgap, ?_⟩
          intro t ht hlt ⟨x, hx, hy⟩
          have h1 := hx d.axis
          have h2 := hy d.axis
          change a.lo d.axis + d.displacement t d.axis < x d.axis ∧
            x d.axis < a.hi d.axis + d.displacement t d.axis at h1
          rw [Dir.displacement_axis, hs, mul_neg_one] at h1
          linarith [h1.1, h2.2]

theorem mapBox_local_order_iff (e : Axis → ℝ ≃o ℝ) (a b : Box) (d : Dir) :
    BoxLocalOrder (mapBox e a) (mapBox e b) d ↔ BoxLocalOrder a b d := by
  simp only [BoxLocalOrder, mapBox, min_le_iff, le_max_iff,
    OrderIso.le_iff_le, OrderIso.lt_iff_lt]

theorem mapBox_locallyFree_iff (e : Axis → ℝ ≃o ℝ) (a b : Box)
    (ha : ∀ c, a.lo c < a.hi c) (hb : ∀ c, b.lo c < b.hi c) (d : Dir) :
    BoxLocallyFree (mapBox e a) (mapBox e b) d ↔ BoxLocallyFree a b d := by
  rw [box_locallyFree_iff_order _ _ (fun c => (e c).strictMono (ha c))
      (fun c => (e c).strictMono (hb c)), box_locallyFree_iff_order a b ha hb]
  exact mapBox_local_order_iff e a b d

/-- Finiteness gives one actual positive window for all constituent box pairs. -/
theorem locallyFree_iff_box_local_order (p q : Plate) (d : Dir) :
    LocallyFree p q d ↔ ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, BoxLocalOrder a b d := by
  classical
  constructor
  · rintro ⟨eta, heta, hfree⟩ a ha b hb
    apply (box_locallyFree_iff_order a b (Plate.boxes_pos p ha)
      (Plate.boxes_pos q hb) d).mp
    refine ⟨eta, heta, ?_⟩
    intro t ht hlt ⟨x, hxa, hxb⟩
    exact hfree t ht hlt ⟨a, ha, b, hb, x, hxa, hxb⟩
  · intro h
    let pairs : Finset (Box × Box) := (p.boxes.product q.boxes).toFinset
    have hwin : ∀ ab ∈ pairs, BoxLocallyFree ab.1 ab.2 d := by
      intro ab hab
      obtain ⟨ha, hb⟩ := List.mem_product.mp (List.mem_toFinset.mp hab)
      exact (box_locallyFree_iff_order ab.1 ab.2 (Plate.boxes_pos p ha)
        (Plate.boxes_pos q hb) d).mpr (h ab.1 ha ab.2 hb)
    let eta : {ab : Box × Box // ab ∈ pairs} → ℝ :=
      fun i => Classical.choose (hwin i.val i.property)
    have heta (i : {ab : Box × Box // ab ∈ pairs}) : 0 < eta i :=
      (Classical.choose_spec (hwin i.val i.property)).1
    have hsafe (i : {ab : Box × Box // ab ∈ pairs}) :
        ∀ t : ℝ, 0 < t → t < eta i →
          ¬ ∃ x, x ∈ (i.val.1.translate (d.displacement t)).openSet ∧ x ∈ i.val.2.openSet :=
      (Classical.choose_spec (hwin i.val i.property)).2
    obtain ⟨eps, heps, hsmall⟩ := finite_positive_margin (pairs.attach.image eta) (by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact heta i)
    refine ⟨eps, heps, ?_⟩
    intro t ht hte ⟨a, ha, b, hb, x, hxa, hxb⟩
    let i : {ab : Box × Box // ab ∈ pairs} :=
      ⟨(a, b), List.mem_toFinset.mpr (List.mem_product.mpr ⟨ha, hb⟩)⟩
    have hei : eps < eta i := hsmall _ (Finset.mem_image.mpr ⟨i, by simp, rfl⟩)
    exact hsafe i t ht (hte.trans hei) ⟨x, hxa, hxb⟩

/-- All six LOCAL free directions survive the stretch, including ±x across L.
The proof uses endpoint orders and finite positive windows, not rigid conjugacy. -/
theorem stretchPlate_locallyFree_iff (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q) (d : Dir) :
    LocallyFree (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) d ↔
      LocallyFree p q d := by
  rw [locallyFree_iff_box_local_order, locallyFree_iff_box_local_order]
  constructor
  · intro h a ha b hb
    apply (mapBox_local_order_iff (xStretchAxes L lam hlam) a b d).mp
    apply h
    · rw [stretchPlate_boxes L lam hlam p hp]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [stretchPlate_boxes L lam hlam q hq]
      exact List.mem_map.mpr ⟨b, hb, rfl⟩
  · intro h a ha b hb
    rw [stretchPlate_boxes L lam hlam p hp] at ha
    rw [stretchPlate_boxes L lam hlam q hq] at hb
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.mp hb
    exact (mapBox_local_order_iff (xStretchAxes L lam hlam) a₀ b₀ d).mpr
      (h a₀ ha₀ b₀ hb₀)

theorem stretchPlate_F (L lam : ℝ) (hlam : 0 < lam)
    (p q : Plate) (hp : InStretchRegion L p) (hq : InStretchRegion L q) :
    F (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) = F p q := by
  ext d
  simp only [mem_F]
  exact stretchPlate_locallyFree_iff L lam hlam p q hp hq d

theorem stretchPlate_FreeRays {P : Type*} [Fintype P] [DecidableEq P]
    (L lam : ℝ) (hlam : 0 < lam) (plates : P → Plate)
    (hplates : ∀ p, InStretchRegion L (plates p)) (p : P) :
    FreeRays (fun q => stretchPlate L lam hlam (plates q)) p = FreeRays plates p := by
  classical
  ext d
  simp only [FreeRays, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h q hqp
    rw [← stretchPlate_F L lam hlam (plates p) (plates q) (hplates p) (hplates q)]
    exact h q hqp
  · intro h q hqp
    rw [stretchPlate_F L lam hlam (plates p) (plates q) (hplates p) (hplates q)]
    exact h q hqp

#print axioms leftStretchOrderIso
#print axioms mapProfile
#print axioms mapBox_openSet
#print axioms stretchPlate_solid
#print axioms stretchPlate_faceContact_iff
#print axioms stretchPlate_collision_zero_iff
#print axioms stretchPlate_frontRegion
#print axioms stretchPlate_front_disjoint_iff
#print axioms stretchPlate_ray_free_iff
#print axioms box_locallyFree_iff_order
#print axioms stretchPlate_F
#print axioms stretchPlate_FreeRays

end BlockGeom
end Conj1
