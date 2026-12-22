import Mathlib
import Conj1.Model
import Conj1.Separation

/- -/

namespace Conj1
namespace BlockAxisPerm

def signed (b : Bool) (t : ℝ) : ℝ := if b then -t else t

@[simp] theorem signed_twice (b : Bool) (t : ℝ) : signed b (signed b t) = t := by
  cases b <;> simp [signed]

@[simp] theorem signed_zero (b : Bool) : signed b 0 = 0 := by
  cases b <;> simp [signed]

theorem signed_add (b : Bool) (s t : ℝ) :
    signed b (s + t) = signed b s + signed b t := by
  cases b <;> simp [signed, add_comm]

theorem signed_sub (b : Bool) (s t : ℝ) :
    signed b (s - t) = signed b s - signed b t := by
  cases b <;> simp [signed] <;> ring

theorem signed_mul (b : Bool) (s t : ℝ) : signed b (s * t) = s * signed b t := by
  cases b <;> simp [signed]

structure SignedPerm (ι : Type*) where
  perm : Equiv.Perm ι
  flip : ι → Bool

namespace SignedPerm

variable {ι : Type*} (s : SignedPerm ι)

def point (x : ι → ℝ) : ι → ℝ := fun j =>
  signed (s.flip (s.perm.symm j)) (x (s.perm.symm j))

@[simp] theorem point_apply (x : ι → ℝ) (i : ι) :
    s.point x (s.perm i) = signed (s.flip i) (x i) := by simp [point]

def pointEquiv : (ι → ℝ) ≃ (ι → ℝ) where
  toFun := s.point
  invFun := fun y i => signed (s.flip i) (y (s.perm i))
  left_inv x := by funext i; simp
  right_inv y := by funext j; simp [point]

theorem point_injective : Function.Injective s.point := s.pointEquiv.injective
theorem point_surjective : Function.Surjective s.point := s.pointEquiv.surjective

def homeomorph : (ι → ℝ) ≃ₜ (ι → ℝ) where
  toEquiv := s.pointEquiv
  continuous_toFun := by
    apply continuous_pi
    intro j
    change Continuous (fun x : ι → ℝ =>
      signed (s.flip (s.perm.symm j)) (x (s.perm.symm j)))
    cases s.flip (s.perm.symm j) <;> simp only [signed, Bool.false_eq_true,
      if_false, if_true] <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    change Continuous (fun y : ι → ℝ => signed (s.flip i) (y (s.perm i)))
    cases s.flip i <;> simp only [signed, Bool.false_eq_true,
      if_false, if_true] <;> fun_prop

@[simp] theorem point_zero : s.point 0 = 0 := by funext j; simp [point]

theorem image_interior (A : Set (ι → ℝ)) :
    s.point '' interior A = interior (s.point '' A) := s.homeomorph.image_interior A

theorem image_closure (A : Set (ι → ℝ)) :
    s.point '' closure A = closure (s.point '' A) := s.homeomorph.image_closure A

theorem point_add (x y : ι → ℝ) : s.point (x + y) = s.point x + s.point y := by
  funext j
  exact signed_add _ _ _

theorem point_sub (x y : ι → ℝ) : s.point (x - y) = s.point x - s.point y := by
  funext j
  exact signed_sub _ _ _

theorem point_smul (t : ℝ) (x : ι → ℝ) : s.point (t • x) = t • s.point x := by
  funext j
  exact signed_mul _ _ _

def lower (l h : ι → ℝ) : ι → ℝ := fun j =>
  if s.flip (s.perm.symm j) then -h (s.perm.symm j) else l (s.perm.symm j)

def upper (l h : ι → ℝ) : ι → ℝ := fun j =>
  if s.flip (s.perm.symm j) then -l (s.perm.symm j) else h (s.perm.symm j)

@[simp] theorem lower_apply (l h : ι → ℝ) (i : ι) :
    s.lower l h (s.perm i) = if s.flip i then -h i else l i := by simp [lower]

@[simp] theorem upper_apply (l h : ι → ℝ) (i : ι) :
    s.upper l h (s.perm i) = if s.flip i then -l i else h i := by simp [upper]

theorem ordered {l h : ι → ℝ} (hh : ∀ i, l i ≤ h i) :
    ∀ j, s.lower l h j ≤ s.upper l h j := by
  intro j
  obtain ⟨i, rfl⟩ := s.perm.surjective j
  simp only [lower_apply, upper_apply]
  cases s.flip i <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact hh i
  · exact neg_le_neg (hh i)

theorem positive {l h : ι → ℝ} (hh : ∀ i, l i < h i) :
    ∀ j, s.lower l h j < s.upper l h j := by
  intro j
  obtain ⟨i, rfl⟩ := s.perm.surjective j
  simp only [lower_apply, upper_apply]
  cases s.flip i <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact hh i
  · exact neg_lt_neg (hh i)

theorem closed_iff (l h x : ι → ℝ) :
    (∀ j, s.lower l h j ≤ s.point x j ∧ s.point x j ≤ s.upper l h j) ↔
      ∀ i, l i ≤ x i ∧ x i ≤ h i := by
  constructor
  · intro hx i
    have hi := hx (s.perm i)
    simp only [lower_apply, upper_apply, point_apply] at hi
    cases hf : s.flip i <;> simp [signed, hf] at hi ⊢ <;> tauto
  · intro hx j
    obtain ⟨i, rfl⟩ := s.perm.surjective j
    simp only [lower_apply, upper_apply, point_apply]
    have hi := hx i
    cases s.flip i <;> simp [signed] <;> tauto

theorem open_iff (l h x : ι → ℝ) :
    (∀ j, s.lower l h j < s.point x j ∧ s.point x j < s.upper l h j) ↔
      ∀ i, l i < x i ∧ x i < h i := by
  constructor
  · intro hx i
    have hi := hx (s.perm i)
    simp only [lower_apply, upper_apply, point_apply] at hi
    cases hf : s.flip i <;> simp [signed, hf] at hi ⊢ <;> tauto
  · intro hx j
    obtain ⟨i, rfl⟩ := s.perm.surjective j
    simp only [lower_apply, upper_apply, point_apply]
    have hi := hx i
    cases s.flip i <;> simp [signed] <;> tauto

end SignedPerm

abbrev Symmetry := SignedPerm Axis

def mapBox (s : Symmetry) (b : Box) : Box where
  lo := s.lower b.lo b.hi
  hi := s.upper b.lo b.hi
  ordered := s.ordered b.ordered

@[simp] theorem mem_mapBox_closed (s : Symmetry) (b : Box) (x : Point) :
    s.point x ∈ (mapBox s b).closed ↔ x ∈ b.closed := s.closed_iff _ _ _

@[simp] theorem mem_mapBox_open (s : Symmetry) (b : Box) (x : Point) :
    s.point x ∈ (mapBox s b).openSet ↔ x ∈ b.openSet := s.open_iff _ _ _

theorem mapBox_closed (s : Symmetry) (b : Box) :
    (mapBox s b).closed = s.point '' b.closed := by
  ext y
  obtain ⟨x, rfl⟩ := s.point_surjective y
  simp [Set.mem_image, s.point_injective.eq_iff]

theorem mapBox_open (s : Symmetry) (b : Box) :
    (mapBox s b).openSet = s.point '' b.openSet := by
  ext y
  obtain ⟨x, rfl⟩ := s.point_surjective y
  simp [Set.mem_image, s.point_injective.eq_iff]

theorem box_ext {b c : Box} (hl : b.lo = c.lo) (hh : b.hi = c.hi) : b = c := by
  cases b
  cases c
  cases hl
  cases hh
  rfl

theorem mapBox_translate (s : Symmetry) (b : Box) (u : Point) :
    mapBox s (b.translate u) = (mapBox s b).translate (s.point u) := by
  apply box_ext <;> funext j <;>
    obtain ⟨i, rfl⟩ := s.perm.surjective j <;>
    simp only [mapBox, Box.translate, SignedPerm.lower_apply,
      SignedPerm.upper_apply, SignedPerm.point_apply, Pi.add_apply] <;>
    cases s.flip i <;> simp [signed, add_comm]

/-- The two tangent indices, as a genuine finite equivalence. -/
def tangentEquiv (a : Axis) : Fin 2 ≃ {b : Axis // b ≠ a} where
  toFun j := ⟨a.tangent j, Axis.tangent_ne a j⟩
  invFun b := if b.val = a.tangent 0 then 0 else 1
  left_inv j := by
    fin_cases j <;> simp [Axis.tangent_zero_ne_one, Ne.symm (Axis.tangent_zero_ne_one a)]
  right_inv b := by
    apply Subtype.ext
    obtain hb | hb := Axis.eq_tangent_of_ne b.property
    · simp [hb]
    · simp [hb, Ne.symm (Axis.tangent_zero_ne_one a)]

def transverseEquiv (s : Symmetry) (a : Axis) :
    {b : Axis // b ≠ a} ≃ {b : Axis // b ≠ s.perm a} where
  toFun b := ⟨s.perm b, fun h => b.property (s.perm.injective h)⟩
  invFun b := ⟨s.perm.symm b, fun h => b.property (by simpa using congrArg s.perm h)⟩
  left_inv b := by apply Subtype.ext; simp
  right_inv b := by apply Subtype.ext; simp

def planeSymmetry (s : Symmetry) (a : Axis) : SignedPerm (Fin 2) where
  perm := ((tangentEquiv a).trans (transverseEquiv s a)).trans (tangentEquiv (s.perm a)).symm
  flip j := s.flip (a.tangent j)

theorem plane_tangent (s : Symmetry) (a : Axis) (j : Fin 2) :
    (s.perm a).tangent ((planeSymmetry s a).perm j) = s.perm (a.tangent j) := by
  have h := (tangentEquiv (s.perm a)).apply_symm_apply
    ((transverseEquiv s a) ((tangentEquiv a) j))
  exact congrArg Subtype.val h

theorem project_point (s : Symmetry) (a : Axis) (x : Point) :
    (s.perm a).project (s.point x) = (planeSymmetry s a).point (a.project x) := by
  funext j
  obtain ⟨i, rfl⟩ := (planeSymmetry s a).perm.surjective j
  change s.point x ((s.perm a).tangent ((planeSymmetry s a).perm i)) =
    (planeSymmetry s a).point (a.project x) ((planeSymmetry s a).perm i)
  rw [plane_tangent, SignedPerm.point_apply, SignedPerm.point_apply]
  rfl

def mapRect (s : SignedPerm (Fin 2)) (r : Rect) : Rect where
  lo := s.lower r.lo r.hi
  hi := s.upper r.lo r.hi
  positive := s.positive r.positive

@[simp] theorem mem_mapRect (s : SignedPerm (Fin 2)) (r : Rect) (x : PlanePoint) :
    s.point x ∈ (mapRect s r).closed ↔ x ∈ r.closed := s.closed_iff _ _ _

theorem map_profileSet (s : SignedPerm (Fin 2)) (rs : List Rect) :
    profileSet (rs.map (mapRect s)) = s.point '' profileSet rs := by
  ext y
  obtain ⟨x, rfl⟩ := s.point_surjective y
  simp [profileSet, List.mem_map, Set.mem_image, s.point_injective.eq_iff]

def mapProfile (s : SignedPerm (Fin 2)) (p : Profile) : Profile where
  rectangles := p.rectangles.map (mapRect s)
  connected_interior := by
    rw [map_profileSet, ← s.image_interior]
    exact p.connected_interior.image s.point s.homeomorph.continuous.continuousOn
  regular := by
    rw [map_profileSet, ← s.image_interior, ← s.image_closure,
      p.regular]

def mapPlate (s : Symmetry) (p : Plate) : Plate where
  normal := s.perm p.normal
  support := signed (s.flip p.normal) p.support
  halfThickness := p.halfThickness
  thickness_pos := p.thickness_pos
  profile := mapProfile (planeSymmetry s p.normal) p.profile

#print axioms mapProfile
#print axioms mapBox_translate

def SignedPerm.inverse {ι : Type*} (s : SignedPerm ι) : SignedPerm ι where
  perm := s.perm.symm
  flip j := s.flip (s.perm.symm j)

@[simp] theorem inverse_point {ι : Type*} (s : SignedPerm ι) (x : ι → ℝ) :
    s.inverse.point (s.point x) = x := by
  funext i
  simp [SignedPerm.inverse, SignedPerm.point]

@[simp] theorem point_inverse {ι : Type*} (s : SignedPerm ι) (x : ι → ℝ) :
    s.point (s.inverse.point x) = x := by
  funext i
  simp [SignedPerm.inverse, SignedPerm.point]

theorem mapBox_inverse (s : Symmetry) (b : Box) :
    mapBox s (mapBox s.inverse b) = b := by
  apply box_ext <;> funext j <;>
    simp only [mapBox, SignedPerm.lower, SignedPerm.upper, SignedPerm.inverse,
      Equiv.symm_symm, Equiv.apply_symm_apply] <;>
    cases s.flip (s.perm.symm j) <;> simp

theorem extrude_lo_normal (r : Rect) (a : Axis) (c h : ℝ) (hh : 0 ≤ h) :
    (r.extrude a c h hh).lo a = c - h := by simp [Rect.extrude]

theorem extrude_hi_normal (r : Rect) (a : Axis) (c h : ℝ) (hh : 0 ≤ h) :
    (r.extrude a c h hh).hi a = c + h := by simp [Rect.extrude]

theorem extrude_lo_tangent (r : Rect) (a : Axis) (c h : ℝ) (hh : 0 ≤ h) (j : Fin 2) :
    (r.extrude a c h hh).lo (a.tangent j) = r.lo j := by
  cases a <;> fin_cases j <;> simp [Rect.extrude, Axis.tangent]

theorem extrude_hi_tangent (r : Rect) (a : Axis) (c h : ℝ) (hh : 0 ≤ h) (j : Fin 2) :
    (r.extrude a c h hh).hi (a.tangent j) = r.hi j := by
  cases a <;> fin_cases j <;> simp [Rect.extrude, Axis.tangent]

theorem map_extrude (s : Symmetry) (r : Rect) (a : Axis) (c h : ℝ) (hh : 0 ≤ h) :
    mapBox s (r.extrude a c h hh) =
      (mapRect (planeSymmetry s a) r).extrude (s.perm a) (signed (s.flip a) c) h hh := by
  apply box_ext
  · funext b
    obtain ⟨i, rfl⟩ := s.perm.surjective b
    by_cases hi : i = a
    · subst i
      change s.lower _ _ (s.perm a) = _
      rw [SignedPerm.lower_apply, extrude_lo_normal, extrude_hi_normal, extrude_lo_normal]
      cases s.flip a <;> simp [signed] <;> ring
    · obtain ⟨j, hj⟩ := (tangentEquiv a).surjective ⟨i, hi⟩
      have he : a.tangent j = i := congrArg Subtype.val hj
      subst i
      change s.lower _ _ (s.perm (a.tangent j)) = _
      rw [SignedPerm.lower_apply, extrude_lo_tangent, extrude_hi_tangent,
        ← plane_tangent, extrude_lo_tangent]
      exact ((planeSymmetry s a).lower_apply r.lo r.hi j).symm
  · funext b
    obtain ⟨i, rfl⟩ := s.perm.surjective b
    by_cases hi : i = a
    · subst i
      change s.upper _ _ (s.perm a) = _
      rw [SignedPerm.upper_apply, extrude_lo_normal, extrude_hi_normal, extrude_hi_normal]
      cases s.flip a <;> simp [signed] <;> ring
    · obtain ⟨j, hj⟩ := (tangentEquiv a).surjective ⟨i, hi⟩
      have he : a.tangent j = i := congrArg Subtype.val hj
      subst i
      change s.upper _ _ (s.perm (a.tangent j)) = _
      rw [SignedPerm.upper_apply, extrude_lo_tangent, extrude_hi_tangent,
        ← plane_tangent, extrude_hi_tangent]
      exact ((planeSymmetry s a).upper_apply r.lo r.hi j).symm

theorem mapPlate_boxes (s : Symmetry) (p : Plate) :
    (mapPlate s p).boxes = p.boxes.map (mapBox s) := by
  simp only [Plate.boxes, mapPlate, mapProfile, List.map_map]
  congr 1
  funext r
  exact (map_extrude s r p.normal p.support p.halfThickness p.thickness_pos.le).symm

@[simp] theorem mem_mapPlate_solid (s : Symmetry) (p : Plate) (x : Point) :
    s.point x ∈ (mapPlate s p).solid ↔ x ∈ p.solid := by
  simp [Plate.solid, mapPlate_boxes, List.mem_map]

theorem mapPlate_solid (s : Symmetry) (p : Plate) :
    (mapPlate s p).solid = s.point '' p.solid := by
  ext y
  obtain ⟨x, rfl⟩ := s.point_surjective y
  simp [Set.mem_image, s.point_injective.eq_iff]

@[simp] theorem mem_mapPlate_interior (s : Symmetry) (p : Plate) (x : Point) :
    s.point x ∈ interior (mapPlate s p).solid ↔ x ∈ interior p.solid := by
  rw [mapPlate_solid, ← s.image_interior]
  simp [Set.mem_image, s.point_injective.eq_iff]

theorem collision_map (s : Symmetry) (p q : Plate) (u : Point) :
    Collision (mapPlate s p) (mapPlate s q) (s.point u) ↔ Collision p q u := by
  constructor
  · rintro ⟨a, ha, b, hb, y, hy, hz⟩
    rw [mapPlate_boxes] at ha hb
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
    obtain ⟨x, rfl⟩ := s.point_surjective y
    rw [← mapBox_translate, mem_mapBox_open] at hy
    exact ⟨a0, ha0, b0, hb0, x, hy, (mem_mapBox_open s b0 x).mp hz⟩
  · rintro ⟨a, ha, b, hb, x, hx, hy⟩
    refine ⟨mapBox s a, ?_, mapBox s b, ?_, s.point x, ?_, ?_⟩
    · rw [mapPlate_boxes]; exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · rw [mapPlate_boxes]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
    · rw [← mapBox_translate, mem_mapBox_open]; exact hx
    · exact (mem_mapBox_open s b x).mpr hy

theorem touching_map (s : Symmetry) (p q : Plate) :
    Touching (mapPlate s p) (mapPlate s q) ↔ Touching p q := by
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨x, rfl⟩ := s.point_surjective y
    exact ⟨x, (mem_mapPlate_solid s p x).mp hy, (mem_mapPlate_solid s q x).mp hz⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨s.point x, (mem_mapPlate_solid s p x).mpr hx, (mem_mapPlate_solid s q x).mpr hy⟩

def mkDir : Axis → Bool → Dir
  | .x, false => .posX
  | .x, true => .negX
  | .y, false => .posY
  | .y, true => .negY
  | .z, false => .posZ
  | .z, true => .negZ

def dirNegative : Dir → Bool
  | .posX | .posY | .posZ => false
  | .negX | .negY | .negZ => true

@[simp] theorem mkDir_axis (a : Axis) (b : Bool) : (mkDir a b).axis = a := by
  cases a <;> cases b <;> rfl

theorem mkDir_sign (a : Axis) (b : Bool) : (mkDir a b).sign = signed b 1 := by
  cases a <;> cases b <;> rfl

def mapDir (s : Symmetry) (d : Dir) : Dir :=
  mkDir (s.perm d.axis) (if s.flip d.axis then !(dirNegative d) else dirNegative d)

@[simp] theorem mapDir_axis (s : Symmetry) (d : Dir) :
    (mapDir s d).axis = s.perm d.axis := by simp [mapDir]

theorem mapDir_sign (s : Symmetry) (d : Dir) :
    (mapDir s d).sign = signed (s.flip d.axis) d.sign := by
  rw [mapDir, mkDir_sign]
  cases hf : s.flip d.axis <;> cases d <;> simp_all [dirNegative, Dir.sign, signed]

theorem dir_ext {d e : Dir} (ha : d.axis = e.axis) (hs : d.sign = e.sign) : d = e := by
  cases d <;> cases e <;> simp_all [Dir.axis, Dir.sign] <;> norm_num at hs

theorem mapDir_injective (s : Symmetry) : Function.Injective (mapDir s) := by
  intro d e he
  have ha := congrArg Dir.axis he
  simp only [mapDir_axis] at ha
  have ha' := s.perm.injective ha
  have hs := congrArg Dir.sign he
  simp only [mapDir_sign, ha'] at hs
  apply dir_ext ha'
  simpa using congrArg (signed (s.flip e.axis)) hs

theorem mapDir_surjective (s : Symmetry) : Function.Surjective (mapDir s) :=
  Finite.surjective_of_injective (mapDir_injective s)

theorem mapDir_vec (s : Symmetry) (d : Dir) : s.point d.vec = (mapDir s d).vec := by
  funext j
  obtain ⟨i, rfl⟩ := s.perm.surjective j
  by_cases hi : i = d.axis
  · subst i
    simp [Dir.vec, mapDir_axis, SignedPerm.point_apply, mapDir_sign]
  · simp [Dir.vec, mapDir_axis, SignedPerm.point_apply, hi,
      s.perm.injective.ne hi]

theorem map_displacement (s : Symmetry) (d : Dir) (t : ℝ) :
    s.point (d.displacement t) = (mapDir s d).displacement t := by
  rw [Dir.displacement, s.point_smul, mapDir_vec]
  rfl

theorem locallyFree_map (s : Symmetry) (p q : Plate) (d : Dir) :
    LocallyFree (mapPlate s p) (mapPlate s q) (mapDir s d) ↔ LocallyFree p q d := by
  unfold LocallyFree
  simp only [← map_displacement, collision_map]

@[simp] theorem mem_F_map (s : Symmetry) (p q : Plate) (d : Dir) :
    mapDir s d ∈ F (mapPlate s p) (mapPlate s q) ↔ d ∈ F p q := by
  simp only [mem_F, locallyFree_map]

theorem F_map (s : Symmetry) (p q : Plate) :
    F (mapPlate s p) (mapPlate s q) = (F p q).image (mapDir s) := by
  classical
  ext e
  obtain ⟨d, rfl⟩ := mapDir_surjective s e
  simp [Finset.mem_image, (mapDir_injective s).eq_iff, locallyFree_map]

theorem realJoint_map (s : Symmetry) (p q : Plate) :
    RealJoint (mapPlate s p) (mapPlate s q) ↔ RealJoint p q := by
  constructor
  · rintro ⟨⟨d, hd⟩, e, f, he, hf, hax⟩
    obtain ⟨d, rfl⟩ := mapDir_surjective s d
    obtain ⟨e, rfl⟩ := mapDir_surjective s e
    obtain ⟨f, rfl⟩ := mapDir_surjective s f
    exact ⟨⟨d, (mem_F_map s p q d).mp hd⟩, e, f,
      fun h => he ((mem_F_map s p q e).mpr h),
      fun h => hf ((mem_F_map s p q f).mpr h),
      fun h => hax (by simp only [mapDir_axis, h])⟩
  · rintro ⟨⟨d, hd⟩, e, f, he, hf, hax⟩
    refine ⟨⟨mapDir s d, (mem_F_map s p q d).mpr hd⟩, mapDir s e, mapDir s f,
      fun h => he ((mem_F_map s p q e).mp h),
      fun h => hf ((mem_F_map s p q f).mp h), ?_⟩
    intro h
    apply hax
    apply s.perm.injective
    simpa only [mapDir_axis] using h

def mapSegment (s : Symmetry) (a : AxisSegment) : AxisSegment :=
  ⟨mapDir s a.direction, a.length, a.length_pos⟩

@[simp] theorem mapSegment_offset (s : Symmetry) (a : AxisSegment) :
    (mapSegment s a).offset = s.point a.offset := (map_displacement s _ _).symm

def mapPath (s : Symmetry) (p : AxisPath) : AxisPath :=
  ⟨p.segments.map (mapSegment s), mapDir s p.finalDirection⟩

theorem map_prefixEnd (s : Symmetry) (ss : List AxisSegment) :
    prefixEnd (ss.map (mapSegment s)) = s.point (prefixEnd ss) := by
  induction ss with
  | nil => simp [prefixEnd]
  | cons a ss ih => simp only [List.map_cons, prefixEnd, mapSegment_offset, ih, s.point_add]

theorem map_prefixTrace (s : Symmetry) (ss : List AxisSegment) (u : Point) :
    s.point u ∈ prefixTrace (ss.map (mapSegment s)) ↔ u ∈ prefixTrace ss := by
  induction ss generalizing u with
  | nil =>
      change s.point u = 0 ↔ u = 0
      constructor
      · intro hu
        apply s.point_injective
        simpa using hu
      · intro hu
        subst u
        exact s.point_zero
  | cons a ss ih =>
      simp only [List.map_cons, prefixTrace, Set.mem_union, Set.mem_setOf_eq,
        mapSegment, ← map_displacement, s.point_injective.eq_iff,
        AxisSegment.offset, ← s.point_sub, ih]

theorem mapPath_trace (s : Symmetry) (p : AxisPath) (u : Point) :
    s.point u ∈ (mapPath s p).trace ↔ u ∈ p.trace := by
  simp only [AxisPath.trace, mapPath, Set.mem_union, map_prefixTrace,
    Set.mem_setOf_eq, map_prefixEnd, ← map_displacement, ← s.point_add,
    s.point_injective.eq_iff]

theorem wholeMotionFree_map {P : Type*} [DecidableEq P] (s : Symmetry)
    (plates : P → Plate) (S T : Finset P) (p : AxisPath) :
    WholeMotionFree (fun a => mapPlate s (plates a)) S T (mapPath s p) ↔
      WholeMotionFree plates S T p := by
  constructor
  · intro h a ha b hb u hu hc
    exact h a ha b hb (s.point u) ((mapPath_trace s p u).mpr hu)
      ((collision_map s _ _ u).mpr hc)
  · intro h a ha b hb v hv hc
    obtain ⟨u, rfl⟩ := s.point_surjective v
    exact h a ha b hb u ((mapPath_trace s p u).mp hv) ((collision_map s _ _ u).mp hc)

theorem separable_map {P : Type*} [DecidableEq P] (s : Symmetry)
    {plates : P → Plate} {U : Finset P} (h : Separable plates U) :
    Separable (fun a => mapPlate s (plates a)) U := by
  induction h with
  | singleton p => exact .singleton p
  | split hs ht hd hu hm _ _ ihs iht =>
      obtain ⟨p, hp⟩ := hm
      exact .split hs ht hd hu ⟨mapPath s p, (wholeMotionFree_map s _ _ _ p).mpr hp⟩ ihs iht

def mapFace (s : Symmetry) {a : Axis} (f : FacePatch a) : FacePatch (s.perm a) where
  box := mapBox s f.box
  flat := by
    change s.lower _ _ (s.perm a) = s.upper _ _ (s.perm a)
    simp only [SignedPerm.lower_apply, SignedPerm.upper_apply, f.flat]
  positive b hb := by
    obtain ⟨i, rfl⟩ := s.perm.surjective b
    have hi : i ≠ a := fun h => hb (congrArg s.perm h)
    change s.lower _ _ (s.perm i) < s.upper _ _ (s.perm i)
    simp only [SignedPerm.lower_apply, SignedPerm.upper_apply]
    cases s.flip i <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact f.positive i hi
    · exact neg_lt_neg (f.positive i hi)

theorem face_surjective (s : Symmetry) {a b : Axis} (hab : b = s.perm a)
    (f : FacePatch b) : ∃ g : FacePatch a, mapBox s g.box = f.box := by
  have hi : s.perm.symm b = a := by rw [hab]; simp
  let g : FacePatch a := {
    box := mapBox s.inverse f.box
    flat := by
      have h := (mapFace s.inverse f).flat
      simpa only [SignedPerm.inverse, hi] using h
    positive := by
      intro c hc
      have hc' : c ≠ s.inverse.perm b := by simpa only [SignedPerm.inverse, hi] using hc
      exact (mapFace s.inverse f).positive c hc' }
  exact ⟨g, mapBox_inverse s f.box⟩

theorem faceContact_map (s : Symmetry) (p q : Plate) :
    FaceContact (mapPlate s p) (mapPlate s q) ↔ FaceContact p q := by
  constructor
  · rintro ⟨b, f, hf⟩
    obtain ⟨a, rfl⟩ := s.perm.surjective b
    obtain ⟨g, hg⟩ := face_surjective s rfl f
    refine ⟨a, g, ?_⟩
    intro x hx
    have hx' : s.point x ∈ f.box.closed := by
      rw [← hg, mem_mapBox_closed]; exact hx
    exact ⟨(mem_mapPlate_solid s p x).mp (hf hx').1,
      (mem_mapPlate_solid s q x).mp (hf hx').2⟩
  · rintro ⟨a, f, hf⟩
    refine ⟨s.perm a, mapFace s f, ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := s.point_surjective y
    have hx : x ∈ f.box.closed := (mem_mapBox_closed s f.box x).mp hy
    exact ⟨(mem_mapPlate_solid s p x).mpr (hf hx).1,
      (mem_mapPlate_solid s q x).mpr (hf hx).2⟩

theorem mem_mapFace_relInterior (s : Symmetry) {a : Axis} (f : FacePatch a) (x : Point) :
    s.point x ∈ (mapFace s f).relInterior ↔ x ∈ f.relInterior := by
  have hn : s.point x (s.perm a) = (mapBox s f.box).lo (s.perm a) ↔
      x a = f.box.lo a := by
    change s.point x (s.perm a) = s.lower _ _ (s.perm a) ↔ _
    simp only [SignedPerm.point_apply, SignedPerm.lower_apply]
    cases s.flip a <;> simp [signed, f.flat]
  have ht (i : Axis) :
      ((mapBox s f.box).lo (s.perm i) < s.point x (s.perm i) ∧
       s.point x (s.perm i) < (mapBox s f.box).hi (s.perm i)) ↔
        f.box.lo i < x i ∧ x i < f.box.hi i := by
    change (s.lower _ _ (s.perm i) < s.point x (s.perm i) ∧
      s.point x (s.perm i) < s.upper _ _ (s.perm i)) ↔ _
    simp only [SignedPerm.lower_apply, SignedPerm.upper_apply, SignedPerm.point_apply]
    cases s.flip i <;> simp [signed, and_comm]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨hn.mp hx, fun i hi => (ht i).mp (hy (s.perm i) (s.perm.injective.ne hi))⟩
  · rintro ⟨hx, hy⟩
    refine ⟨hn.mpr hx, ?_⟩
    intro j hj
    obtain ⟨i, rfl⟩ := s.perm.surjective j
    exact (ht i).mpr (hy i (fun hi => hj (congrArg s.perm hi)))

theorem outward_map (s : Symmetry) (p : Plate) (d : Dir) (f : FacePatch d.axis)
    (g : FacePatch (mapDir s d).axis) (hg : g.box = mapBox s f.box) :
    IsOutwardFace (mapPlate s p) (mapDir s d) g ↔ IsOutwardFace p d f := by
  have hclosed (x : Point) : s.point x ∈ g.box.closed ↔ x ∈ f.box.closed := by
    rw [hg, mem_mapBox_closed]
  have hrel (x : Point) : s.point x ∈ g.relInterior ↔ x ∈ f.relInterior := by
    change (s.point x (mapDir s d).axis = g.box.lo (mapDir s d).axis ∧
      ∀ b, b ≠ (mapDir s d).axis → g.box.lo b < s.point x b ∧ s.point x b < g.box.hi b) ↔ _
    rw [hg, mapDir_axis]
    exact mem_mapFace_relInterior s f x
  have hstep (x : Point) (t : ℝ) :
      (s.point x - (mapDir s d).displacement t ∈ interior (mapPlate s p).solid ∧
       s.point x + (mapDir s d).displacement t ∉ (mapPlate s p).solid) ↔
      (x - d.displacement t ∈ interior p.solid ∧ x + d.displacement t ∉ p.solid) := by
    rw [← map_displacement, ← s.point_sub, ← s.point_add,
      mem_mapPlate_interior, mem_mapPlate_solid]
  constructor
  · rintro ⟨hc, hf⟩
    refine ⟨fun x hx => (mem_mapPlate_solid s p x).mp (hc ((hclosed x).mpr hx)), ?_⟩
    intro x hx
    obtain ⟨ε, hε, he⟩ := hf (s.point x) ((hrel x).mpr hx)
    exact ⟨ε, hε, fun t ht hlt => (hstep x t).mp (he t ht hlt)⟩
  · rintro ⟨hc, hf⟩
    constructor
    · intro y hy
      obtain ⟨x, rfl⟩ := s.point_surjective y
      exact (mem_mapPlate_solid s p x).mpr (hc ((hclosed x).mp hy))
    · intro y hy
      obtain ⟨x, rfl⟩ := s.point_surjective y
      obtain ⟨ε, hε, he⟩ := hf x ((hrel x).mp hy)
      exact ⟨ε, hε, fun t ht hlt => (hstep x t).mpr (he t ht hlt)⟩

theorem side_map (s : Symmetry) (p : Plate) (d : Dir) (x : Point) :
    s.point x ∈ Side (mapPlate s p) (mapDir s d) ↔ x ∈ Side p d := by
  constructor
  · rintro ⟨g, hg, hx⟩
    obtain ⟨f, hf⟩ := face_surjective s (mapDir_axis s d) g
    refine ⟨f, (outward_map s p d f g hf.symm).mp hg, ?_⟩
    rw [← hf, mem_mapBox_closed] at hx
    exact hx
  · rintro ⟨f, hf, hx⟩
    let g : FacePatch (mapDir s d).axis := {
      box := mapBox s f.box
      flat := by rw [mapDir_axis]; exact (mapFace s f).flat
      positive := by
        intro b hb
        exact (mapFace s f).positive b (by simpa only [mapDir_axis] using hb) }
    exact ⟨g, (outward_map s p d f g rfl).mpr hf, (mem_mapBox_closed s f.box x).mpr hx⟩

theorem frontRegion_map (s : Symmetry) (p : Plate) (d : Dir) (x : Point) :
    s.point x ∈ FrontRegion (mapPlate s p) (mapDir s d) ↔ x ∈ FrontRegion p d := by
  constructor
  · rintro ⟨v, hv, t, ht, he⟩
    obtain ⟨y, rfl⟩ := s.point_surjective v
    refine ⟨y, (side_map s p d y).mp hv, t, ht, ?_⟩
    apply s.point_injective
    simpa only [s.point_add, map_displacement] using he
  · rintro ⟨y, hy, t, ht, rfl⟩
    exact ⟨s.point y, (side_map s p d y).mpr hy, t, ht, by
      rw [s.point_add, map_displacement]⟩

theorem handRule_map {P : Type*} [Fintype P] [DecidableEq P] (s : Symmetry)
    (plates : P → Plate) (p : P) :
    HandRule (fun a => mapPlate s (plates a)) p ↔ HandRule plates p := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨d, rfl⟩ := mapDir_surjective s e
    refine ⟨d, ?_⟩
    intro q hq
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (he q hq) ((frontRegion_map s _ d x).mpr hx)
      ((mem_mapPlate_solid s _ x).mpr hy)
  · rintro ⟨d, hd⟩
    refine ⟨mapDir s d, ?_⟩
    intro q hq
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨x, rfl⟩ := s.point_surjective y
    exact Set.disjoint_left.mp (hd q hq) ((frontRegion_map s _ d x).mp hy)
      ((mem_mapPlate_solid s _ x).mp hz)

theorem freeRays_map {P : Type*} [Fintype P] [DecidableEq P] (s : Symmetry)
    (plates : P → Plate) (p : P) :
    FreeRays (fun a => mapPlate s (plates a)) p = (FreeRays plates p).image (mapDir s) := by
  classical
  ext e
  obtain ⟨d, rfl⟩ := mapDir_surjective s e
  simp [FreeRays, Finset.mem_image, (mapDir_injective s).eq_iff, locallyFree_map]

theorem freeRays_card_map {P : Type*} [Fintype P] [DecidableEq P] (s : Symmetry)
    (plates : P → Plate) (p : P) :
    (FreeRays (fun a => mapPlate s (plates a)) p).card = (FreeRays plates p).card := by
  rw [freeRays_map]
  exact Finset.card_image_of_injective _ (mapDir_injective s)

theorem cutFree_map {P : Type*} [DecidableEq P] (s : Symmetry) (plates : P → Plate)
    (U S : Finset P) (d : Dir) :
    CutFree (fun a => mapPlate s (plates a)) U S (mapDir s d) ↔ CutFree plates U S d := by
  simp only [CutFree, mem_F_map]

theorem localLock_map {P : Type*} [Fintype P] [DecidableEq P] (s : Symmetry)
    (plates : P → Plate) (K : Finset P) :
    Conj1.LocalLock (fun a => mapPlate s (plates a)) K ↔ Conj1.LocalLock plates K := by
  constructor
  · intro h S hs hn hk hc d hd
    exact h S hs hn hk hc (mapDir s d) ((cutFree_map s plates _ _ d).mpr hd)
  · intro h S hs hn hk hc e he
    obtain ⟨d, rfl⟩ := mapDir_surjective s e
    exact h S hs hn hk hc d ((cutFree_map s plates _ _ d).mp he)

def mapInputRectangle (s : Symmetry) (r : InputRectangle) : InputRectangle where
  normal := s.perm r.normal
  support := signed (s.flip r.normal) r.support
  bounds := mapBox s r.bounds
  lower_normal := by
    change s.lower _ _ (s.perm r.normal) = _
    simp [SignedPerm.lower_apply, r.lower_normal, r.upper_normal, signed]
  upper_normal := by
    change s.upper _ _ (s.perm r.normal) = _
    simp [SignedPerm.upper_apply, r.lower_normal, r.upper_normal, signed]
  positive := by
    let f : FacePatch r.normal := ⟨r.bounds, r.lower_normal.trans r.upper_normal.symm, r.positive⟩
    exact (mapFace s f).positive

theorem overlap_le_map (s : Symmetry) (b c : Box) (i : Axis) :
    max ((mapBox s b).lo (s.perm i)) ((mapBox s c).lo (s.perm i)) ≤
      min ((mapBox s b).hi (s.perm i)) ((mapBox s c).hi (s.perm i)) ↔
      max (b.lo i) (c.lo i) ≤ min (b.hi i) (c.hi i) := by
  change max (s.lower _ _ (s.perm i)) (s.lower _ _ (s.perm i)) ≤
    min (s.upper _ _ (s.perm i)) (s.upper _ _ (s.perm i)) ↔ _
  simp only [SignedPerm.lower_apply, SignedPerm.upper_apply]
  cases s.flip i <;> simp [max_le_iff, le_min_iff] <;> tauto

theorem overlap_lt_map (s : Symmetry) (b c : Box) (i : Axis) :
    max ((mapBox s b).lo (s.perm i)) ((mapBox s c).lo (s.perm i)) <
      min ((mapBox s b).hi (s.perm i)) ((mapBox s c).hi (s.perm i)) ↔
      max (b.lo i) (c.lo i) < min (b.hi i) (c.hi i) := by
  change max (s.lower _ _ (s.perm i)) (s.lower _ _ (s.perm i)) <
    min (s.upper _ _ (s.perm i)) (s.upper _ _ (s.perm i)) ↔ _
  simp only [SignedPerm.lower_apply, SignedPerm.upper_apply]
  cases s.flip i <;> simp [max_lt_iff, lt_min_iff] <;> tauto

theorem inputContact_map (s : Symmetry) (r q : InputRectangle) :
    InputContact (mapInputRectangle s r) (mapInputRectangle s q) ↔ InputContact r q := by
  constructor
  · rintro ⟨hn, hov, j, hjr, hjq, hlen⟩
    refine ⟨fun h => hn (congrArg s.perm h), ?_, ?_⟩
    · intro i
      exact (overlap_le_map s r.bounds q.bounds i).mp (hov (s.perm i))
    · obtain ⟨i, rfl⟩ := s.perm.surjective j
      exact ⟨i, fun h => hjr (congrArg s.perm h), fun h => hjq (congrArg s.perm h),
        (overlap_lt_map s r.bounds q.bounds i).mp hlen⟩
  · rintro ⟨hn, hov, i, hir, hiq, hlen⟩
    refine ⟨fun h => hn (s.perm.injective h), ?_, s.perm i,
      s.perm.injective.ne hir, s.perm.injective.ne hiq,
      (overlap_lt_map s r.bounds q.bounds i).mpr hlen⟩
    intro j
    obtain ⟨i, rfl⟩ := s.perm.surjective j
    exact (overlap_le_map s r.bounds q.bounds i).mpr (hov i)

theorem endpointContact_map (s : Symmetry) (r q : InputRectangle) :
    EndpointContact (mapInputRectangle s r) (mapInputRectangle s q) ↔ EndpointContact r q := by
  simp only [EndpointContact, mapInputRectangle, mapBox, SignedPerm.lower_apply,
    SignedPerm.upper_apply]
  cases s.flip r.normal <;> cases s.flip q.normal <;> simp [signed] <;> tauto

def mapFrame {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) (frame : EndpointFrame V) : EndpointFrame V where
  rectangle v := mapInputRectangle s (frame.rectangle v)
  graph := frame.graph
  adjacency u v := (frame.adjacency u v).trans (inputContact_map s _ _).symm
  endpoint u v huv := (endpointContact_map s _ _).mpr (frame.endpoint u v huv)

/-- The actual Design is transported.  All labels, auxiliary hosts, and key
membership stay identical.  Normal/support data are transformed with the
input frame; every geometric condition is proved above. -/
def mapDesign {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) {frame : EndpointFrame V} (D : Design frame) : Design (mapFrame s frame) where
  numAux := D.numAux
  plate p := mapPlate s (D.plate p)
  h := D.h
  h_pos := D.h_pos
  common_thickness := D.common_thickness
  original_normal v := congrArg s.perm (D.original_normal v)
  original_support v := by
    change signed (s.flip (D.plate (.inl v)).normal) (D.plate (.inl v)).support =
      signed (s.flip (frame.rectangle v).normal) (frame.rectangle v).support
    rw [D.original_normal, D.original_support]
  interior_disjoint p q hpq := by
    have he := collision_map s (D.plate p) (D.plate q) 0
    rw [s.point_zero] at he
    exact fun hc => D.interior_disjoint p q hpq (he.mp hc)
  contacts u v huv := (D.contacts u v huv).trans (faceContact_map s _ _).symm
  nonedges_disjoint u v huv hne ht := D.nonedges_disjoint u v huv hne ((touching_map s _ _).mp ht)
  real_joint u v huv := (realJoint_map s _ _).mpr (D.real_joint u v huv)
  hostLeft := D.hostLeft
  hostRight := D.hostRight
  host_edge := D.host_edge
  auxiliary_contact w p hp ht := D.auxiliary_contact w p hp ((touching_map s _ _).mp ht)
  keys := D.keys
  auxiliary_key := D.auxiliary_key
  unique_free k hk := by rw [freeRays_card_map]; exact D.unique_free k hk
  keys_nontouching k hk l hl hkl ht := D.keys_nontouching k hk l hl hkl ((touching_map s _ _).mp ht)
  hand_rule k hk := (handRule_map s D.plate k).mpr (D.hand_rule k hk)
  separable := separable_map s D.separable
  locked := (localLock_map s D.plate D.keys).mpr D.locked

@[simp] theorem mapDesign_keyCount {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) {frame : EndpointFrame V} (D : Design frame) :
    (mapDesign s D).keyCount = D.keyCount := rfl

@[simp] theorem mapDesign_numAux {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) {frame : EndpointFrame V} (D : Design frame) :
    (mapDesign s D).numAux = D.numAux := rfl

@[simp] theorem mapFrame_graph {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) (frame : EndpointFrame V) :
    (mapFrame s frame).graph = frame.graph := rfl

def renameAxis (a b : Axis) : Symmetry := ⟨Equiv.swap a b, fun _ => false⟩

def reflectAxis (a : Axis) : Symmetry := ⟨Equiv.refl Axis, fun b => decide (b = a)⟩

theorem renameAxis_normal (a b : Axis) : (renameAxis a b).perm a = b := by
  simp [renameAxis]

theorem prescribed_key_normal_z {V : Type*} [Fintype V] [DecidableEq V]
    (frame : EndpointFrame V) (K : V) :
    ((mapFrame (renameAxis (frame.rectangle K).normal .z) frame).rectangle K).normal = .z := by
  exact renameAxis_normal _ _

#print axioms mapDesign
#print axioms frontRegion_map
#print axioms F_map
#print axioms separable_map

@[simp] theorem SignedPerm.inverse_inverse {ι : Type*} (s : SignedPerm ι) :
    s.inverse.inverse = s := by
  cases s
  simp [SignedPerm.inverse]

theorem mapBox_inverse_left (s : Symmetry) (b : Box) :
    mapBox s.inverse (mapBox s b) = b := by
  simpa only [SignedPerm.inverse_inverse] using mapBox_inverse s.inverse b

theorem inputRectangle_ext {r q : InputRectangle} (hn : r.normal = q.normal)
    (hs : r.support = q.support) (hb : r.bounds = q.bounds) : r = q := by
  cases r
  cases q
  cases hn
  cases hs
  cases hb
  rfl

@[simp] theorem mapInputRectangle_inverse (s : Symmetry) (r : InputRectangle) :
    mapInputRectangle s.inverse (mapInputRectangle s r) = r := by
  apply inputRectangle_ext
  · exact s.perm.symm_apply_apply r.normal
  · change signed (s.flip (s.perm.symm (s.perm r.normal)))
      (signed (s.flip r.normal) r.support) = r.support
    simp
  · exact mapBox_inverse_left s r.bounds

theorem endpointFrame_ext {V : Type*} [Fintype V] [DecidableEq V]
    {f g : EndpointFrame V} (hr : f.rectangle = g.rectangle) (hg : f.graph = g.graph) :
    f = g := by
  cases f
  cases g
  cases hr
  cases hg
  rfl

@[simp] theorem mapFrame_inverse {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) (frame : EndpointFrame V) :
    mapFrame s.inverse (mapFrame s frame) = frame := by
  apply endpointFrame_ext
  · funext v
    exact mapInputRectangle_inverse s (frame.rectangle v)
  · rfl

def castDesign {V : Type*} [Fintype V] [DecidableEq V]
    {f g : EndpointFrame V} (h : f = g) (D : Design f) : Design g := h ▸ D

@[simp] theorem castDesign_numAux {V : Type*} [Fintype V] [DecidableEq V]
    {f g : EndpointFrame V} (h : f = g) (D : Design f) :
    (castDesign h D).numAux = D.numAux := by cases h; rfl

@[simp] theorem castDesign_keyCount {V : Type*} [Fintype V] [DecidableEq V]
    {f g : EndpointFrame V} (h : f = g) (D : Design f) :
    (castDesign h D).keyCount = D.keyCount := by cases h; rfl

def onlyOriginalKey {V : Type*} [Fintype V] [DecidableEq V]
    {frame : EndpointFrame V} (D : Design frame) (K : V) : Prop :=
  ∀ p : D.Part, p ∈ D.keys ↔ p = Sum.inl K

@[simp] theorem castDesign_onlyOriginalKey {V : Type*} [Fintype V] [DecidableEq V]
    {f g : EndpointFrame V} (h : f = g) (D : Design f) (K : V) :
    onlyOriginalKey (castDesign h D) K ↔ onlyOriginalKey D K := by cases h; rfl

@[simp] theorem mapDesign_onlyOriginalKey {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) {frame : EndpointFrame V} (D : Design frame) (K : V) :
    onlyOriginalKey (mapDesign s D) K ↔ onlyOriginalKey D K := Iff.rfl

/-- Pull a construction on the renamed/reflected input back to its original
input. This is the usable WLOG rule; it is not just normalizing an input. -/
def pullbackDesign {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) {frame : EndpointFrame V} (D : Design (mapFrame s frame)) : Design frame :=
  castDesign (mapFrame_inverse s frame) (mapDesign s.inverse D)

@[simp] theorem pullbackDesign_numAux {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) {frame : EndpointFrame V} (D : Design (mapFrame s frame)) :
    (pullbackDesign s D).numAux = D.numAux := by simp [pullbackDesign]

@[simp] theorem pullbackDesign_keyCount {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) {frame : EndpointFrame V} (D : Design (mapFrame s frame)) :
    (pullbackDesign s D).keyCount = D.keyCount := by simp [pullbackDesign]

@[simp] theorem pullbackDesign_onlyOriginalKey {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) {frame : EndpointFrame V} (D : Design (mapFrame s frame)) (K : V) :
    onlyOriginalKey (pullbackDesign s D) K ↔ onlyOriginalKey D K := by simp [pullbackDesign]

theorem exists_prescribed_key_map_iff {V : Type*} [Fintype V] [DecidableEq V]
    (s : Symmetry) (frame : EndpointFrame V) (K : V) :
    (∃ D : Design (mapFrame s frame), D.numAux = 0 ∧ onlyOriginalKey D K) ↔
      ∃ D : Design frame, D.numAux = 0 ∧ onlyOriginalKey D K := by
  constructor
  · rintro ⟨D, haux, hk⟩
    exact ⟨pullbackDesign s D, by simpa using haux, by simpa using hk⟩
  · rintro ⟨D, haux, hk⟩
    exact ⟨mapDesign s D, haux, hk⟩

#print axioms mapFrame_inverse
#print axioms pullbackDesign
#print axioms exists_prescribed_key_map_iff

end BlockAxisPerm
end Conj1
