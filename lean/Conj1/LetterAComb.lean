import Conj1.GlueGeomProfiles

/-!
# Letter A: the explicit comb rectangles

This file formalizes the nine rows of the distinct-support construction.
It proves nondegeneracy and positive-interior attachment of every tooth to
its core. The resulting finite unions are genuine `Model.Profile`s, with
exactly one rectangle per core or tooth. Pairwise contact exactness and
the polygonal-disk condition are separate obligations, not assumptions
hidden in the profile constructor.
-/

noncomputable section

namespace Conj1.LetterA

open scoped BigOperators

structure CombParameters where
  R : ℝ
  rho : ℝ
  q : ℕ
  radius : 1 ≤ R
  width_pos : 0 < rho
  width_le : rho ≤ 1 / 100

namespace CombParameters

variable (p : CombParameters)

def bottom : ℝ := -4 * p.R - (p.q : ℝ) - 2
def height (e : Fin p.q) : ℝ := -4 * p.R - ((e.val : ℝ) + 1)
def eta (a : ℝ) : ℝ := -8 * p.R + a
def xi (b : ℝ) : ℝ := 8 * p.R + b

theorem radius_pos : 0 < p.R := lt_of_lt_of_le zero_lt_one p.radius

theorem support_bounds {a : ℝ} (ha : |a| < p.R) : -p.R < a ∧ a < p.R :=
  abs_lt.mp ha

theorem height_bounds (e : Fin p.q) :
    p.bottom < p.height e ∧ p.height e < p.R + p.rho := by
  have he : (e.val : ℝ) < p.q := by exact_mod_cast e.isLt
  have he0 : (0 : ℝ) ≤ e.val := by positivity
  dsimp [bottom, height]
  constructor <;> linarith [p.radius, p.width_pos]

end CombParameters

/-- A rectangle with named scalar endpoints. -/
def combRect (l₀ u₀ l₁ u₁ : ℝ) (h₀ : l₀ < u₀) (h₁ : l₁ < u₁) : Rect where
  lo := ![l₀, l₁]
  hi := ![u₀, u₁]
  positive j := by
    fin_cases j
    · exact h₀
    · exact h₁

theorem mem_combRect_interior (l₀ u₀ l₁ u₁ : ℝ)
    (h₀ : l₀ < u₀) (h₁ : l₁ < u₁) (x : PlanePoint) :
    x ∈ interior (combRect l₀ u₀ l₁ u₁ h₀ h₁).closed ↔
      (l₀ < x 0 ∧ x 0 < u₀) ∧ (l₁ < x 1 ∧ x 1 < u₁) := by
  rw [GlueGeom.rect_interior_eq_pi]
  constructor
  · intro h
    exact ⟨h 0 (Set.mem_univ _), h 1 (Set.mem_univ _)⟩
  · rintro ⟨h0, h1⟩ j _
    fin_cases j
    · exact h0
    · exact h1

namespace CombParameters

variable (p : CombParameters)

def xCore : Rect :=
  combRect (-4 * p.R - p.rho) (-4 * p.R + p.rho) p.bottom (p.R + p.rho)
    (by linarith [p.width_pos])
    (by dsimp [bottom]; have hq : (0 : ℝ) ≤ p.q := by positivity
        linarith [p.radius, p.width_pos])

def yCore : Rect :=
  combRect (4 * p.R - p.rho) (4 * p.R + p.rho) p.bottom (p.R + p.rho)
    (by linarith [p.width_pos])
    (by dsimp [bottom]; have hq : (0 : ℝ) ≤ p.q := by positivity
        linarith [p.radius, p.width_pos])

def zCore : Rect :=
  combRect (2 * p.R) (10 * p.R) (-10 * p.R) (-2 * p.R)
    (by linarith [p.radius]) (by linarith [p.radius])

def xXY (b : ℝ) (hb : |b| < p.R) (e : Fin p.q) : Rect :=
  combRect (-4 * p.R - p.rho) (b + p.rho)
    (p.height e - p.rho) (p.height e + p.rho)
    (by have h := p.support_bounds hb; linarith [p.radius, p.width_pos])
    (by linarith [p.width_pos])

def xXZ (a c : ℝ) (ha : |a| < p.R) : Rect :=
  combRect (p.eta a - p.rho) (-4 * p.R + p.rho) (c - p.rho) (c + p.rho)
    (by have h := p.support_bounds ha; dsimp [eta];
        linarith [p.radius, p.width_pos])
    (by linarith [p.width_pos])

def yXY (a : ℝ) (ha : |a| < p.R) (e : Fin p.q) : Rect :=
  combRect a (4 * p.R + p.rho)
    (p.height e - p.rho / 2) (p.height e + p.rho / 2)
    (by have h := p.support_bounds ha; linarith [p.radius, p.width_pos])
    (by linarith [p.width_pos])

def yYZ (b c : ℝ) (hb : |b| < p.R) : Rect :=
  combRect (4 * p.R - p.rho) (p.xi b + p.rho) (c - p.rho) (c + p.rho)
    (by have h := p.support_bounds hb; dsimp [xi];
        linarith [p.radius, p.width_pos])
    (by linarith [p.width_pos])

def zXZ (a : ℝ) (ha : |a| < p.R) : Rect :=
  combRect a (2 * p.R + p.rho) (p.eta a - p.rho / 2) (p.eta a + p.rho / 2)
    (by have h := p.support_bounds ha; linarith [p.radius, p.width_pos])
    (by linarith [p.width_pos])

def zYZ (b : ℝ) (hb : |b| < p.R) : Rect :=
  combRect (p.xi b - p.rho / 2) (p.xi b + p.rho / 2) (-2 * p.R - p.rho) b
    (by linarith [p.width_pos])
    (by have h := p.support_bounds hb; linarith [p.radius, p.width_pos])

theorem xXY_attached (b : ℝ) (hb : |b| < p.R) (e : Fin p.q) :
    (interior p.xCore.closed ∩ interior (p.xXY b hb e).closed).Nonempty := by
  have h := p.support_bounds hb
  have he := p.height_bounds e
  refine ⟨![-4 * p.R, p.height e], ?_, ?_⟩ <;>
    simp only [xCore, xXY, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    constructor <;> constructor <;> linarith [p.radius, p.width_pos]

theorem xXZ_attached (a c : ℝ) (ha : |a| < p.R) (hc : |c| < p.R) :
    (interior p.xCore.closed ∩ interior (p.xXZ a c ha).closed).Nonempty := by
  have ha' := p.support_bounds ha
  have hc' := p.support_bounds hc
  have hq : (0 : ℝ) ≤ p.q := by positivity
  refine ⟨![-4 * p.R, c], ?_, ?_⟩ <;>
    simp only [xCore, xXZ, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    dsimp [bottom, eta] <;> constructor <;> constructor <;>
    linarith [p.radius, p.width_pos]

theorem yXY_attached (a : ℝ) (ha : |a| < p.R) (e : Fin p.q) :
    (interior p.yCore.closed ∩ interior (p.yXY a ha e).closed).Nonempty := by
  have h := p.support_bounds ha
  have he := p.height_bounds e
  refine ⟨![4 * p.R, p.height e], ?_, ?_⟩ <;>
    simp only [yCore, yXY, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    constructor <;> constructor <;> linarith [p.radius, p.width_pos]

theorem yYZ_attached (b c : ℝ) (hb : |b| < p.R) (hc : |c| < p.R) :
    (interior p.yCore.closed ∩ interior (p.yYZ b c hb).closed).Nonempty := by
  have hb' := p.support_bounds hb
  have hc' := p.support_bounds hc
  have hq : (0 : ℝ) ≤ p.q := by positivity
  refine ⟨![4 * p.R, c], ?_, ?_⟩ <;>
    simp only [yCore, yYZ, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    dsimp [bottom, xi] <;> constructor <;> constructor <;>
    linarith [p.radius, p.width_pos]

theorem zXZ_attached (a : ℝ) (ha : |a| < p.R) :
    (interior p.zCore.closed ∩ interior (p.zXZ a ha).closed).Nonempty := by
  have h := p.support_bounds ha
  refine ⟨![2 * p.R + p.rho / 2, p.eta a], ?_, ?_⟩ <;>
    simp only [zCore, zXZ, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    dsimp [eta] <;> constructor <;> constructor <;>
    linarith [p.radius, p.width_pos, p.width_le]

theorem zYZ_attached (b : ℝ) (hb : |b| < p.R) :
    (interior p.zCore.closed ∩ interior (p.zYZ b hb).closed).Nonempty := by
  have h := p.support_bounds hb
  refine ⟨![p.xi b, -2 * p.R - p.rho / 2], ?_, ?_⟩ <;>
    simp only [zCore, zYZ, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    dsimp [xi] <;> constructor <;> constructor <;>
    linarith [p.radius, p.width_pos, p.width_le]

/-- The common half-thickness specified by the explicit construction. -/
def halfThickness : ℝ := p.rho / 100

theorem halfThickness_pos : 0 < p.halfThickness := by
  dsimp [halfThickness]
  exact div_pos p.width_pos (by norm_num)

theorem halfThickness_le_width : p.halfThickness ≤ p.rho := by
  dsimp [halfThickness]
  linarith [p.width_pos]

/-- Shorten the XY tongue at its left tip before normal extrusion. -/
def yXYThick (a : ℝ) (ha : |a| < p.R) (e : Fin p.q) : Rect :=
  combRect (a + p.halfThickness) (4 * p.R + p.rho)
    (p.height e - p.rho / 2) (p.height e + p.rho / 2)
    (by have h := p.support_bounds ha
        linarith [p.radius, p.width_pos, p.halfThickness_le_width])
    (by linarith [p.width_pos])

/-- Shorten the XZ tongue at its left tip. -/
def zXZThick (a : ℝ) (ha : |a| < p.R) : Rect :=
  combRect (a + p.halfThickness) (2 * p.R + p.rho)
    (p.eta a - p.rho / 2) (p.eta a + p.rho / 2)
    (by have h := p.support_bounds ha
        linarith [p.radius, p.width_pos, p.halfThickness_le_width])
    (by linarith [p.width_pos])

/-- Shorten the YZ tongue at its upper tip. -/
def zYZThick (b : ℝ) (hb : |b| < p.R) : Rect :=
  combRect (p.xi b - p.rho / 2) (p.xi b + p.rho / 2)
    (-2 * p.R - p.rho) (b - p.halfThickness)
    (by linarith [p.width_pos])
    (by have h := p.support_bounds hb
        linarith [p.radius, p.width_pos, p.halfThickness_le_width])

theorem yXYThick_attached (a : ℝ) (ha : |a| < p.R) (e : Fin p.q) :
    (interior p.yCore.closed ∩ interior (p.yXYThick a ha e).closed).Nonempty := by
  have h := p.support_bounds ha
  have he := p.height_bounds e
  refine ⟨![4 * p.R, p.height e], ?_, ?_⟩ <;>
    simp only [yCore, yXYThick, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    constructor <;> constructor <;>
    linarith [p.radius, p.width_pos, p.width_le, p.halfThickness_le_width]

theorem zXZThick_attached (a : ℝ) (ha : |a| < p.R) :
    (interior p.zCore.closed ∩ interior (p.zXZThick a ha).closed).Nonempty := by
  have h := p.support_bounds ha
  refine ⟨![2 * p.R + p.rho / 2, p.eta a], ?_, ?_⟩ <;>
    simp only [zCore, zXZThick, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    dsimp [eta] <;> constructor <;> constructor <;>
    linarith [p.radius, p.width_pos, p.width_le, p.halfThickness_le_width]

theorem zYZThick_attached (b : ℝ) (hb : |b| < p.R) :
    (interior p.zCore.closed ∩ interior (p.zYZThick b hb).closed).Nonempty := by
  have h := p.support_bounds hb
  refine ⟨![p.xi b, -2 * p.R - p.rho / 2], ?_, ?_⟩ <;>
    simp only [zCore, zYZThick, mem_combRect_interior, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;>
    dsimp [xi] <;> constructor <;> constructor <;>
    linarith [p.radius, p.width_pos, p.width_le, p.halfThickness_le_width]

end CombParameters

/-- Positive-interior star attachment, preserving the supplied rectangle list. -/
theorem rectangleStar_properties (core : Rect) (teeth : List Rect)
    (hattach : ∀ r ∈ teeth, (interior core.closed ∩ interior r.closed).Nonempty) :
    IsConnected (interior (profileSet (core :: teeth))) ∧
      closure (interior (profileSet (core :: teeth))) = profileSet (core :: teeth) := by
  induction teeth with
  | nil =>
      exact ⟨(GlueGeom.rectangleProfile core).connected_interior,
        (GlueGeom.rectangleProfile core).regular⟩
  | cons r rs ih =>
      obtain ⟨hconn, hreg⟩ := ih (fun t ht => hattach t (List.mem_cons_of_mem r ht))
      have hsplit : profileSet (core :: r :: rs) =
          profileSet (core :: rs) ∪ r.closed := by
        ext x
        simp only [profileSet, Set.mem_setOf_eq, List.mem_cons, Set.mem_union]
        aesop
      have hcore : core.closed ⊆ profileSet (core :: rs) := by
        intro x hx
        exact ⟨core, List.mem_cons_self, hx⟩
      have hoverlap : (interior (profileSet (core :: rs)) ∩ interior r.closed).Nonempty := by
        obtain ⟨x, hx, hy⟩ := hattach r List.mem_cons_self
        exact ⟨x, interior_mono hcore hx, hy⟩
      have hrconn : IsConnected (interior r.closed) := by
        have h := (GlueGeom.rectangleProfile r).connected_interior
        change IsConnected (interior (GlueGeom.rectangleProfile r).carrier) at h
        simpa only [GlueGeom.rectangleProfile_carrier] using
          h
      have hrreg : closure (interior r.closed) = r.closed := by
        have h := (GlueGeom.rectangleProfile r).regular
        change closure (interior (GlueGeom.rectangleProfile r).carrier) =
          (GlueGeom.rectangleProfile r).carrier at h
        simpa only [GlueGeom.rectangleProfile_carrier] using
          h
      rw [hsplit]
      exact ⟨GlueGeom.connected_interior_union hreg hrreg hconn hrconn hoverlap,
        GlueGeom.regular_union hreg hrreg⟩

def rectangleStarProfile (core : Rect) (teeth : List Rect)
    (hattach : ∀ r ∈ teeth, (interior core.closed ∩ interior r.closed).Nonempty) : Profile where
  rectangles := core :: teeth
  connected_interior := (rectangleStar_properties core teeth hattach).1
  regular := (rectangleStar_properties core teeth hattach).2

@[simp] theorem rectangleStarProfile_rectangles (core : Rect) (teeth : List Rect)
    (hattach : ∀ r ∈ teeth, (interior core.closed ∩ interior r.closed).Nonempty) :
    (rectangleStarProfile core teeth hattach).rectangles = core :: teeth := rfl

@[simp] theorem rectangleStarProfile_count (core : Rect) (teeth : List Rect)
    (hattach : ∀ r ∈ teeth, (interior core.closed ∩ interior r.closed).Nonempty) :
    (rectangleStarProfile core teeth hattach).rectangles.length = 1 + teeth.length := by
  simp [rectangleStarProfile, Nat.add_comm]

namespace CombParameters

/-- A supplied support in the common bounding interval. -/
abbrev Support (p : CombParameters) := {a : ℝ // |a| < p.R}

variable (p : CombParameters)

def xTeeth (a : p.Support) (xy : List (p.Support × Fin p.q))
    (xz : List p.Support) : List Rect :=
  xy.map (fun e => p.xXY e.1.val e.1.property e.2) ++
    xz.map (fun c => p.xXZ a.val c.val a.property)

def yTeeth (b : p.Support) (xy : List (p.Support × Fin p.q))
    (yz : List p.Support) : List Rect :=
  xy.map (fun e => p.yXY e.1.val e.1.property e.2) ++
    yz.map (fun c => p.yYZ b.val c.val b.property)

def zTeeth (xz yz : List p.Support) : List Rect :=
  xz.map (fun a => p.zXZ a.val a.property) ++
    yz.map (fun b => p.zYZ b.val b.property)

theorem xTeeth_attached (a : p.Support) (xy : List (p.Support × Fin p.q))
    (xz : List p.Support) :
    ∀ r ∈ p.xTeeth a xy xz, (interior p.xCore.closed ∩ interior r.closed).Nonempty := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    exact p.xXY_attached e.1.val e.1.property e.2
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
    exact p.xXZ_attached a.val c.val a.property c.property

theorem yTeeth_attached (b : p.Support) (xy : List (p.Support × Fin p.q))
    (yz : List p.Support) :
    ∀ r ∈ p.yTeeth b xy yz, (interior p.yCore.closed ∩ interior r.closed).Nonempty := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    exact p.yXY_attached e.1.val e.1.property e.2
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hr
    exact p.yYZ_attached b.val c.val b.property c.property

theorem zTeeth_attached (xz yz : List p.Support) :
    ∀ r ∈ p.zTeeth xz yz, (interior p.zCore.closed ∩ interior r.closed).Nonempty := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
    exact p.zXZ_attached a.val a.property
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
    exact p.zYZ_attached b.val b.property

/-- The full X comb, including the isolated-vertex case of two empty lists. -/
def xProfile (a : p.Support) (xy : List (p.Support × Fin p.q))
    (xz : List p.Support) : Profile :=
  rectangleStarProfile p.xCore (p.xTeeth a xy xz) (p.xTeeth_attached a xy xz)

/-- The full Y comb. -/
def yProfile (b : p.Support) (xy : List (p.Support × Fin p.q))
    (yz : List p.Support) : Profile :=
  rectangleStarProfile p.yCore (p.yTeeth b xy yz) (p.yTeeth_attached b xy yz)

/-- The full Z comb. -/
def zProfile (xz yz : List p.Support) : Profile :=
  rectangleStarProfile p.zCore (p.zTeeth xz yz) (p.zTeeth_attached xz yz)

@[simp] theorem xProfile_count (a : p.Support) (xy : List (p.Support × Fin p.q))
    (xz : List p.Support) :
    (p.xProfile a xy xz).rectangles.length = 1 + xy.length + xz.length := by
  simp [xProfile, xTeeth, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem yProfile_count (b : p.Support) (xy : List (p.Support × Fin p.q))
    (yz : List p.Support) :
    (p.yProfile b xy yz).rectangles.length = 1 + xy.length + yz.length := by
  simp [yProfile, yTeeth, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem zProfile_count (xz yz : List p.Support) :
    (p.zProfile xz yz).rectangles.length = 1 + xz.length + yz.length := by
  simp [zProfile, zTeeth, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end CombParameters

/-- The exact global budget once each vertex has its core and one rectangle
for each incidence. This is the graph-theoretic part of the n + 2m count. -/
theorem core_and_incidence_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, (1 + G.degree v)) = Fintype.card V + 2 * G.edgeFinset.card := by
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
  simp

/-- The budget transfers to an actual family of rectangle-list profiles. -/
theorem profile_count_of_incidence_count {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : V → Profile)
    (hQ : ∀ v, (Q v).rectangles.length = 1 + G.degree v) :
    (∑ v : V, (Q v).rectangles.length) = Fintype.card V + 2 * G.edgeFinset.card := by
  simp_rw [hQ]
  exact core_and_incidence_count G

/-- An XY edge is oriented by its colours, so it occurs just once. -/
abbrev XYEdge {V : Type*} (G : SimpleGraph V) (color : V → Axis) :=
  {e : V × V // G.Adj e.1 e.2 ∧ color e.1 = .x ∧ color e.2 = .y}

/-- The combinatorial input to the actual table construction. The index
field gives each XY edge a separate height. No geometric property is assumed. -/
structure GraphCombData {V : Type*} (G : SimpleGraph V) (color : V → Axis)
    (p : CombParameters) where
  proper : ∀ u v, G.Adj u v → color u ≠ color v
  support : V → p.Support
  index : XYEdge G color → Fin p.q
  index_injective : Function.Injective index

namespace GraphCombData

variable {V : Type*} {G : SimpleGraph V} {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

def core (_D : GraphCombData G color p) (u : V) : Rect :=
  match color u with
  | .x => p.xCore
  | .y => p.yCore
  | .z => p.zCore

/-- One rectangle for an oriented vertex-edge incidence. For XY edges both
endpoints use the same global edge index. -/
def tooth (u v : V) (huv : G.Adj u v) : Rect :=
  if hu : color u = .x then
    if hv : color v = .y then
      p.xXY (D.support v).val (D.support v).property
        (D.index ⟨(u, v), huv, hu, hv⟩)
    else p.xXZ (D.support u).val (D.support v).val (D.support u).property
  else if hu : color u = .y then
    if hv : color v = .x then
      p.yXY (D.support v).val (D.support v).property
        (D.index ⟨(v, u), huv.symm, hv, hu⟩)
    else p.yYZ (D.support u).val (D.support v).val (D.support u).property
  else if color v = .x then
    p.zXZ (D.support v).val (D.support v).property
  else p.zYZ (D.support v).val (D.support v).property

theorem tooth_attached (u v : V) (huv : G.Adj u v) :
    (interior (D.core u).closed ∩ interior (D.tooth u v huv).closed).Nonempty := by
  cases hu : color u <;> cases hv : color v
  · exact False.elim (D.proper u v huv (hu.trans hv.symm))
  · simpa [core, tooth, hu, hv] using
      p.xXY_attached (D.support v).val (D.support v).property
        (D.index ⟨(u, v), huv, hu, hv⟩)
  · simpa [core, tooth, hu, hv] using
      p.xXZ_attached (D.support u).val (D.support v).val
        (D.support u).property (D.support v).property
  · simpa [core, tooth, hu, hv] using
      p.yXY_attached (D.support v).val (D.support v).property
        (D.index ⟨(v, u), huv.symm, hv, hu⟩)
  · exact False.elim (D.proper u v huv (hu.trans hv.symm))
  · simpa [core, tooth, hu, hv] using
      p.yYZ_attached (D.support u).val (D.support v).val
        (D.support u).property (D.support v).property
  · simpa [core, tooth, hu, hv] using
      p.zXZ_attached (D.support v).val (D.support v).property
  · simpa [core, tooth, hu, hv] using
      p.zYZ_attached (D.support v).val (D.support v).property
  · exact False.elim (D.proper u v huv (hu.trans hv.symm))

/-- The same incidence table with exactly the three tip shortenings from
the positive-thickness construction. -/
def thickTooth (u v : V) (huv : G.Adj u v) : Rect :=
  if hu : color u = .x then
    if hv : color v = .y then
      p.xXY (D.support v).val (D.support v).property
        (D.index ⟨(u, v), huv, hu, hv⟩)
    else p.xXZ (D.support u).val (D.support v).val (D.support u).property
  else if hu : color u = .y then
    if hv : color v = .x then
      p.yXYThick (D.support v).val (D.support v).property
        (D.index ⟨(v, u), huv.symm, hv, hu⟩)
    else p.yYZ (D.support u).val (D.support v).val (D.support u).property
  else if color v = .x then
    p.zXZThick (D.support v).val (D.support v).property
  else p.zYZThick (D.support v).val (D.support v).property

theorem thickTooth_attached (u v : V) (huv : G.Adj u v) :
    (interior (D.core u).closed ∩ interior (D.thickTooth u v huv).closed).Nonempty := by
  cases hu : color u <;> cases hv : color v
  · exact False.elim (D.proper u v huv (hu.trans hv.symm))
  · simpa [core, thickTooth, hu, hv] using
      p.xXY_attached (D.support v).val (D.support v).property
        (D.index ⟨(u, v), huv, hu, hv⟩)
  · simpa [core, thickTooth, hu, hv] using
      p.xXZ_attached (D.support u).val (D.support v).val
        (D.support u).property (D.support v).property
  · simpa [core, thickTooth, hu, hv] using
      p.yXYThick_attached (D.support v).val (D.support v).property
        (D.index ⟨(v, u), huv.symm, hv, hu⟩)
  · exact False.elim (D.proper u v huv (hu.trans hv.symm))
  · simpa [core, thickTooth, hu, hv] using
      p.yYZ_attached (D.support u).val (D.support v).val
        (D.support u).property (D.support v).property
  · simpa [core, thickTooth, hu, hv] using
      p.zXZThick_attached (D.support v).val (D.support v).property
  · simpa [core, thickTooth, hu, hv] using
      p.zYZThick_attached (D.support v).val (D.support v).property
  · exact False.elim (D.proper u v huv (hu.trans hv.symm))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Enumerate every incidence once, preserving one rectangle even if two
rectangles happen to have equal coordinates. -/
noncomputable def teeth (u : V) : List Rect :=
  (G.neighborFinset u).attach.toList.map
    (fun v => D.tooth u v.val ((G.mem_neighborFinset u v.val).mp v.property))

theorem teeth_attached (u : V) :
    ∀ r ∈ D.teeth u, (interior (D.core u).closed ∩ interior r.closed).Nonempty := by
  intro r hr
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
  exact D.tooth_attached u v.val ((G.mem_neighborFinset u v.val).mp v.property)

/-- The actual profile family associated with a properly coloured graph.
This definition alone does not assert exact contacts or simplicity. -/
noncomputable def profile (u : V) : Profile :=
  rectangleStarProfile (D.core u) (D.teeth u) (D.teeth_attached u)

@[simp] theorem teeth_count (u : V) : (D.teeth u).length = G.degree u := by
  simp [teeth]

@[simp] theorem profile_count (u : V) :
    (D.profile u).rectangles.length = 1 + G.degree u := by
  simp [profile, Nat.add_comm]

theorem total_rectangle_count :
    (∑ u : V, (D.profile u).rectangles.length) =
      Fintype.card V + 2 * G.edgeFinset.card :=
  profile_count_of_incidence_count G D.profile D.profile_count

noncomputable def thickTeeth (u : V) : List Rect :=
  (G.neighborFinset u).attach.toList.map
    (fun v => D.thickTooth u v.val ((G.mem_neighborFinset u v.val).mp v.property))

theorem thickTeeth_attached (u : V) :
    ∀ r ∈ D.thickTeeth u, (interior (D.core u).closed ∩ interior r.closed).Nonempty := by
  intro r hr
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
  exact D.thickTooth_attached u v.val ((G.mem_neighborFinset u v.val).mp v.property)

noncomputable def thickProfile (u : V) : Profile :=
  rectangleStarProfile (D.core u) (D.thickTeeth u) (D.thickTeeth_attached u)

@[simp] theorem thickProfile_count (u : V) :
    (D.thickProfile u).rectangles.length = 1 + G.degree u := by
  simp [thickProfile, thickTeeth, Nat.add_comm]

theorem total_thick_rectangle_count :
    (∑ u : V, (D.thickProfile u).rectangles.length) =
      Fintype.card V + 2 * G.edgeFinset.card :=
  profile_count_of_incidence_count G D.thickProfile D.thickProfile_count

/-- A candidate common-thickness assembly in the prescribed midplanes.
Global contacts, simplicity, and nonedge separation are not claimed here. -/
noncomputable def thickPlate (u : V) : Plate where
  normal := color u
  support := (D.support u).val
  halfThickness := p.halfThickness
  thickness_pos := p.halfThickness_pos
  profile := D.thickProfile u

end GraphCombData

section CanonicalGraphData

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Axis)

/-- Choose exactly q = |E_XY| heights, as in the table in the letter. -/
def graphCombParameters (R rho : ℝ) (hR : 1 ≤ R)
    (hrho : 0 < rho) (hrho' : rho ≤ 1 / 100) : CombParameters where
  R := R
  rho := rho
  q := Fintype.card (XYEdge G color)
  radius := hR
  width_pos := hrho
  width_le := hrho'

/-- A canonical global bijection supplies the edge numbering. The only
hypotheses are proper colouring and numerical support/width bounds. -/
noncomputable def graphCombData (s : V → ℝ)
    (hproper : ∀ u v, G.Adj u v → color u ≠ color v)
    (R rho : ℝ) (hR : 1 ≤ R) (hrho : 0 < rho) (hrho' : rho ≤ 1 / 100)
    (hs : ∀ u, |s u| < R) :
    GraphCombData G color (graphCombParameters G color R rho hR hrho hrho') where
  proper := hproper
  support u := ⟨s u, hs u⟩
  index := Fintype.equivFin (XYEdge G color)
  index_injective := (Fintype.equivFin (XYEdge G color)).injective

end CanonicalGraphData

#print axioms CombParameters.xXY_attached
#print axioms CombParameters.xXZ_attached
#print axioms CombParameters.yXY_attached
#print axioms CombParameters.yYZ_attached
#print axioms CombParameters.zXZ_attached
#print axioms CombParameters.zYZ_attached
#print axioms rectangleStarProfile
#print axioms CombParameters.xProfile
#print axioms CombParameters.yProfile
#print axioms CombParameters.zProfile
#print axioms core_and_incidence_count
#print axioms GraphCombData.tooth_attached
#print axioms GraphCombData.total_rectangle_count
#print axioms GraphCombData.thickTooth_attached
#print axioms GraphCombData.total_thick_rectangle_count
#print axioms GraphCombData.thickPlate
#print axioms graphCombData

end Conj1.LetterA

end
