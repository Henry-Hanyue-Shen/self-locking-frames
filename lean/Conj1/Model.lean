import Mathlib
import Conj1.Graph

/-!
# Binding model for Conjecture 1

Sources: MODEL_CURRENT.md (final revisions), KIMI_PROBLEM.md D1--D9.
All coordinates are real. Collision uses intersecting open constituent boxes;
the equivalence with intersecting interiors of the finite regular solids is
not claimed as a proved theorem in this file (see NOTES_Model.md).
No construction, lower bound, visibility consequence or graph theorem is
assumed by these definitions.
-/

namespace Conj1

inductive Axis where
  | x | y | z
  deriving DecidableEq, Fintype, Repr

inductive Dir where
  | posX | negX | posY | negY | posZ | negZ
  deriving DecidableEq, Fintype, Repr

abbrev Point := Axis → ℝ
abbrev PlanePoint := Fin 2 → ℝ

def Axis.tangent (a : Axis) (j : Fin 2) : Axis :=
  match a with
  | .x => if j = 0 then .y else .z
  | .y => if j = 0 then .x else .z
  | .z => if j = 0 then .x else .y

def Axis.project (a : Axis) (x : Point) : PlanePoint :=
  fun j => x (a.tangent j)

def Dir.axis : Dir → Axis
  | .posX | .negX => .x
  | .posY | .negY => .y
  | .posZ | .negZ => .z

def Dir.sign : Dir → ℝ
  | .posX | .posY | .posZ => 1
  | .negX | .negY | .negZ => -1

def Dir.neg : Dir → Dir
  | .posX => .negX
  | .negX => .posX
  | .posY => .negY
  | .negY => .posY
  | .posZ => .negZ
  | .negZ => .posZ

instance : Neg Dir := ⟨Dir.neg⟩

@[simp] theorem Dir.neg_neg (d : Dir) : -(-d) = d := by cases d <;> rfl
@[simp] theorem Dir.axis_neg (d : Dir) : (-d).axis = d.axis := by cases d <;> rfl

def Dir.vec (d : Dir) : Point := fun a => if a = d.axis then d.sign else 0

@[simp] theorem Dir.vec_neg (d : Dir) : (-d).vec = -d.vec := by
  funext a
  change (Dir.neg d).vec a = -(d.vec a)
  cases d <;> simp only [Dir.vec, Dir.axis, Dir.sign, Dir.neg] <;>
    split_ifs <;> norm_num

def Dir.displacement (d : Dir) (t : ℝ) : Point := t • d.vec

@[simp] theorem Dir.displacement_neg (d : Dir) (t : ℝ) :
    (-d).displacement t = -(d.displacement t) := by
  simp [Dir.displacement]

@[simp] theorem Dir.displacement_zero (d : Dir) : d.displacement 0 = 0 := by
  simp [Dir.displacement]

/-- A possibly degenerate closed coordinate box. -/
structure Box where
  lo : Point
  hi : Point
  ordered : ∀ a, lo a ≤ hi a

def Box.closed (b : Box) : Set Point := {x | ∀ a, b.lo a ≤ x a ∧ x a ≤ b.hi a}
def Box.openSet (b : Box) : Set Point := {x | ∀ a, b.lo a < x a ∧ x a < b.hi a}

def Box.translate (b : Box) (u : Point) : Box where
  lo := b.lo + u
  hi := b.hi + u
  ordered a := by
    change b.lo a + u a ≤ b.hi a + u a
    linarith [b.ordered a]

@[simp] theorem Box.mem_closed_translate (b : Box) (u x : Point) :
    x ∈ (b.translate u).closed ↔ x - u ∈ b.closed := by
  change (∀ a, b.lo a + u a ≤ x a ∧ x a ≤ b.hi a + u a) ↔
    (∀ a, b.lo a ≤ x a - u a ∧ x a - u a ≤ b.hi a)
  constructor <;> intro h a <;> have ha := h a <;> constructor <;> linarith [ha.1, ha.2]

@[simp] theorem Box.mem_open_translate (b : Box) (u x : Point) :
    x ∈ (b.translate u).openSet ↔ x - u ∈ b.openSet := by
  change (∀ a, b.lo a + u a < x a ∧ x a < b.hi a + u a) ↔
    (∀ a, b.lo a < x a - u a ∧ x a - u a < b.hi a)
  constructor <;> intro h a <;> have ha := h a <;> constructor <;> linarith [ha.1, ha.2]

/-- Nondegenerate planar rectangles; profiles carry a finite list of these. -/
structure Rect where
  lo : PlanePoint
  hi : PlanePoint
  positive : ∀ j, lo j < hi j

def Rect.closed (r : Rect) : Set PlanePoint :=
  {x | ∀ j, r.lo j ≤ x j ∧ x j ≤ r.hi j}

def Rect.extrude (r : Rect) (a : Axis) (s h : ℝ) (hh : 0 ≤ h) : Box where
  lo := fun b => if b = a then s - h else
    if b = a.tangent 0 then r.lo 0 else r.lo 1
  hi := fun b => if b = a then s + h else
    if b = a.tangent 0 then r.hi 0 else r.hi 1
  ordered b := by
    split_ifs
    · linarith
    · exact (r.positive 0).le
    · exact (r.positive 1).le

def profileSet (rs : List Rect) : Set PlanePoint := {x | ∃ r ∈ rs, x ∈ r.closed}

/-- `IsConnected` includes nonemptiness. Regular closedness rules out any
extraneous lower-dimensional material. Neither property is an axiom. -/
structure Profile where
  rectangles : List Rect
  connected_interior : IsConnected (interior (profileSet rectangles))
  regular : closure (interior (profileSet rectangles)) = profileSet rectangles

def Profile.carrier (q : Profile) : Set PlanePoint := profileSet q.rectangles

structure Plate where
  normal : Axis
  support : ℝ
  halfThickness : ℝ
  thickness_pos : 0 < halfThickness
  profile : Profile

def Plate.boxes (p : Plate) : List Box :=
  p.profile.rectangles.map (fun r => r.extrude p.normal p.support p.halfThickness
    p.thickness_pos.le)

def Plate.solid (p : Plate) : Set Point := {x | ∃ b ∈ p.boxes, x ∈ b.closed}

def translateSet (s : Set Point) (u : Point) : Set Point := {x | x - u ∈ s}

/-- The first plate moves; the second is fixed. Boundary sliding is allowed. -/
def Collision (p q : Plate) (u : Point) : Prop :=
  ∃ a ∈ p.boxes, ∃ b ∈ q.boxes, ∃ x : Point,
    x ∈ (a.translate u).openSet ∧ x ∈ b.openSet

def Touching (p q : Plate) : Prop := ∃ x, x ∈ p.solid ∧ x ∈ q.solid

theorem touching_symm {p q : Plate} : Touching p q ↔ Touching q p := by
  constructor <;> rintro ⟨x, hx, hy⟩ <;> exact ⟨x, hy, hx⟩

theorem collision_reverse (p q : Plate) (u : Point) :
    Collision p q u ↔ Collision q p (-u) := by
  have forward : ∀ (p q : Plate) (u : Point), Collision p q u → Collision q p (-u) := by
    intro p q u
    rintro ⟨a, ha, b, hb, x, hx, hy⟩
    refine ⟨b, hb, a, ha, x - u, ?_, (Box.mem_open_translate a u x).mp hx⟩
    rw [Box.mem_open_translate]
    simpa only [sub_neg_eq_add, sub_add_cancel] using hy
  constructor
  · exact forward p q u
  · intro h
    simpa only [neg_neg] using forward q p (-u) h

theorem collision_symm (p q : Plate) : Collision p q 0 ↔ Collision q p 0 := by
  simpa using collision_reverse p q 0

/-- A genuine two-dimensional axis rectangle, represented as a degenerate
3D box. This also records its relative open interior. -/
structure FacePatch (a : Axis) where
  box : Box
  flat : box.lo a = box.hi a
  positive : ∀ b, b ≠ a → box.lo b < box.hi b

def FacePatch.relInterior {a : Axis} (f : FacePatch a) : Set Point :=
  {x | x a = f.box.lo a ∧ ∀ b, b ≠ a → f.box.lo b < x b ∧ x b < f.box.hi b}

/-- With disjoint solid interiors, a shared positive-area coordinate patch
is precisely a positive-area face contact; edge/point contact does not count. -/
def FaceContact (p q : Plate) : Prop :=
  ∃ a, ∃ f : FacePatch a, f.box.closed ⊆ p.solid ∩ q.solid

theorem faceContact_symm {p q : Plate} : FaceContact p q ↔ FaceContact q p := by
  constructor <;> rintro ⟨a, f, h⟩ <;> refine ⟨a, f, ?_⟩ <;>
    intro x hx <;> exact ⟨(h hx).2, (h hx).1⟩

/-- A closed planar boundary patch whose outward normal is d. Its relative
interior has material immediately inward and empty space immediately outward.
Taking all such closed patches includes the edges of every exposed face,
while excluding internal faces introduced by a box decomposition. -/
def IsOutwardFace (p : Plate) (d : Dir) (f : FacePatch d.axis) : Prop :=
  f.box.closed ⊆ p.solid ∧
  ∀ x ∈ f.relInterior, ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t < ε →
    x - d.displacement t ∈ interior p.solid ∧ x + d.displacement t ∉ p.solid

def Side (p : Plate) (d : Dir) : Set Point :=
  {x | ∃ f : FacePatch d.axis, IsOutwardFace p d f ∧ x ∈ f.box.closed}

def FrontRegion (p : Plate) (d : Dir) : Set Point :=
  {x | ∃ y ∈ Side p d, ∃ t : ℝ, 0 ≤ t ∧ x = y + d.displacement t}

def LocallyFree (p q : Plate) (d : Dir) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η → ¬ Collision p q (d.displacement t)

noncomputable def F (p q : Plate) : Finset Dir := by
  classical
  exact Finset.univ.filter (LocallyFree p q)

@[simp] theorem mem_F (p q : Plate) (d : Dir) : d ∈ F p q ↔ LocallyFree p q d := by
  classical
  simp [F]

theorem locallyFree_reverse (p q : Plate) (d : Dir) :
    LocallyFree p q d ↔ LocallyFree q p (-d) := by
  unfold LocallyFree
  constructor <;> rintro ⟨η, hη, h⟩ <;> refine ⟨η, hη, ?_⟩
  · intro t ht hlt hc
    apply h t ht hlt
    apply (collision_reverse p q (d.displacement t)).mpr
    simpa only [Dir.displacement_neg] using hc
  · intro t ht hlt hc
    apply h t ht hlt
    simpa only [Dir.displacement_neg] using
      (collision_reverse p q (d.displacement t)).mp hc

theorem mem_F_reverse (p q : Plate) (d : Dir) : d ∈ F p q ↔ -d ∈ F q p := by
  simpa only [mem_F] using locallyFree_reverse p q d

/-- Antisymmetry of the complete six-ray mask. -/
theorem F_reverse (p q : Plate) : F q p = (F p q).image (fun d => -d) := by
  classical
  ext d
  constructor
  · intro hd
    exact Finset.mem_image.mpr ⟨-d, (mem_F_reverse q p d).mp hd, Dir.neg_neg d⟩
  · intro hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    exact (mem_F_reverse p q e).mp he

/-- The real-joint rule applies only to original-original graph edges. -/
def RealJoint (p q : Plate) : Prop :=
  (F p q).Nonempty ∧ ∃ d e : Dir, d ∉ F p q ∧ e ∉ F p q ∧ d.axis ≠ e.axis

/-- Zero-length finite segments are omitted without changing any path trace. -/
structure AxisSegment where
  direction : Dir
  length : ℝ
  length_pos : 0 < length

def AxisSegment.offset (s : AxisSegment) : Point := s.direction.displacement s.length

def prefixEnd : List AxisSegment → Point
  | [] => 0
  | s :: ss => s.offset + prefixEnd ss

def prefixTrace : List AxisSegment → Set Point
  | [] => {0}
  | s :: ss =>
      {u | ∃ t : ℝ, 0 ≤ t ∧ t ≤ s.length ∧ u = s.direction.displacement t} ∪
      {u | u - s.offset ∈ prefixTrace ss}

/-- Continuous concatenation of finite coordinate segments starting at zero,
followed by an unbounded coordinate ray from the prefix endpoint. -/
structure AxisPath where
  segments : List AxisSegment
  finalDirection : Dir

def AxisPath.trace (γ : AxisPath) : Set Point :=
  prefixTrace γ.segments ∪
    {u | ∃ t : ℝ, 0 ≤ t ∧ u = prefixEnd γ.segments + γ.finalDirection.displacement t}

def AxisPath.firstDirection (γ : AxisPath) : Dir :=
  match γ.segments with
  | [] => γ.finalDirection
  | s :: _ => s.direction

section Families

variable {P : Type*} [DecidableEq P]

def WholeMotionFree (plates : P → Plate) (S T : Finset P) (γ : AxisPath) : Prop :=
  ∀ p ∈ S, ∀ q ∈ T, ∀ u ∈ γ.trace, ¬ Collision (plates p) (plates q) u

/-- Two-handed recursive separation in the inherited relative configuration.
There is intentionally no constructor for the empty assembly. -/
inductive Separable (plates : P → Plate) : Finset P → Prop
  | singleton (p : P) : Separable plates {p}
  | split {U S T : Finset P} :
      S.Nonempty → T.Nonempty → Disjoint S T → S ∪ T = U →
      (∃ γ : AxisPath, WholeMotionFree plates S T γ) →
      Separable plates S → Separable plates T → Separable plates U

def CutFree (plates : P → Plate) (U S : Finset P) (d : Dir) : Prop :=
  ∀ p ∈ S, ∀ q ∈ U \ S, d ∈ F (plates p) (plates q)

noncomputable def M (plates : P → Plate) (U S : Finset P) : Finset Dir := by
  classical
  exact Finset.univ.filter (CutFree plates U S)

variable [Fintype P]

noncomputable def FreeRays (plates : P → Plate) (p : P) : Finset Dir := by
  classical
  exact Finset.univ.filter (fun d => ∀ q, q ≠ p → d ∈ F (plates p) (plates q))

def HandRule (plates : P → Plate) (p : P) : Prop :=
  ∃ d : Dir, ∀ q, q ≠ p → Disjoint (FrontRegion (plates p) d) (plates q).solid

/-- Both sides of every admissible cut contain a non-key. -/
def LocalLock (plates : P → Plate) (K : Finset P) : Prop :=
  ∀ S : Finset P, S.Nonempty → S ≠ Finset.univ →
    ¬ S ⊆ K → ¬ (Finset.univ \ S) ⊆ K →
    ∀ d : Dir, ¬ CutFree plates Finset.univ S d

def BlockingArc (plates : P → Plate) (d : Dir) (p q : P) : Prop :=
  d ∉ F (plates p) (plates q)

theorem blockingArc_reverse (plates : P → Plate) (d : Dir) (p q : P) :
    BlockingArc plates (-d) q p ↔ BlockingArc plates d p q := by
  exact not_congr (mem_F_reverse (plates p) (plates q) d).symm

end Families

/-- Original nondegenerate coordinate rectangle. Distinct labels need not
have distinct supports or even distinct rectangles. -/
structure InputRectangle where
  normal : Axis
  support : ℝ
  bounds : Box
  lower_normal : bounds.lo normal = support
  upper_normal : bounds.hi normal = support
  positive : ∀ a, a ≠ normal → bounds.lo a < bounds.hi a

def InputContact (r s : InputRectangle) : Prop :=
  r.normal ≠ s.normal ∧
  (∀ a, max (r.bounds.lo a) (s.bounds.lo a) ≤ min (r.bounds.hi a) (s.bounds.hi a)) ∧
  ∃ a, a ≠ r.normal ∧ a ≠ s.normal ∧
    max (r.bounds.lo a) (s.bounds.lo a) < min (r.bounds.hi a) (s.bounds.hi a)

def EndpointContact (r s : InputRectangle) : Prop :=
  r.support = s.bounds.lo r.normal ∨ r.support = s.bounds.hi r.normal ∨
  s.support = r.bounds.lo s.normal ∨ s.support = r.bounds.hi s.normal

structure EndpointFrame (V : Type*) [Fintype V] [DecidableEq V] where
  rectangle : V → InputRectangle
  graph : SimpleGraph V
  adjacency : ∀ u v, graph.Adj u v ↔ InputContact (rectangle u) (rectangle v)
  endpoint : ∀ u v, graph.Adj u v → EndpointContact (rectangle u) (rectangle v)

section Designs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A legal design. Every field is either geometric data or precisely one
of D3--D8. In particular this structure contains no desired key count,
block ownership, prescribed construction, or lower-bound assumption. -/
structure Design (frame : EndpointFrame V) where
  numAux : ℕ
  plate : V ⊕ Fin numAux → Plate
  h : ℝ
  h_pos : 0 < h
  common_thickness : ∀ p, (plate p).halfThickness = h
  original_normal : ∀ v, (plate (.inl v)).normal = (frame.rectangle v).normal
  original_support : ∀ v, (plate (.inl v)).support = (frame.rectangle v).support
  interior_disjoint : ∀ p q, p ≠ q → ¬ Collision (plate p) (plate q) 0
  contacts : ∀ u v, u ≠ v →
    (frame.graph.Adj u v ↔ FaceContact (plate (.inl u)) (plate (.inl v)))
  nonedges_disjoint : ∀ u v, u ≠ v → ¬ frame.graph.Adj u v →
    ¬ Touching (plate (.inl u)) (plate (.inl v))
  real_joint : ∀ u v, frame.graph.Adj u v → RealJoint (plate (.inl u)) (plate (.inl v))
  hostLeft : Fin numAux → V
  hostRight : Fin numAux → V
  host_edge : ∀ w, frame.graph.Adj (hostLeft w) (hostRight w)
  auxiliary_contact : ∀ w p, p ≠ Sum.inr w → Touching (plate (.inr w)) (plate p) →
    p = Sum.inl (hostLeft w) ∨ p = Sum.inl (hostRight w)
  keys : Finset (V ⊕ Fin numAux)
  auxiliary_key : ∀ w, Sum.inr w ∈ keys
  unique_free : ∀ k ∈ keys, (FreeRays plate k).card = 1
  keys_nontouching : ∀ k ∈ keys, ∀ l ∈ keys, k ≠ l → ¬ Touching (plate k) (plate l)
  hand_rule : ∀ k ∈ keys, HandRule plate k
  separable : Separable plate Finset.univ
  locked : LocalLock plate keys

abbrev Design.Part {frame : EndpointFrame V} (D : Design frame) := V ⊕ Fin D.numAux

def Design.keyCount {frame : EndpointFrame V} (D : Design frame) : ℕ := D.keys.card

/-- The infimum is infinity when there is no design. Auxiliary labels use
Fin n, so the infimum is over one type, with no universe-size ambiguity. -/
noncomputable def kappa (frame : EndpointFrame V) : WithTop ℕ :=
  ⨅ D : Design frame, (D.keyCount : WithTop ℕ)

end Designs

/-- D9, with the lower bound stated explicitly as requested. Nonempty input
and connectedness are hypotheses, including the one-vertex zero-block case. -/
def Conjecture1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V), frame.graph.Connected →
      (∃ D : Design frame, D.keyCount = numBlocks frame.graph) ∧
      (∀ D : Design frame, numBlocks frame.graph ≤ D.keyCount)

end Conj1
