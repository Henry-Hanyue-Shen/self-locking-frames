import Mathlib
import Conj1.Model
import Conj1.BlockGeomLayoutBoxes
import Conj1.BlockGeomProfileJoin

/- -/

namespace Conj1
namespace BlockGeom

noncomputable section

-- Mathlib's default vector simp set reduces indices 0/1, but not the two
-- higher literal coordinates of our four-entry rectangle tables.
@[simp] theorem port_vec4_two {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 2 = c := rfl

@[simp] theorem port_vec4_three {α : Type*} (a b c d : α) :
    (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

@[simp] theorem port_vec3_two {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 2 = c := rfl

@[simp] theorem port_vec5_two {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 2 = c := rfl

@[simp] theorem port_vec5_three {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 3 = d := rfl

@[simp] theorem port_vec5_four {α : Type*} (a b c d e : α) :
    (![a, b, c, d, e] : Fin 5 → α) 4 = e := rfl

@[simp] theorem port_vec6_two {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 2 = c := rfl

@[simp] theorem port_vec6_three {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 3 = d := rfl

@[simp] theorem port_vec6_four {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 4 = e := rfl

@[simp] theorem port_vec6_five {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

-- These also match the eta-expanded column vectors produced by simp's
-- matrix application rules. Do not unfold vecCons itself in the simp set.
@[simp] theorem port_cons3_two {α : Type*} (a : α) (f : Fin 2 → α) :
    Matrix.vecCons a f (2 : Fin 3) = f 1 := rfl

@[simp] theorem port_cons4_two {α : Type*} (a : α) (f : Fin 3 → α) :
    Matrix.vecCons a f (2 : Fin 4) = f 1 := rfl

@[simp] theorem port_cons4_three {α : Type*} (a : α) (f : Fin 3 → α) :
    Matrix.vecCons a f (3 : Fin 4) = f 2 := rfl

@[simp] theorem port_cons5_two {α : Type*} (a : α) (f : Fin 4 → α) :
    Matrix.vecCons a f (2 : Fin 5) = f 1 := rfl

@[simp] theorem port_cons5_three {α : Type*} (a : α) (f : Fin 4 → α) :
    Matrix.vecCons a f (3 : Fin 5) = f 2 := rfl

@[simp] theorem port_cons5_four {α : Type*} (a : α) (f : Fin 4 → α) :
    Matrix.vecCons a f (4 : Fin 5) = f 3 := rfl

@[simp] theorem port_cons6_two {α : Type*} (a : α) (f : Fin 5 → α) :
    Matrix.vecCons a f (2 : Fin 6) = f 1 := rfl

@[simp] theorem port_cons6_three {α : Type*} (a : α) (f : Fin 5 → α) :
    Matrix.vecCons a f (3 : Fin 6) = f 2 := rfl

@[simp] theorem port_cons6_four {α : Type*} (a : α) (f : Fin 5 → α) :
    Matrix.vecCons a f (4 : Fin 6) = f 3 := rfl

@[simp] theorem port_cons6_five {α : Type*} (a : α) (f : Fin 5 → α) :
    Matrix.vecCons a f (5 : Fin 6) = f 4 := rfl

inductive OrdinaryHostKind
  | xBeforeZ | zBeforeX | yBeforeZ | zBeforeY
  deriving DecidableEq, Fintype

/-- Each row is (left, right, bottom, top), relative to the port centre. -/
def ordinaryHostCoordinates (k : OrdinaryHostKind) (h : ℝ) : Fin 6 → Fin 4 → ℝ :=
  match k with
  | .xBeforeZ =>
    ![![10*h, 11*h, -3*h, 3*h], ![h, 11*h, -h, h],
      ![0, 11*h, -2*h, -h], ![0, 11*h, h, 2*h],
      ![10*h, 3/5, -2*h, -h], ![1/2, 1, -1/10, -h]]
  | .zBeforeX =>
    ![![-2*h, -h, -2*h, 2*h], ![-2*h, 2*h, -2*h, -h],
      ![h, 2*h, -2*h, 2*h], ![-2*h, 2*h, h, 2*h],
      ![h, 3/5, -h/2, h/2], ![1/2, 1, -1/10, 1/10]]
  | .yBeforeZ =>
    ![![-11*h, -10*h, -3*h, 3*h], ![-11*h, -h, -h, h],
      ![-11*h, 0, -2*h, -h], ![-11*h, 0, h, 2*h],
      ![-3/5, -10*h, -2*h, -h], ![-1, -1/2, -1/10, -h]]
  | .zBeforeY =>
    ![![10*h, 11*h, -3*h, 3*h], ![h, 11*h, -h, h],
      ![0, 11*h, -2*h, -h], ![0, 11*h, h, 2*h],
      ![-3/5, 11*h, -2*h, -h], ![-1, -1/2, -1/10, -h]]

theorem ordinaryHostCoordinates_positive (k : OrdinaryHostKind) {h : ℝ}
    (hh : 0 < h) (hsmall : h < 1/1000) (i : Fin 6) :
    ordinaryHostCoordinates k h i 0 < ordinaryHostCoordinates k h i 1 ∧
    ordinaryHostCoordinates k h i 2 < ordinaryHostCoordinates k h i 3 := by
  constructor <;> cases k <;> fin_cases i <;>
    norm_num [ordinaryHostCoordinates] <;> linarith

def ordinaryHostRect (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) (i : Fin 6) : Rect :=
  rectangle (r + ordinaryHostCoordinates k h i 0)
    (r + ordinaryHostCoordinates k h i 1)
    (c + ordinaryHostCoordinates k h i 2)
    (c + ordinaryHostCoordinates k h i 3)
    (by linarith [(ordinaryHostCoordinates_positive k hh hsmall i).1])
    (by linarith [(ordinaryHostCoordinates_positive k hh hsmall i).2])

/-- Every parent is strictly earlier except the unused root entry. -/
def ordinaryHostParent (k : OrdinaryHostKind) : Fin 6 → Fin 6 :=
  match k with
  | .zBeforeX => ![0, 0, 1, 0, 2, 4]
  | _ => ![0, 0, 0, 0, 0, 4]

theorem ordinaryHostParent_lt (k : OrdinaryHostKind) (i : Fin 6)
    (hi : i.val ≠ 0) : (ordinaryHostParent k i).val < i.val := by
  cases k <;> fin_cases i <;> norm_num [ordinaryHostParent] at *

theorem ordinaryHost_join_parent (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) (i : Fin 6) (hi : i.val ≠ 0) :
    RectJoin (ordinaryHostRect k r c h hh hsmall (ordinaryHostParent k i))
      (ordinaryHostRect k r c h hh hsmall i) := by
  apply RectJoin.of_overlap
  intro j
  constructor <;> cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [ordinaryHostRect, ordinaryHostParent, ordinaryHostCoordinates,
      rectangle] at * <;> linarith

def ordinaryHostRectangles (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) : List Rect :=
  List.ofFn (ordinaryHostRect k r c h hh hsmall)

theorem ordinaryHostRectangles_chain (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) :
    RectChain (ordinaryHostRectangles k r c h hh hsmall) := by
  unfold ordinaryHostRectangles
  apply RectChain.ofFn
  · omega
  · intro i hi
    exact ⟨ordinaryHostParent k i, ordinaryHostParent_lt k i hi,
      ordinaryHost_join_parent k r c h hh hsmall i hi⟩

noncomputable def ordinaryHostProfile (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) : Profile :=
  profileOfChain (ordinaryHostRectangles k r c h hh hsmall)
    (ordinaryHostRectangles_chain k r c h hh hsmall)

@[simp] theorem ordinaryHostProfile_rectangles (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) :
    (ordinaryHostProfile k r c h hh hsmall).rectangles =
      ordinaryHostRectangles k r c h hh hsmall := by
  exact profileOfChain_rectangles _ _

theorem ordinaryHostRect_bounds (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) (i : Fin 6) :
    r - 1 ≤ (ordinaryHostRect k r c h hh hsmall i).lo 0 ∧
    (ordinaryHostRect k r c h hh hsmall i).hi 0 ≤ r + 1 ∧
    c - 1 < (ordinaryHostRect k r c h hh hsmall i).lo 1 ∧
    (ordinaryHostRect k r c h hh hsmall i).hi 1 < c + 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> cases k <;> fin_cases i <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle] <;> linarith

/-- Every actual port stays in its fixed closed protection square. -/
theorem ordinaryHostProfile_in_box (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) :
    (ordinaryHostProfile k r c h hh hsmall).carrier ⊆
      {x | r-1 ≤ x 0 ∧ x 0 ≤ r+1 ∧ c-1 ≤ x 1 ∧ x 1 ≤ c+1} := by
  rintro x ⟨a, ha, hxa⟩
  rw [ordinaryHostProfile_rectangles] at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨hx0, hx1, hz0, hz1⟩ := ordinaryHostRect_bounds k r c h hh hsmall i
  exact ⟨hx0.trans (hxa 0).1, (hxa 0).2.trans hx1,
    hz0.le.trans (hxa 1).1, (hxa 1).2.trans hz1.le⟩

/-- The prescribed ordinary gate has fixed width, independent of h. -/
def ordinaryHostGate (k : OrdinaryHostKind) (r c : ℝ) : Rect :=
  let side : ℝ := match k with
    | .xBeforeZ | .zBeforeX => 1
    | .yBeforeZ | .zBeforeY => -1
  rectangle (r + side - 1/100) (r + side + 1/100)
    (c - 3/50) (c - 1/25) (by linarith) (by linarith)

theorem ordinaryHostGate_overlap (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) :
    RectOverlap (ordinaryHostRect k r c h hh hsmall 5) (ordinaryHostGate k r c) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> cases k <;> fin_cases j <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, ordinaryHostGate, rectangle] <;>
    linarith

/-- A routed corridor containing the prescribed gate overlaps the actual local
port with positive area. Only the gate, never the protection square, is used. -/
theorem ordinaryHostProfile_overlaps_route (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hsmall : h < 1/1000) (route : Profile)
    (hgate : (ordinaryHostGate k r c).closed ⊆ route.carrier) :
    (interior route.carrier ∩
      interior (ordinaryHostProfile k r c h hh hsmall).carrier).Nonempty := by
  obtain ⟨x, hxport, hxgate⟩ := rectOverlap_interior
    (ordinaryHostGate_overlap k r c h hh hsmall)
  have hm : ordinaryHostRect k r c h hh hsmall 5 ∈
      (ordinaryHostProfile k r c h hh hsmall).rectangles := by
    rw [ordinaryHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨5, rfl⟩
  exact ⟨x, interior_mono hgate hxgate, interior_mono (rect_subset_profile hm) hxport⟩

theorem xBeforeZ_host_right (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (i : Fin 6) :
    r ≤ (ordinaryHostRect .xBeforeZ r c h hh hsmall i).lo 0 := by
  fin_cases i <;> norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle] <;>
    linarith

theorem yBeforeZ_host_left (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (i : Fin 6) :
    (ordinaryHostRect .yBeforeZ r c h hh hsmall i).hi 0 ≤ r := by
  fin_cases i <;> norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle] <;>
    linarith

/-- Full constituent classification used during Z's lift and negative-y tail:
every piece of its later Y host is either to the right of xi, or below c-h.
In particular the new LEFT connector is included, rather than silently
discarded after the local joint has released. -/
theorem zBeforeY_host_right_or_below (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (i : Fin 6) :
    r ≤ (ordinaryHostRect .zBeforeY r c h hh hsmall i).lo 0 ∨
      (ordinaryHostRect .zBeforeY r c h hh hsmall i).hi 1 ≤ c-h := by
  fin_cases i
  · left; norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle]; linarith
  · left; norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle]; linarith
  · left; norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle]
  · left; norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle]
  · right; norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle]
  · right; norm_num [ordinaryHostRect, ordinaryHostCoordinates, rectangle]

def keyHostCoordinates (h : ℝ) : Fin 5 → Fin 4 → ℝ :=
  ![![20*h, 23*h, -2*h, -h], ![20*h, 21*h, -h, 0],
    ![22*h, 23*h, -h, 0], ![20*h, 21*h, -1/2, -h],
    ![-1/10, 1/5, -1, -9/20]]

theorem keyHostCoordinates_positive {h : ℝ} (hh : 0 < h)
    (hsmall : h < 1/1000) (i : Fin 5) :
    keyHostCoordinates h i 0 < keyHostCoordinates h i 1 ∧
    keyHostCoordinates h i 2 < keyHostCoordinates h i 3 := by
  constructor <;> fin_cases i <;> norm_num [keyHostCoordinates] <;> linarith

def keyHostRect (r c h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (i : Fin 5) : Rect :=
  rectangle (r + keyHostCoordinates h i 0) (r + keyHostCoordinates h i 1)
    (c + keyHostCoordinates h i 2) (c + keyHostCoordinates h i 3)
    (by linarith [(keyHostCoordinates_positive hh hsmall i).1])
    (by linarith [(keyHostCoordinates_positive hh hsmall i).2])

def keyHostParent : Fin 5 → Fin 5 := ![0, 0, 0, 0, 3]

theorem keyHostParent_lt (i : Fin 5) (hi : i.val ≠ 0) :
    (keyHostParent i).val < i.val := by
  fin_cases i <;> norm_num [keyHostParent] at *

theorem keyHost_join_parent (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (i : Fin 5) (hi : i.val ≠ 0) :
    RectJoin (keyHostRect r c h hh hsmall (keyHostParent i))
      (keyHostRect r c h hh hsmall i) := by
  fin_cases i
  · exact (hi rfl).elim
  · right; left
    refine ⟨1, ?_, ?_⟩
    · norm_num [keyHostParent, keyHostRect, keyHostCoordinates, rectangle]
    · intro j hj
      fin_cases j
      · simp only [max_lt_iff, lt_min_iff]
        constructor <;> constructor <;>
          norm_num [keyHostParent, keyHostRect, keyHostCoordinates, rectangle] <;> linarith
      · exact (hj rfl).elim
  · right; left
    refine ⟨1, ?_, ?_⟩
    · norm_num [keyHostParent, keyHostRect, keyHostCoordinates, rectangle]
    · intro j hj
      fin_cases j
      · simp only [max_lt_iff, lt_min_iff]
        constructor <;> constructor <;>
          norm_num [keyHostParent, keyHostRect, keyHostCoordinates, rectangle] <;> linarith
      · exact (hj rfl).elim
  · apply RectJoin.of_overlap
    intro j
    constructor <;> fin_cases j <;> norm_num [keyHostParent, keyHostRect,
      keyHostCoordinates, rectangle] <;> linarith
  · apply RectJoin.of_overlap
    intro j
    constructor <;> fin_cases j <;> norm_num [keyHostParent, keyHostRect,
      keyHostCoordinates, rectangle] <;> linarith

def keyHostRectangles (r c h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000) :
    List Rect := List.ofFn (keyHostRect r c h hh hsmall)

theorem keyHostRectangles_chain (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) : RectChain (keyHostRectangles r c h hh hsmall) := by
  unfold keyHostRectangles
  apply RectChain.ofFn
  · omega
  · intro i hi
    exact ⟨keyHostParent i, keyHostParent_lt i hi,
      keyHost_join_parent r c h hh hsmall i hi⟩

noncomputable def keyHostProfile (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) : Profile :=
  profileOfChain (keyHostRectangles r c h hh hsmall)
    (keyHostRectangles_chain r c h hh hsmall)

@[simp] theorem keyHostProfile_rectangles (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) : (keyHostProfile r c h hh hsmall).rectangles =
      keyHostRectangles r c h hh hsmall := profileOfChain_rectangles _ _

theorem keyHostRect_bounds (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (i : Fin 5) :
    r - 1 < (keyHostRect r c h hh hsmall i).lo 0 ∧
    (keyHostRect r c h hh hsmall i).hi 0 < r + 1 ∧
    c - 1 ≤ (keyHostRect r c h hh hsmall i).lo 1 ∧
    (keyHostRect r c h hh hsmall i).hi 1 ≤ c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;>
    norm_num [keyHostRect, keyHostCoordinates, rectangle] <;> linarith

/-- The complete local key receiver, including its stem and bottom pad, stays
below z=c. This is the local contribution to the whole-key front proof. -/
theorem keyHostProfile_below (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) :
    (keyHostProfile r c h hh hsmall).carrier ⊆ {x | x 1 ≤ c} := by
  rintro x ⟨a, ha, hxa⟩
  rw [keyHostProfile_rectangles] at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact (hxa 1).2.trans (keyHostRect_bounds r c h hh hsmall i).2.2.2

def rootHostGate (r c : ℝ) : Rect :=
  rectangle (r-1/100) (r+1/100) (c-101/100) (c-99/100)
    (by linarith) (by linarith)

theorem keyHostGate_overlap (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) :
    RectOverlap (keyHostRect r c h hh hsmall 4) (rootHostGate r c) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [keyHostRect, keyHostCoordinates, rootHostGate, rectangle] <;> linarith

theorem keyHostProfile_overlaps_route (r c h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (route : Profile)
    (hgate : (rootHostGate r c).closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (keyHostProfile r c h hh hsmall).carrier).Nonempty := by
  obtain ⟨x, hxport, hxgate⟩ := rectOverlap_interior
    (keyHostGate_overlap r c h hh hsmall)
  have hm : keyHostRect r c h hh hsmall 4 ∈
      (keyHostProfile r c h hh hsmall).rectangles := by
    rw [keyHostProfile_rectangles]
    exact List.mem_ofFn.mpr ⟨4, rfl⟩
  exact ⟨x, interior_mono hgate hxgate, interior_mono (rect_subset_profile hm) hxport⟩

/-- When the key edge is absent, only this small bottom pad is retained on the
host. No unused cap arm, contact gadget, or virtual upward strip is material. -/
def missingKeyPad (r c : ℝ) : Rect :=
  rectangle (r-1/10) (r+1/10) (c-1) (c-9/10) (by linarith) (by linarith)

def missingKeyProfile (r c : ℝ) : Profile := GlueGeom.rectangleProfile (missingKeyPad r c)

theorem missingKeyPad_gate_overlap (r c : ℝ) :
    RectOverlap (missingKeyPad r c) (rootHostGate r c) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [missingKeyPad, rootHostGate, rectangle] <;> linarith

theorem missingKeyProfile_below (r c : ℝ) :
    (missingKeyProfile r c).carrier ⊆ {x | x 1 ≤ c-9/10} := by
  intro x hx
  rw [missingKeyProfile, GlueGeom.rectangleProfile_carrier] at hx
  exact (hx 1).2

#print axioms ordinaryHostRectangles_chain
#print axioms ordinaryHostProfile_in_box
#print axioms keyHostRectangles_chain
#print axioms keyHostProfile_below
#print axioms ordinaryHostProfile_overlaps_route
#print axioms zBeforeY_host_right_or_below

end

end BlockGeom
end Conj1
