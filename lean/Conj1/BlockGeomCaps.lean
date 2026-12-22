import Mathlib
import Conj1.Model
import Conj1.BlockGeomLayoutBoxes
import Conj1.BlockGeomPaths
import Conj1.BlockGeomProfileJoin

/- -/

namespace Conj1
namespace BlockGeom
namespace Caps

structure Data where
  u : ℝ
  v : ℝ
  rx : ℝ
  ry : ℝ
  xmax : ℝ
  ymax : ℝ
  h : ℝ
  core_x : u < rx
  core_y : v < ry
  rx_bound : rx ≤ xmax
  ry_bound : ry ≤ ymax
  hpos : 0 < h
  hsmall : h < 1 / 1000

structure XPort (d : Data) where
  a : ℝ
  eta : ℝ
  support_bound : a ≤ d.xmax
  arm_room : d.rx + 1 < a
  row_low : d.v + 1 < eta
  row_high : eta + 1 < d.ry

structure YPort (d : Data) where
  b : ℝ
  xi : ℝ
  support_bound : b ≤ d.ymax
  arm_room : d.ry + 1 < b
  column_low : d.u + 1 < xi
  column_high : xi + 1 < d.rx

noncomputable def core (d : Data) : Rect := rectangle d.u d.rx d.v d.ry d.core_x d.core_y

noncomputable def xEarlyArm (d : Data) (p : XPort d) : Rect :=
  rectangle (d.rx-d.h) (p.a-4*d.h) p.eta (p.eta+d.h)
    (by linarith [d.hsmall, p.arm_room]) (by linarith [d.hpos])
noncomputable def xEarlyBar (d : Data) (p : XPort d) : Rect :=
  rectangle (p.a-5*d.h) (p.a+3*d.h) p.eta (p.eta+d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def xEarlyLeft (d : Data) (p : XPort d) : Rect :=
  rectangle (p.a-2*d.h) (p.a-d.h) p.eta (p.eta+11*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def xEarlyRight (d : Data) (p : XPort d) : Rect :=
  rectangle (p.a+d.h) (p.a+2*d.h) p.eta (p.eta+11*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def xEarly (d : Data) (p : XPort d) : List Rect :=
  [xEarlyArm d p, xEarlyBar d p, xEarlyLeft d p, xEarlyRight d p]

noncomputable def zEarlyXArm (d : Data) (p : XPort d) : Rect :=
  rectangle (d.rx-d.h) (p.a-1/2) (p.eta-1/10) (p.eta+1/10)
    (by linarith [d.hpos, p.arm_room]) (by linarith)
noncomputable def zEarlyXTongue (d : Data) (p : XPort d) : Rect :=
  rectangle (p.a-3/5) (p.a+d.h) (p.eta-d.h) (p.eta+d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def zEarlyXShoulder (d : Data) (p : XPort d) : Rect :=
  rectangle (p.a-5*d.h) (p.a-d.h) (p.eta-2*d.h) (p.eta+2*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def zEarlyX (d : Data) (p : XPort d) : List Rect :=
  [zEarlyXArm d p, zEarlyXTongue d p, zEarlyXShoulder d p]

noncomputable def yEarlyArm (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi-d.h) p.xi (d.ry-d.h) (p.b-4*d.h)
    (by linarith [d.hpos]) (by linarith [d.hsmall, p.arm_room])
noncomputable def yEarlyBar (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi-d.h) p.xi (p.b-5*d.h) (p.b+3*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def yEarlyLow (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi-11*d.h) p.xi (p.b-2*d.h) (p.b-d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def yEarlyHigh (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi-11*d.h) p.xi (p.b+d.h) (p.b+2*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def yEarly (d : Data) (p : YPort d) : List Rect :=
  [yEarlyArm d p, yEarlyBar d p, yEarlyLow d p, yEarlyHigh d p]

noncomputable def zEarlyYArm (d : Data) (p : YPort d) : Rect :=
  rectangle p.xi (p.xi+d.h) (d.ry-d.h) (p.b-4*d.h)
    (by linarith [d.hpos]) (by linarith [d.hsmall, p.arm_room])
noncomputable def zEarlyYBar (d : Data) (p : YPort d) : Rect :=
  rectangle p.xi (p.xi+d.h) (p.b-5*d.h) (p.b+3*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def zEarlyYLow (d : Data) (p : YPort d) : Rect :=
  rectangle p.xi (p.xi+11*d.h) (p.b-2*d.h) (p.b-d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def zEarlyYHigh (d : Data) (p : YPort d) : Rect :=
  rectangle p.xi (p.xi+11*d.h) (p.b+d.h) (p.b+2*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def zEarlyY (d : Data) (p : YPort d) : List Rect :=
  [zEarlyYArm d p, zEarlyYBar d p, zEarlyYLow d p, zEarlyYHigh d p]

noncomputable def keyXArm (d : Data) (p : XPort d) : Rect :=
  rectangle (d.rx-d.h) (p.a-2*d.h) (p.eta+21*d.h) (p.eta+22*d.h)
    (by linarith [d.hsmall, p.arm_room]) (by linarith [d.hpos])
noncomputable def keyXBar (d : Data) (p : XPort d) : Rect :=
  rectangle (p.a-3*d.h) (p.a+6*d.h) (p.eta+21*d.h) (p.eta+22*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def keyXLeft (d : Data) (p : XPort d) : Rect :=
  rectangle (p.a-2*d.h) (p.a-d.h) (p.eta+20*d.h) (p.eta+23*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def keyXRight (d : Data) (p : XPort d) : Rect :=
  rectangle (p.a+d.h) (p.a+2*d.h) (p.eta+20*d.h) (p.eta+23*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def keyX (d : Data) (p : XPort d) : List Rect :=
  [keyXArm d p, keyXBar d p, keyXLeft d p, keyXRight d p]

noncomputable def keyYArm (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi+21*d.h) (p.xi+22*d.h) (d.ry-d.h) (p.b-2*d.h)
    (by linarith [d.hpos]) (by linarith [d.hsmall, p.arm_room])
noncomputable def keyYBar (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi+21*d.h) (p.xi+22*d.h) (p.b-3*d.h) (p.b+6*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def keyYLow (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi+20*d.h) (p.xi+23*d.h) (p.b-2*d.h) (p.b-d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def keyYHigh (d : Data) (p : YPort d) : Rect :=
  rectangle (p.xi+20*d.h) (p.xi+23*d.h) (p.b+d.h) (p.b+2*d.h)
    (by linarith [d.hpos]) (by linarith [d.hpos])
noncomputable def keyY (d : Data) (p : YPort d) : List Rect :=
  [keyYArm d p, keyYBar d p, keyYLow d p, keyYHigh d p]

/-- A star attachment with one arm and three pieces joining its local bar. -/
theorem append_four {rs : List Rect} (hc : RectChain rs) {c a b l r : Rect}
    (hcore : c ∈ rs) (hca : RectJoin c a) (hab : RectJoin a b)
    (hbl : RectJoin b l) (hbr : RectJoin b r) :
    RectChain (rs ++ [a,b,l,r]) := by
  have h1 := RectChain.append hc a ⟨c, hcore, hca⟩
  have h2 := RectChain.append h1 b ⟨a, by simp, hab⟩
  have h3 := RectChain.append h2 l ⟨b, by simp, hbl⟩
  have h4 := RectChain.append h3 r ⟨b, by simp, hbr⟩
  simpa only [List.append_assoc, List.singleton_append] using h4

theorem append_three {rs : List Rect} (hc : RectChain rs) {c a b s : Rect}
    (hcore : c ∈ rs) (hca : RectJoin c a) (hab : RectJoin a b)
    (hbs : RectJoin b s) : RectChain (rs ++ [a,b,s]) := by
  have h1 := RectChain.append hc a ⟨c, hcore, hca⟩
  have h2 := RectChain.append h1 b ⟨a, by simp, hab⟩
  have h3 := RectChain.append h2 s ⟨b, by simp, hbs⟩
  simpa only [List.append_assoc, List.singleton_append] using h3

theorem xEarly_attaches (d : Data) (p : XPort d) {rs : List Rect}
    (hc : RectChain rs) (hcore : core d ∈ rs) : RectChain (rs ++ xEarly d p) := by
  apply append_four (c := core d) hc hcore <;> apply RectJoin.of_overlap <;>
    intro j <;> fin_cases j <;> constructor <;>
    dsimp [core, xEarlyArm, xEarlyBar, xEarlyLeft, xEarlyRight, rectangle] <;>
    linarith [d.core_x, d.core_y, d.hpos, d.hsmall, p.arm_room, p.row_low, p.row_high]

theorem zEarlyX_attaches (d : Data) (p : XPort d) {rs : List Rect}
    (hc : RectChain rs) (hcore : core d ∈ rs) : RectChain (rs ++ zEarlyX d p) := by
  apply append_three (c := core d) hc hcore <;> apply RectJoin.of_overlap <;>
    intro j <;> fin_cases j <;> constructor <;>
    dsimp [core, zEarlyXArm, zEarlyXTongue, zEarlyXShoulder, rectangle] <;>
    linarith [d.core_x, d.core_y, d.hpos, d.hsmall, p.arm_room, p.row_low, p.row_high]

theorem yEarly_attaches (d : Data) (p : YPort d) {rs : List Rect}
    (hc : RectChain rs) (hcore : core d ∈ rs) : RectChain (rs ++ yEarly d p) := by
  apply append_four (c := core d) hc hcore <;> apply RectJoin.of_overlap <;>
    intro j <;> fin_cases j <;> constructor <;>
    dsimp [core, yEarlyArm, yEarlyBar, yEarlyLow, yEarlyHigh, rectangle] <;>
    linarith [d.core_x, d.core_y, d.hpos, d.hsmall, p.arm_room,
      p.column_low, p.column_high]

theorem zEarlyY_attaches (d : Data) (p : YPort d) {rs : List Rect}
    (hc : RectChain rs) (hcore : core d ∈ rs) : RectChain (rs ++ zEarlyY d p) := by
  apply append_four (c := core d) hc hcore <;> apply RectJoin.of_overlap <;>
    intro j <;> fin_cases j <;> constructor <;>
    dsimp [core, zEarlyYArm, zEarlyYBar, zEarlyYLow, zEarlyYHigh, rectangle] <;>
    linarith [d.core_x, d.core_y, d.hpos, d.hsmall, p.arm_room,
      p.column_low, p.column_high]

theorem keyX_attaches (d : Data) (p : XPort d) {rs : List Rect}
    (hc : RectChain rs) (hcore : core d ∈ rs) : RectChain (rs ++ keyX d p) := by
  apply append_four (c := core d) hc hcore <;> apply RectJoin.of_overlap <;>
    intro j <;> fin_cases j <;> constructor <;>
    dsimp [core, keyXArm, keyXBar, keyXLeft, keyXRight, rectangle] <;>
    linarith [d.core_x, d.core_y, d.hpos, d.hsmall, p.arm_room, p.row_low, p.row_high]

theorem keyY_attaches (d : Data) (p : YPort d) {rs : List Rect}
    (hc : RectChain rs) (hcore : core d ∈ rs) : RectChain (rs ++ keyY d p) := by
  apply append_four (c := core d) hc hcore <;> apply RectJoin.of_overlap <;>
    intro j <;> fin_cases j <;> constructor <;>
    dsimp [core, keyYArm, keyYBar, keyYLow, keyYHigh, rectangle] <;>
    linarith [d.core_x, d.core_y, d.hpos, d.hsmall, p.arm_room,
      p.column_low, p.column_high]

theorem xEarly_bounds (d : Data) (p : XPort d) {r : Rect} (hr : r ∈ xEarly d p) :
    r.hi 0 ≤ d.xmax + 3*d.h ∧ r.hi 1 ≤ d.ymax + 3*d.h := by
  simp only [xEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp [xEarlyArm, xEarlyBar, xEarlyLeft, xEarlyRight, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.row_high, d.ry_bound]

theorem zEarlyX_bounds (d : Data) (p : XPort d) {r : Rect} (hr : r ∈ zEarlyX d p) :
    r.hi 0 ≤ d.xmax + 3*d.h ∧ r.hi 1 ≤ d.ymax + 3*d.h := by
  simp only [zEarlyX, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> constructor <;>
    dsimp [zEarlyXArm, zEarlyXTongue, zEarlyXShoulder, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.row_high, d.ry_bound]

theorem yEarly_bounds (d : Data) (p : YPort d) {r : Rect} (hr : r ∈ yEarly d p) :
    r.hi 0 ≤ d.xmax + 3*d.h ∧ r.hi 1 ≤ d.ymax + 3*d.h := by
  simp only [yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp [yEarlyArm, yEarlyBar, yEarlyLow, yEarlyHigh, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.column_high, d.rx_bound]

theorem zEarlyY_bounds (d : Data) (p : YPort d) {r : Rect} (hr : r ∈ zEarlyY d p) :
    r.hi 0 ≤ d.xmax + 3*d.h ∧ r.hi 1 ≤ d.ymax + 3*d.h := by
  simp only [zEarlyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp [zEarlyYArm, zEarlyYBar, zEarlyYLow, zEarlyYHigh, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.column_high, d.rx_bound]

/-- Complete unreflected column, including its entire long core arm. -/
theorem zEarlyY_column_bound (d : Data) (p : YPort d) {r : Rect}
    (hr : r ∈ zEarlyY d p) : r.hi 0 ≤ p.xi + 11*d.h := by
  simp only [zEarlyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    dsimp [zEarlyYArm, zEarlyYBar, zEarlyYLow, zEarlyYHigh, rectangle] <;>
    linarith [d.hpos]

theorem yEarly_column_bound (d : Data) (p : YPort d) {r : Rect}
    (hr : r ∈ yEarly d p) : r.hi 0 ≤ p.xi + 11*d.h := by
  simp only [yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    dsimp [yEarlyArm, yEarlyBar, yEarlyLow, yEarlyHigh, rectangle] <;>
    linarith [d.hpos]

theorem zEarlyY_column_cleared (d : Data) (p : YPort d) {r : Rect}
    (hr : r ∈ zEarlyY d p) : r.hi 0 - 12*d.h ≤ p.xi - d.h := by
  linarith [zEarlyY_column_bound d p hr]

theorem keyX_bounds (d : Data) (p : XPort d) {r : Rect} (hr : r ∈ keyX d p) :
    r.hi 0 ≤ d.xmax + 6*d.h ∧ r.hi 1 ≤ d.ymax + 6*d.h := by
  simp only [keyX, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp [keyXArm, keyXBar, keyXLeft, keyXRight, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.row_high, d.ry_bound]

theorem keyY_bounds (d : Data) (p : YPort d) {r : Rect} (hr : r ∈ keyY d p) :
    r.hi 0 ≤ d.xmax + 6*d.h ∧ r.hi 1 ≤ d.ymax + 6*d.h := by
  simp only [keyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp [keyYArm, keyYBar, keyYLow, keyYHigh, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.column_high, d.rx_bound]

/-- Every literal key row stays within its fixed private row window. -/
theorem keyX_row_window (d : Data) (p : XPort d) {r : Rect} (hr : r ∈ keyX d p) :
    p.eta-1 ≤ r.lo 1 ∧ r.hi 1 ≤ p.eta+1 := by
  simp only [keyX, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp [keyXArm, keyXBar, keyXLeft, keyXRight, rectangle] <;>
    linarith [d.hpos, d.hsmall]

theorem keyY_column_window (d : Data) (p : YPort d) {r : Rect} (hr : r ∈ keyY d p) :
    p.xi-1 ≤ r.lo 0 ∧ r.hi 0 ≤ p.xi+1 := by
  simp only [keyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> constructor <;>
    dsimp [keyYArm, keyYBar, keyYLow, keyYHigh, rectangle] <;>
    linarith [d.hpos, d.hsmall]

inductive OrdinaryPort (d : Data) where
  | xEarlier (p : XPort d)
  | zEarlierX (p : XPort d)
  | yEarlier (p : YPort d)
  | zEarlierY (p : YPort d)

noncomputable def OrdinaryPort.rectangles {d : Data} : OrdinaryPort d → List Rect
  | .xEarlier p => xEarly d p
  | .zEarlierX p => zEarlyX d p
  | .yEarlier p => yEarly d p
  | .zEarlierY p => zEarlyY d p

theorem OrdinaryPort.attaches {d : Data} (p : OrdinaryPort d) {rs : List Rect}
    (hc : RectChain rs) (hcore : core d ∈ rs) : RectChain (rs ++ p.rectangles) := by
  cases p with
  | xEarlier p => exact xEarly_attaches d p hc hcore
  | zEarlierX p => exact zEarlyX_attaches d p hc hcore
  | yEarlier p => exact yEarly_attaches d p hc hcore
  | zEarlierY p => exact zEarlyY_attaches d p hc hcore

theorem OrdinaryPort.bounds {d : Data} (p : OrdinaryPort d) {r : Rect}
    (hr : r ∈ p.rectangles) :
    r.hi 0 ≤ d.xmax + 3*d.h ∧ r.hi 1 ≤ d.ymax + 3*d.h := by
  cases p with
  | xEarlier p => exact xEarly_bounds d p hr
  | zEarlierX p => exact zEarlyX_bounds d p hr
  | yEarlier p => exact yEarly_bounds d p hr
  | zEarlierY p => exact zEarlyY_bounds d p hr

inductive KeyPort (d : Data) where
  | xHost (p : XPort d)
  | yHost (p : YPort d)

noncomputable def KeyPort.rectangles {d : Data} : KeyPort d → List Rect
  | .xHost p => keyX d p
  | .yHost p => keyY d p

theorem KeyPort.attaches {d : Data} (p : KeyPort d) {rs : List Rect}
    (hc : RectChain rs) (hcore : core d ∈ rs) : RectChain (rs ++ p.rectangles) := by
  cases p with
  | xHost p => exact keyX_attaches d p hc hcore
  | yHost p => exact keyY_attaches d p hc hcore

theorem KeyPort.bounds {d : Data} (p : KeyPort d) {r : Rect}
    (hr : r ∈ p.rectangles) :
    r.hi 0 ≤ d.xmax + 6*d.h ∧ r.hi 1 ≤ d.ymax + 6*d.h := by
  cases p with
  | xHost p => exact keyX_bounds d p hr
  | yHost p => exact keyY_bounds d p hr

theorem append_ports {P : Type*} (material : P → List Rect) (c : Rect)
    (hattach : ∀ p rs, RectChain rs → c ∈ rs → RectChain (rs ++ material p))
    (ports : List P) (rs : List Rect) (hc : RectChain rs) (hcore : c ∈ rs) :
    RectChain (rs ++ ports.flatMap material) := by
  induction ports generalizing rs with
  | nil => simpa using hc
  | cons p rest ih =>
    have hc' := hattach p rs hc hcore
    have hm : c ∈ rs ++ material p := List.mem_append.mpr (Or.inl hcore)
    simpa only [List.flatMap_cons, List.append_assoc] using ih _ hc' hm

noncomputable def ordinaryRectangles (d : Data) (ports : List (OrdinaryPort d)) : List Rect :=
  core d :: ports.flatMap OrdinaryPort.rectangles

noncomputable def keyRectangles (d : Data) (ports : List (KeyPort d)) : List Rect :=
  core d :: ports.flatMap KeyPort.rectangles

theorem ordinary_chain (d : Data) (ports : List (OrdinaryPort d)) :
    RectChain (ordinaryRectangles d ports) := by
  exact append_ports OrdinaryPort.rectangles (core d)
    (fun p _ hc hm => p.attaches hc hm) ports [core d] (.singleton _) (by simp)

theorem key_chain (d : Data) (ports : List (KeyPort d)) :
    RectChain (keyRectangles d ports) := by
  exact append_ports KeyPort.rectangles (core d)
    (fun p _ hc hm => p.attaches hc hm) ports [core d] (.singleton _) (by simp)

noncomputable def ordinaryProfile (d : Data) (ports : List (OrdinaryPort d)) : Profile :=
  profileOfChain (ordinaryRectangles d ports) (ordinary_chain d ports)

noncomputable def keyProfile (d : Data) (ports : List (KeyPort d)) : Profile :=
  profileOfChain (keyRectangles d ports) (key_chain d ports)

@[simp] theorem ordinaryProfile_rectangles (d : Data) (ports : List (OrdinaryPort d)) :
    (ordinaryProfile d ports).rectangles = ordinaryRectangles d ports :=
  profileOfChain_rectangles _ _

@[simp] theorem keyProfile_rectangles (d : Data) (ports : List (KeyPort d)) :
    (keyProfile d ports).rectangles = keyRectangles d ports :=
  profileOfChain_rectangles _ _

noncomputable def ordinaryPlate (d : Data) (ports : List (OrdinaryPort d)) (c : ℝ) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := ordinaryProfile d ports

noncomputable def keyPlate (d : Data) (ports : List (KeyPort d)) (c : ℝ) : Plate where
  normal := .z
  support := c
  halfThickness := d.h
  thickness_pos := d.hpos
  profile := keyProfile d ports

@[simp] theorem ordinaryPlate_normal (d : Data) (ps : List (OrdinaryPort d)) (c : ℝ) :
    (ordinaryPlate d ps c).normal = .z := rfl
@[simp] theorem ordinaryPlate_support (d : Data) (ps : List (OrdinaryPort d)) (c : ℝ) :
    (ordinaryPlate d ps c).support = c := rfl
@[simp] theorem ordinaryPlate_thickness (d : Data) (ps : List (OrdinaryPort d)) (c : ℝ) :
    (ordinaryPlate d ps c).halfThickness = d.h := rfl
@[simp] theorem keyPlate_normal (d : Data) (ps : List (KeyPort d)) (c : ℝ) :
    (keyPlate d ps c).normal = .z := rfl
@[simp] theorem keyPlate_support (d : Data) (ps : List (KeyPort d)) (c : ℝ) :
    (keyPlate d ps c).support = c := rfl
@[simp] theorem keyPlate_thickness (d : Data) (ps : List (KeyPort d)) (c : ℝ) :
    (keyPlate d ps c).halfThickness = d.h := rfl

theorem ordinary_rectangles_bounds (d : Data) (ports : List (OrdinaryPort d))
    {r : Rect} (hr : r ∈ ordinaryRectangles d ports) :
    r.hi 0 ≤ d.xmax + 3*d.h ∧ r.hi 1 ≤ d.ymax + 3*d.h := by
  rcases List.mem_cons.mp hr with rfl | hr
  · constructor <;> dsimp [core, rectangle] <;> linarith [d.rx_bound, d.ry_bound, d.hpos]
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hr
    exact p.bounds hp

theorem key_rectangles_bounds (d : Data) (ports : List (KeyPort d))
    {r : Rect} (hr : r ∈ keyRectangles d ports) :
    r.hi 0 ≤ d.xmax + 6*d.h ∧ r.hi 1 ≤ d.ymax + 6*d.h := by
  rcases List.mem_cons.mp hr with rfl | hr
  · constructor <;> dsimp [core, rectangle] <;> linarith [d.rx_bound, d.ry_bound, d.hpos]
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hr
    exact p.bounds hp

theorem ordinaryPlate_upper_bounds (d : Data) (ports : List (OrdinaryPort d)) (c : ℝ) :
    UpperBound (ordinaryPlate d ports c) .x (d.xmax + 3*d.h) ∧
    UpperBound (ordinaryPlate d ports c) .y (d.ymax + 3*d.h) := by
  constructor <;> intro b hb <;> obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  · have hr' : r ∈ ordinaryRectangles d ports := by simpa [ordinaryPlate] using hr
    simpa [ordinaryPlate, Rect.extrude, Axis.tangent] using
      (ordinary_rectangles_bounds d ports hr').1
  · have hr' : r ∈ ordinaryRectangles d ports := by simpa [ordinaryPlate] using hr
    simpa [ordinaryPlate, Rect.extrude, Axis.tangent] using
      (ordinary_rectangles_bounds d ports hr').2

theorem keyPlate_upper_bounds (d : Data) (ports : List (KeyPort d)) (c : ℝ) :
    UpperBound (keyPlate d ports c) .x (d.xmax + 6*d.h) ∧
    UpperBound (keyPlate d ports c) .y (d.ymax + 6*d.h) := by
  constructor <;> intro b hb <;> obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  · have hr' : r ∈ keyRectangles d ports := by simpa [keyPlate] using hr
    simpa [keyPlate, Rect.extrude, Axis.tangent] using
      (key_rectangles_bounds d ports hr').1
  · have hr' : r ∈ keyRectangles d ports := by simpa [keyPlate] using hr
    simpa [keyPlate, Rect.extrude, Axis.tangent] using
      (key_rectangles_bounds d ports hr').2

/- -/
noncomputable def macroData (N k : ℕ) (aMin aMax bMin bMax h : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (hh : 0 < h)
    (hsmall : h < 1/1000) : Data where
  u := capOrigin aMin (macroWidth N) k
  v := capOrigin bMin (macroWidth N) k
  rx := capOrigin aMin (macroWidth N) k + macroWidth N
  ry := capOrigin bMin (macroWidth N) k + macroWidth N
  xmax := aMax
  ymax := bMax
  h := h
  core_x := by linarith [macroWidth_pos N]
  core_y := by linarith [macroWidth_pos N]
  rx_bound := by
    have hleft := capOrigin_far_left (base := aMin) (macroWidth_pos N)
      (show (0:ℝ) ≤ (k:ℝ) by positivity)
    linarith
  ry_bound := by
    have hleft := capOrigin_far_left (base := bMin) (macroWidth_pos N)
      (show (0:ℝ) ≤ (k:ℝ) by positivity)
    linarith
  hpos := hh
  hsmall := hsmall

/-- Every support in the input's extrema and every private row numbered
below N satisfies the literal port inequalities, even with repeated supports. -/
noncomputable def macroXPort (N k i : ℕ) (aMin aMax bMin bMax h a : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (hh : 0 < h)
    (hsmall : h < 1/1000) (hi : i < N) (ha0 : aMin ≤ a) (ha1 : a ≤ aMax) :
    XPort (macroData N k aMin aMax bMin bMax h ha hb hh hsmall) where
  a := a
  eta := capOrigin bMin (macroWidth N) k + 10*((i:ℝ)+1)
  support_bound := ha1
  arm_room := by
    dsimp [macroData]
    have hleft := capOrigin_far_left (base := aMin) (macroWidth_pos N)
      (show (0:ℝ) ≤ (k:ℝ) by positivity)
    linarith
  row_low := by
    dsimp [macroData]
    have hi0 : (0:ℝ) ≤ (i:ℝ) := by positivity
    linarith
  row_high := by
    dsimp [macroData]
    exact (private_band_inside hi (capOrigin bMin (macroWidth N) k)).2

noncomputable def macroYPort (N k j : ℕ) (aMin aMax bMin bMax h b : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (hh : 0 < h)
    (hsmall : h < 1/1000) (hj : j < N) (hb0 : bMin ≤ b) (hb1 : b ≤ bMax) :
    YPort (macroData N k aMin aMax bMin bMax h ha hb hh hsmall) where
  b := b
  xi := capOrigin aMin (macroWidth N) k + 10*((j:ℝ)+1)
  support_bound := hb1
  arm_room := by
    dsimp [macroData]
    have hleft := capOrigin_far_left (base := bMin) (macroWidth_pos N)
      (show (0:ℝ) ≤ (k:ℝ) by positivity)
    linarith
  column_low := by
    dsimp [macroData]
    have hj0 : (0:ℝ) ≤ (j:ℝ) := by positivity
    linarith
  column_high := by
    dsimp [macroData]
    exact (private_band_inside hj (capOrigin aMin (macroWidth N) k)).2

/-- Numeric rectangle containment in the horizontal/vertical bars. These
are conclusions about every actual material rectangle, not assumptions on
the final Profile. The virtual bars themselves are never added as material. -/
def HorizontalBounds (d : Data) (r : Rect) : Prop :=
  d.u ≤ r.lo 0 ∧ r.hi 0 ≤ d.xmax+1 ∧ d.v ≤ r.lo 1 ∧ r.hi 1 ≤ d.ry
def VerticalBounds (d : Data) (r : Rect) : Prop :=
  d.u ≤ r.lo 0 ∧ r.hi 0 ≤ d.rx ∧ d.v ≤ r.lo 1 ∧ r.hi 1 ≤ d.ymax+1

theorem xEarly_horizontal (d : Data) (p : XPort d) (hx : d.u+1 ≤ d.rx)
    {r : Rect} (hr : r ∈ xEarly d p) : HorizontalBounds d r := by
  simp only [xEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp [xEarlyArm, xEarlyBar, xEarlyLeft, xEarlyRight, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.arm_room, p.row_low, p.row_high]

theorem zEarlyX_horizontal (d : Data) (p : XPort d) (hx : d.u+1 ≤ d.rx)
    {r : Rect} (hr : r ∈ zEarlyX d p) : HorizontalBounds d r := by
  simp only [zEarlyX, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp [zEarlyXArm, zEarlyXTongue, zEarlyXShoulder, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.arm_room, p.row_low, p.row_high]

theorem keyX_horizontal (d : Data) (p : XPort d) (hx : d.u+1 ≤ d.rx)
    {r : Rect} (hr : r ∈ keyX d p) : HorizontalBounds d r := by
  simp only [keyX, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp [keyXArm, keyXBar, keyXLeft, keyXRight, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.arm_room, p.row_low, p.row_high]

theorem yEarly_vertical (d : Data) (p : YPort d) (hy : d.v+1 ≤ d.ry)
    {r : Rect} (hr : r ∈ yEarly d p) : VerticalBounds d r := by
  simp only [yEarly, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp [yEarlyArm, yEarlyBar, yEarlyLow, yEarlyHigh, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.arm_room,
      p.column_low, p.column_high]

theorem zEarlyY_vertical (d : Data) (p : YPort d) (hy : d.v+1 ≤ d.ry)
    {r : Rect} (hr : r ∈ zEarlyY d p) : VerticalBounds d r := by
  simp only [zEarlyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp [zEarlyYArm, zEarlyYBar, zEarlyYLow, zEarlyYHigh, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.arm_room,
      p.column_low, p.column_high]

theorem keyY_vertical (d : Data) (p : YPort d) (hy : d.v+1 ≤ d.ry)
    {r : Rect} (hr : r ∈ keyY d p) : VerticalBounds d r := by
  simp only [keyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    dsimp [keyYArm, keyYBar, keyYLow, keyYHigh, rectangle] <;>
    linarith [d.hpos, d.hsmall, p.support_bound, p.arm_room,
      p.column_low, p.column_high]

def crossEnvelope (d : Data) : Set PlanePoint :=
  {x | (d.u ≤ x 0 ∧ x 0 ≤ d.xmax+1 ∧ d.v ≤ x 1 ∧ x 1 ≤ d.ry) ∨
    (d.u ≤ x 0 ∧ x 0 ≤ d.rx ∧ d.v ≤ x 1 ∧ x 1 ≤ d.ymax+1)}

theorem rect_subset_crossEnvelope {d : Data} {r : Rect}
    (h : HorizontalBounds d r ∨ VerticalBounds d r) : r.closed ⊆ crossEnvelope d := by
  intro x hx
  rcases h with h | h
  · exact Or.inl ⟨h.1.trans (hx 0).1, (hx 0).2.trans h.2.1,
      h.2.2.1.trans (hx 1).1, (hx 1).2.trans h.2.2.2⟩
  · exact Or.inr ⟨h.1.trans (hx 0).1, (hx 0).2.trans h.2.1,
      h.2.2.1.trans (hx 1).1, (hx 1).2.trans h.2.2.2⟩

theorem core_horizontal (d : Data) : HorizontalBounds d (core d) := by
  refine ⟨le_rfl, ?_, le_rfl, le_rfl⟩
  change d.rx ≤ d.xmax+1
  linarith [d.rx_bound]

theorem ordinaryProfile_subset_crossEnvelope (d : Data)
    (hx : d.u+1 ≤ d.rx) (hy : d.v+1 ≤ d.ry) (ports : List (OrdinaryPort d)) :
    (ordinaryProfile d ports).carrier ⊆ crossEnvelope d := by
  rintro x ⟨r, hr, hxr⟩
  rw [ordinaryProfile_rectangles] at hr
  apply rect_subset_crossEnvelope (r := r) _ hxr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Or.inl (core_horizontal d)
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hr
    cases p with
    | xEarlier p => exact Or.inl (xEarly_horizontal d p hx hp)
    | zEarlierX p => exact Or.inl (zEarlyX_horizontal d p hx hp)
    | yEarlier p => exact Or.inr (yEarly_vertical d p hy hp)
    | zEarlierY p => exact Or.inr (zEarlyY_vertical d p hy hp)

theorem keyProfile_subset_crossEnvelope (d : Data)
    (hx : d.u+1 ≤ d.rx) (hy : d.v+1 ≤ d.ry) (ports : List (KeyPort d)) :
    (keyProfile d ports).carrier ⊆ crossEnvelope d := by
  rintro x ⟨r, hr, hxr⟩
  rw [keyProfile_rectangles] at hr
  apply rect_subset_crossEnvelope (r := r) _ hxr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact Or.inl (core_horizontal d)
  · obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hr
    cases p with
    | xHost p => exact Or.inl (keyX_horizontal d p hx hp)
    | yHost p => exact Or.inr (keyY_vertical d p hy hp)

theorem crossEnvelope_macroData (N k : ℕ) (aMin aMax bMin bMax h : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (hh : 0 < h) (hs : h < 1/1000) :
    crossEnvelope (macroData N k aMin aMax bMin bMax h ha hb hh hs) =
      (macroCapEnvelope N k aMin aMax bMin bMax ha hb).carrier := by
  ext x
  exact ((macroCapEnvelope N k aMin aMax bMin bMax ha hb).mem_carrier x).symm

/-- Actual ordinary cap material is contained in the exact macro envelope.
There is no containment assumption; every constituent rectangle was checked. -/
theorem ordinaryProfile_in_macroEnvelope (N k : ℕ) (aMin aMax bMin bMax h : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (hh : 0 < h) (hs : h < 1/1000)
    (ports : List (OrdinaryPort (macroData N k aMin aMax bMin bMax h ha hb hh hs))) :
    (ordinaryProfile _ ports).carrier ⊆
      (macroCapEnvelope N k aMin aMax bMin bMax ha hb).carrier := by
  rw [← crossEnvelope_macroData N k aMin aMax bMin bMax h ha hb hh hs]
  apply ordinaryProfile_subset_crossEnvelope
  · dsimp [macroData, macroWidth]
    have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith
  · dsimp [macroData, macroWidth]
    have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith

/-- Key6h/23h teeth also remain inside the same h-independent envelope. -/
theorem keyProfile_in_macroEnvelope (N k : ℕ) (aMin aMax bMin bMax h : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) (hh : 0 < h) (hs : h < 1/1000)
    (ports : List (KeyPort (macroData N k aMin aMax bMin bMax h ha hb hh hs))) :
    (keyProfile _ ports).carrier ⊆
      (macroCapEnvelope N k aMin aMax bMin bMax ha hb).carrier := by
  rw [← crossEnvelope_macroData N k aMin aMax bMin bMax h ha hb hh hs]
  apply keyProfile_subset_crossEnvelope
  · dsimp [macroData, macroWidth]
    have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith
  · dsimp [macroData, macroWidth]
    have : (0:ℝ) ≤ (N:ℝ) := by positivity
    linarith

#print axioms ordinaryProfile
#print axioms keyProfile
#print axioms ordinaryPlate_upper_bounds
#print axioms zEarlyY_column_bound
#print axioms macroXPort
#print axioms macroYPort
#print axioms ordinaryProfile_in_macroEnvelope
#print axioms keyProfile_in_macroEnvelope

end Caps
end BlockGeom
end Conj1

