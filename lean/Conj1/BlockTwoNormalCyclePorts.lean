import Mathlib
import Conj1.BlockTwoNormal
import Conj1.GadgetsCore

/- -/

namespace Conj1.BlockTwoNormalCycle.Ports

noncomputable section

open Gadgets

def shiftRect (d : PlanePoint) (r : Rect) : Rect where
  lo j := r.lo j + d j
  hi j := r.hi j + d j
  positive j := by linarith [r.positive j]

theorem shiftRect_join (d : PlanePoint) {r s : Rect}
    (h : BlockGeom.RectJoin r s) :
    BlockGeom.RectJoin (shiftRect d r) (shiftRect d s) := by
  rcases h with h | ⟨i, h⟩ | ⟨i, h⟩
  · apply BlockGeom.RectJoin.of_overlap
    intro j
    have hj := (BlockGeom.rectOverlap_iff r s).mp h j
    constructor <;> dsimp [shiftRect] <;> linarith [hj.1, hj.2]
  · right; left
    refine ⟨i, ?_, ?_⟩
    · change r.hi i + d i = s.lo i + d i
      rw [h.edge]
    · intro j hj
      have ht := h.transverse j hj
      simp only [max_lt_iff, lt_min_iff] at ht ⊢
      dsimp [shiftRect]
      rcases ht with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      constructor <;> constructor <;> linarith
  · right; right
    refine ⟨i, ?_, ?_⟩
    · change s.hi i + d i = r.lo i + d i
      rw [h.edge]
    · intro j hj
      have ht := h.transverse j hj
      simp only [max_lt_iff, lt_min_iff] at ht ⊢
      dsimp [shiftRect]
      rcases ht with ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      constructor <;> constructor <;> linarith

theorem shiftRect_chain (d : PlanePoint) {rs : List Rect}
    (h : BlockGeom.RectChain rs) :
    BlockGeom.RectChain (rs.map (shiftRect d)) := by
  induction h with
  | singleton r => simpa using BlockGeom.RectChain.singleton (shiftRect d r)
  | @append rs h s ha ih =>
      have hj : ∃ r ∈ rs.map (shiftRect d),
          BlockGeom.RectJoin r (shiftRect d s) := by
        obtain ⟨r, hr, hrs⟩ := ha
        exact ⟨shiftRect d r, List.mem_map.mpr ⟨r, hr, rfl⟩,
          shiftRect_join d hrs⟩
      simpa only [List.map_append, List.map_cons, List.map_nil] using
        BlockGeom.RectChain.append ih (shiftRect d s) hj

theorem shiftRect_closed (d : PlanePoint) (r : Rect) (x : PlanePoint) :
    x ∈ (shiftRect d r).closed ↔ x - d ∈ r.closed := by
  constructor
  · intro hx j
    have hj := hx j
    change r.lo j + d j ≤ x j ∧ x j ≤ r.hi j + d j at hj
    change r.lo j ≤ x j - d j ∧ x j - d j ≤ r.hi j
    constructor <;> linarith [hj.1, hj.2]
  · intro hx j
    have hj := hx j
    change r.lo j ≤ x j - d j ∧ x j - d j ≤ r.hi j at hj
    change r.lo j + d j ≤ x j ∧ x j ≤ r.hi j + d j
    constructor <;> linarith [hj.1, hj.2]

def shiftProfile (d : PlanePoint) (rs : List Rect)
    (hc : BlockGeom.RectChain rs) : Profile :=
  BlockGeom.profileOfChain (rs.map (shiftRect d)) (shiftRect_chain d hc)

@[simp] theorem shiftProfile_rectangles (d : PlanePoint) (rs : List Rect)
    (hc : BlockGeom.RectChain rs) :
    (shiftProfile d rs hc).rectangles = rs.map (shiftRect d) := by
  simp [shiftProfile]

theorem mem_shiftProfile_carrier (d : PlanePoint) (rs : List Rect)
    (hc : BlockGeom.RectChain rs) (x : PlanePoint) :
    x ∈ (shiftProfile d rs hc).carrier ↔ x - d ∈ profileSet rs := by
  change (∃ r ∈ (shiftProfile d rs hc).rectangles, x ∈ r.closed) ↔ _
  rw [shiftProfile_rectangles]
  constructor
  · rintro ⟨r, hr, hx⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact ⟨s, hs, (shiftRect_closed d s x).mp hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨shiftRect d s, List.mem_map.mpr ⟨s, hs, rfl⟩,
      (shiftRect_closed d s x).mpr hx⟩

theorem shiftProfile_carrier (d : PlanePoint) (rs : List Rect)
    (hc : BlockGeom.RectChain rs) :
    (shiftProfile d rs hc).carrier = {x | x - d ∈ profileSet rs} := by
  ext x
  exact mem_shiftProfile_carrier d rs hc x

def tRect (h : ℝ) (hh : 0 < h) (i : Fin 4) : Rect :=
  (BlockTwoNormal.tPort h hh).get ⟨i.val, by simpa [BlockTwoNormal.tPort] using i.isLt⟩

def uRect (h : ℝ) (hh : 0 < h) (i : Fin 3) : Rect :=
  (BlockTwoNormal.uPort h hh).get ⟨i.val, by simpa [BlockTwoNormal.uPort] using i.isLt⟩

def keyRect (h : ℝ) (hh : 0 < h) (i : Fin 3) : Rect :=
  (BlockTwoNormal.keyPort h hh).get ⟨i.val, by simpa [BlockTwoNormal.keyPort] using i.isLt⟩

def hostRect (L h : ℝ) (hh : 0 < h) (hL : L < -h) (i : Fin 4) : Rect :=
  (BlockTwoNormal.keyHostPort 0 L h hh (by linarith)).get
    ⟨i.val, by simpa [BlockTwoNormal.keyHostPort] using i.isLt⟩

private theorem t_join (h : ℝ) (hh : 0 < h) (i : Fin 4) :
    BlockGeom.RectJoin (tRect h hh 0) (tRect h hh i) := by
  apply BlockGeom.RectJoin.of_overlap
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [tRect, BlockTwoNormal.tPort, BlockTwoNormal.rectangle] <;>
    (repeat' constructor) <;> linarith

private theorem u_join (h : ℝ) (hh : 0 < h) (i : Fin 3) :
    BlockGeom.RectJoin (uRect h hh 0) (uRect h hh i) := by
  apply BlockGeom.RectJoin.of_overlap
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [uRect, BlockTwoNormal.uPort, BlockTwoNormal.rectangle] <;>
    (repeat' constructor) <;> linarith

private theorem key_join (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i : Fin 3) :
    BlockGeom.RectJoin (keyRect h hh 0) (keyRect h hh i) := by
  apply BlockGeom.RectJoin.of_overlap
  intro j
  fin_cases i <;> fin_cases j <;>
    norm_num [keyRect, BlockTwoNormal.keyPort, BlockTwoNormal.rectangle] <;>
    (repeat' constructor) <;> linarith

private theorem host_join_lower (L h : ℝ) (hh : 0 < h) (hL : L < -h) :
    BlockGeom.RectJoin (hostRect L h hh hL 0) (hostRect L h hh hL 1) := by
  right; left
  refine ⟨0, ?_, ?_⟩
  · norm_num [hostRect, BlockTwoNormal.keyHostPort, BlockTwoNormal.rectangle]
  · intro j hj
    fin_cases j <;> norm_num at hj <;>
      norm_num [hostRect, BlockTwoNormal.keyHostPort, BlockTwoNormal.rectangle,
        max_lt_iff, lt_min_iff] <;>
      (repeat' constructor) <;> linarith

private theorem host_join_upper (L h : ℝ) (hh : 0 < h) (hL : L < -h) :
    BlockGeom.RectJoin (hostRect L h hh hL 0) (hostRect L h hh hL 2) := by
  right; left
  refine ⟨0, ?_, ?_⟩
  · norm_num [hostRect, BlockTwoNormal.keyHostPort, BlockTwoNormal.rectangle]
  · intro j hj
    fin_cases j <;> norm_num at hj <;>
      norm_num [hostRect, BlockTwoNormal.keyHostPort, BlockTwoNormal.rectangle,
        max_lt_iff, lt_min_iff] <;>
      (repeat' constructor) <;> linarith

private theorem host_join_extension (L h : ℝ) (hh : 0 < h) (hL : L < -h) :
    BlockGeom.RectJoin (hostRect L h hh hL 0) (hostRect L h hh hL 3) := by
  apply BlockGeom.RectJoin.of_overlap
  intro j
  fin_cases j <;>
    norm_num [hostRect, BlockTwoNormal.keyHostPort, BlockTwoNormal.rectangle] <;>
    (repeat' constructor) <;> linarith

theorem t_chain (h : ℝ) (hh : 0 < h) : BlockGeom.RectChain (BlockTwoNormal.tPort h hh) := by
  change BlockGeom.RectChain [tRect h hh 0, tRect h hh 1, tRect h hh 2, tRect h hh 3]
  exact BlockGeom.RectChain.four _ _ _ _ (t_join h hh 1)
    ⟨tRect h hh 0, by simp, t_join h hh 2⟩
    ⟨tRect h hh 0, by simp, t_join h hh 3⟩

theorem u_chain (h : ℝ) (hh : 0 < h) : BlockGeom.RectChain (BlockTwoNormal.uPort h hh) := by
  have h₂ : BlockGeom.RectChain [uRect h hh 0, uRect h hh 1] := by
    simpa using BlockGeom.RectChain.append (.singleton (uRect h hh 0))
      (uRect h hh 1) ⟨uRect h hh 0, by simp, u_join h hh 1⟩
  simpa only [uRect, BlockTwoNormal.uPort] using
    BlockGeom.RectChain.append h₂ (uRect h hh 2)
      ⟨uRect h hh 0, by simp, u_join h hh 2⟩

theorem key_chain (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    BlockGeom.RectChain (BlockTwoNormal.keyPort h hh) := by
  have h₂ : BlockGeom.RectChain [keyRect h hh 0, keyRect h hh 1] := by
    simpa using BlockGeom.RectChain.append (.singleton (keyRect h hh 0))
      (keyRect h hh 1) ⟨keyRect h hh 0, by simp, key_join h hh hs 1⟩
  simpa only [keyRect, BlockTwoNormal.keyPort] using
    BlockGeom.RectChain.append h₂ (keyRect h hh 2)
      ⟨keyRect h hh 0, by simp, key_join h hh hs 2⟩

theorem host_chain (L h : ℝ) (hh : 0 < h) (hL : L < -h) :
    BlockGeom.RectChain (BlockTwoNormal.keyHostPort 0 L h hh (by linarith)) := by
  change BlockGeom.RectChain [hostRect L h hh hL 0, hostRect L h hh hL 1,
    hostRect L h hh hL 2, hostRect L h hh hL 3]
  exact BlockGeom.RectChain.four _ _ _ _ (host_join_lower L h hh hL)
    ⟨hostRect L h hh hL 0, by simp, host_join_upper L h hh hL⟩
    ⟨hostRect L h hh hL 0, by simp, host_join_extension L h hh hL⟩

def portBox (o : Point) (n : Axis) (h : ℝ) (hh : 0 < h) (r : Rect) : Box :=
  (shiftRect (n.project o) r).extrude n (o n) h hh.le

def portPlate (o : Point) (n : Axis) (h : ℝ) (hh : 0 < h)
    (rs : List Rect) (hc : BlockGeom.RectChain rs) : Plate where
  normal := n
  support := o n
  halfThickness := h
  thickness_pos := hh
  profile := shiftProfile (n.project o) rs hc

@[simp] theorem portPlate_boxes (o : Point) (n : Axis) (h : ℝ) (hh : 0 < h)
    (rs : List Rect) (hc : BlockGeom.RectChain rs) :
    (portPlate o n h hh rs hc).boxes = rs.map (portBox o n h hh) := by
  simp [Plate.boxes, portPlate, portBox, List.map_map, Function.comp_def]

def horizontalNormal (isX : Bool) : Axis := if isX then .x else .y

def tPlate (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) : Plate :=
  portPlate o (horizontalNormal isX) h hh (BlockTwoNormal.tPort h hh) (t_chain h hh)

def uPlate (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) : Plate :=
  portPlate o (horizontalNormal isX) h hh (BlockTwoNormal.uPort h hh) (u_chain h hh)

def keyPlate (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Plate :=
  portPlate o .x h hh (BlockTwoNormal.keyPort h hh) (key_chain h hh hs)

/-- L is the left endpoint relative to the key's x support. -/
def hostPlate (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < -h) : Plate :=
  portPlate o .y h hh (BlockTwoNormal.keyHostPort 0 L h hh (by linarith))
    (host_chain L h hh hL)

def tBox (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) (i : Fin 4) : Box :=
  portBox o (horizontalNormal isX) h hh (tRect h hh i)

def uBox (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) (i : Fin 3) : Box :=
  portBox o (horizontalNormal isX) h hh (uRect h hh i)

def keyBox (o : Point) (h : ℝ) (hh : 0 < h) (i : Fin 3) : Box :=
  portBox o .x h hh (keyRect h hh i)

def hostBox (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < -h) (i : Fin 4) : Box :=
  portBox o .y h hh (hostRect L h hh hL i)

theorem t_boxes (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) :
    (tPlate o h hh isX).boxes =
      [tBox o h hh isX 0, tBox o h hh isX 1, tBox o h hh isX 2, tBox o h hh isX 3] := by
  simp [tPlate, tBox, tRect, BlockTwoNormal.tPort]

theorem u_boxes (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) :
    (uPlate o h hh isX).boxes =
      [uBox o h hh isX 0, uBox o h hh isX 1, uBox o h hh isX 2] := by
  simp [uPlate, uBox, uRect, BlockTwoNormal.uPort]

theorem key_boxes (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (keyPlate o h hh hs).boxes = [keyBox o h hh 0, keyBox o h hh 1, keyBox o h hh 2] := by
  simp [keyPlate, keyBox, keyRect, BlockTwoNormal.keyPort]

theorem host_boxes (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < -h) :
    (hostPlate o L h hh hL).boxes =
      [hostBox o L h hh hL 0, hostBox o L h hh hL 1,
       hostBox o L h hh hL 2, hostBox o L h hh hL 3] := by
  simp [hostPlate, hostBox, hostRect, BlockTwoNormal.keyHostPort]

theorem tBox_mem (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) (i : Fin 4) :
    tBox o h hh isX i ∈ (tPlate o h hh isX).boxes := by
  rw [t_boxes]; fin_cases i <;> simp

theorem uBox_mem (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) (i : Fin 3) :
    uBox o h hh isX i ∈ (uPlate o h hh isX).boxes := by
  rw [u_boxes]; fin_cases i <;> simp

theorem keyBox_mem (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i : Fin 3) :
    keyBox o h hh i ∈ (keyPlate o h hh hs).boxes := by
  rw [key_boxes]; fin_cases i <;> simp

theorem hostBox_mem (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < -h) (i : Fin 4) :
    hostBox o L h hh hL i ∈ (hostPlate o L h hh hL).boxes := by
  rw [host_boxes]; fin_cases i <;> simp

/-- The five blocker pairs for the literal T/U lists. -/
def ordinaryTIndex (isX : Bool) : Dir → Fin 4
  | .posX => if isX then 0 else 2
  | .negX => if isX then 0 else 3
  | .posY => if isX then 2 else 0
  | .negY => if isX then 3 else 0
  | .posZ => 0
  | .negZ => 1

def ordinaryUIndex (isX : Bool) : Dir → Fin 3
  | .posX => if isX then 2 else 0
  | .negX => if isX then 1 else 0
  | .posY => if isX then 0 else 2
  | .negY => if isX then 0 else 1
  | .posZ => 0
  | .negZ => 0

theorem ordinary_escape (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool)
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (tPlate o h hh isX) (uPlate o h hh (!isX))
      (Dir.posZ.displacement t) := by
  change ¬ Hits _ _ _
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  rw [t_boxes] at hb
  rw [u_boxes] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hc
  rcases hb with rfl | rfl | rfl | rfl
  all_goals rcases hc with rfl | rfl | rfl
  all_goals
    have hxyz := And.intro (hv Axis.x) (And.intro (hv Axis.y) (hv Axis.z))
    simp only [max_lt_iff, lt_min_iff] at hxyz
    cases isX <;>
      norm_num [tBox, uBox, portBox, horizontalNormal, shiftRect,
        tRect, uRect, BlockTwoNormal.tPort, BlockTwoNormal.uPort,
        BlockTwoNormal.rectangle, Rect.extrude, Axis.project, Axis.tangent,
        Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hxyz <;> linarith

theorem ordinary_blocked (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool)
    (d : Dir) (hd : d ≠ .posZ) (t : ℝ) (ht : 0 < t) (hth : t < h) :
    Collision (tPlate o h hh isX) (uPlate o h hh (!isX)) (d.displacement t) := by
  apply (hits_iff _ _ _).mpr
  refine ⟨tBox o h hh isX (ordinaryTIndex isX d),
    tBox_mem o h hh isX _, uBox o h hh (!isX) (ordinaryUIndex isX d),
    uBox_mem o h hh (!isX) _, ?_⟩
  intro a
  simp only [max_lt_iff, lt_min_iff]
  cases isX <;> cases d <;> cases a <;> norm_num at hd <;>
    norm_num [ordinaryTIndex, ordinaryUIndex, tBox, uBox, portBox,
      horizontalNormal, shiftRect, tRect, uRect, BlockTwoNormal.tPort,
      BlockTwoNormal.uPort, BlockTwoNormal.rectangle, Rect.extrude,
      Axis.project, Axis.tangent, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
      max_lt_iff, lt_min_iff] <;>
    (repeat' constructor) <;> linarith

theorem ordinary_rays (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) :
    RayCore (tPlate o h hh isX).boxes (uPlate o h hh (!isX)).boxes .posZ h := by
  exact ⟨ordinary_escape o h hh isX, ordinary_blocked o h hh isX⟩

theorem ordinary_mask (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) :
    F (tPlate o h hh isX) (uPlate o h hh (!isX)) = {Dir.posZ} :=
  (ordinary_rays o h hh isX).exact_mask hh _ _ rfl rfl

theorem ordinary_face (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) :
    FaceContact (tPlate o h hh isX) (uPlate o h hh (!isX)) := by
  apply faceContact_of_boxes (tBox_mem o h hh isX 0)
    (uBox_mem o h hh (!isX) 2) (horizontalNormal isX)
  · cases isX <;>
      norm_num [tBox, uBox, portBox, horizontalNormal, shiftRect,
        tRect, uRect, BlockTwoNormal.tPort, BlockTwoNormal.uPort,
        BlockTwoNormal.rectangle, Rect.extrude, Axis.project, Axis.tangent] <;> ring
  · intro a ha
    cases isX <;> cases a <;> norm_num [horizontalNormal] at ha <;>
      norm_num [tBox, uBox, portBox, horizontalNormal, shiftRect,
        tRect, uRect, BlockTwoNormal.tPort, BlockTwoNormal.uPort,
        BlockTwoNormal.rectangle, Rect.extrude, Axis.project, Axis.tangent,
        max_lt_iff, lt_min_iff] <;>
      (repeat' constructor) <;> linarith

theorem t_lower_z (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool)
    {b : Box} (hb : b ∈ (tPlate o h hh isX).boxes) : o .z ≤ b.lo .z := by
  rw [t_boxes] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> cases isX <;>
    norm_num [tBox, portBox, horizontalNormal, shiftRect, tRect,
      BlockTwoNormal.tPort, BlockTwoNormal.rectangle,
      Rect.extrude, Axis.project, Axis.tangent] <;> linarith

theorem u_upper_z (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool)
    {b : Box} (hb : b ∈ (uPlate o h hh isX).boxes) : b.hi .z ≤ o .z + 11*h := by
  rw [u_boxes] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> cases isX <;>
    norm_num [uBox, portBox, horizontalNormal, shiftRect, uRect,
      BlockTwoNormal.uPort, BlockTwoNormal.rectangle,
      Rect.extrude, Axis.project, Axis.tangent] <;> linarith

/-- Once lifted, the local T is above the local U for EVERY horizontal displacement. -/
theorem ordinary_raised_free (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool)
    (u : Point) (hu : u .z = 12*h) :
    ¬ Collision (tPlate o h hh isX) (uPlate o h hh (!isX)) u := by
  rintro ⟨b, hb, c, hc, x, hx, hy⟩
  have hxz := (hx Axis.z).1
  have hyz := (hy Axis.z).2
  change b.lo .z + u .z < x .z at hxz
  rw [hu] at hxz
  have hbz := t_lower_z o h hh isX hb
  have hcz := u_upper_z o h hh (!isX) hc
  linarith

theorem ordinary_lift (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool)
    (t : ℝ) (ht : 0 ≤ t) (_htop : t ≤ 12*h) :
    ¬ Collision (tPlate o h hh isX) (uPlate o h hh (!isX))
      (Dir.posZ.displacement t) := ordinary_escape o h hh isX t ht

theorem ordinary_tail (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool)
    (t : ℝ) (_ht : 0 ≤ t) :
    ¬ Collision (tPlate o h hh isX) (uPlate o h hh (!isX))
      (Dir.posZ.displacement (12*h) +
        (if isX then Dir.posX else Dir.negX).displacement t) := by
  apply ordinary_raised_free o h hh isX
  cases isX <;> norm_num [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

theorem ordinary_path (o : Point) (h : ℝ) (hh : 0 < h) (isX : Bool) :
    ∀ u ∈ (BlockTwoNormal.extractionPath h hh isX).trace,
      ¬ Collision (tPlate o h hh isX) (uPlate o h hh (!isX)) u :=
  BlockTwoNormal.extractionPath_free hh isX
    (ordinary_lift o h hh isX) (ordinary_tail o h hh isX)

def keyIndex : Dir → Fin 3
  | .posX => 0
  | .negX => 0
  | .posY => 1
  | .negY => 2
  | .posZ => 0
  | .negZ => 0

def hostIndex : Dir → Fin 4
  | .posX => 0
  | .negX => 0
  | .posY => 1
  | .negY => 1
  | .posZ => 2
  | .negZ => 1

theorem key_escape (o : Point) (L h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (hL : L < -h) (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (keyPlate o h hh hs) (hostPlate o L h hh hL)
      (Dir.posX.displacement t) := by
  change ¬ Hits _ _ _
  rw [hits_iff]
  rintro ⟨b, hb, c, hc, hv⟩
  rw [key_boxes] at hb
  rw [host_boxes] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hc
  rcases hb with rfl | rfl | rfl
  all_goals rcases hc with rfl | rfl | rfl | rfl
  all_goals
    have hxyz := And.intro (hv Axis.x) (And.intro (hv Axis.y) (hv Axis.z))
    simp only [max_lt_iff, lt_min_iff] at hxyz
    norm_num [keyBox, hostBox, portBox, shiftRect, keyRect, hostRect,
      BlockTwoNormal.keyPort, BlockTwoNormal.keyHostPort, BlockTwoNormal.rectangle,
      Rect.extrude, Axis.project, Axis.tangent,
      Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hxyz <;> linarith

theorem key_blocked (o : Point) (L h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (hL : L < -h) (d : Dir) (hd : d ≠ .posX)
    (t : ℝ) (ht : 0 < t) (hth : t < h) :
    Collision (keyPlate o h hh hs) (hostPlate o L h hh hL) (d.displacement t) := by
  apply (hits_iff _ _ _).mpr
  refine ⟨keyBox o h hh (keyIndex d), keyBox_mem o h hh hs _,
    hostBox o L h hh hL (hostIndex d), hostBox_mem o L h hh hL _, ?_⟩
  intro a
  simp only [max_lt_iff, lt_min_iff]
  cases d <;> cases a <;> norm_num at hd <;>
    norm_num [keyIndex, hostIndex, keyBox, hostBox, portBox, shiftRect,
      keyRect, hostRect, BlockTwoNormal.keyPort, BlockTwoNormal.keyHostPort,
      BlockTwoNormal.rectangle, Rect.extrude, Axis.project, Axis.tangent,
      Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
      max_lt_iff, lt_min_iff] <;>
    (repeat' constructor) <;> linarith

theorem key_rays (o : Point) (L h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (hL : L < -h) :
    RayCore (keyPlate o h hh hs).boxes (hostPlate o L h hh hL).boxes .posX h := by
  exact ⟨key_escape o L h hh hs hL, key_blocked o L h hh hs hL⟩

theorem key_mask (o : Point) (L h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (hL : L < -h) :
    F (keyPlate o h hh hs) (hostPlate o L h hh hL) = {Dir.posX} :=
  (key_rays o L h hh hs hL).exact_mask hh _ _ rfl rfl

theorem key_face (o : Point) (L h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (hL : L < -h) :
    FaceContact (keyPlate o h hh hs) (hostPlate o L h hh hL) := by
  apply faceContact_of_boxes (keyBox_mem o h hh hs 1)
    (hostBox_mem o L h hh hL 1) .y
  · norm_num [keyBox, hostBox, portBox, shiftRect, keyRect, hostRect,
      BlockTwoNormal.keyPort, BlockTwoNormal.keyHostPort, BlockTwoNormal.rectangle,
      Rect.extrude, Axis.project, Axis.tangent] <;> ring
  · intro a ha
    cases a <;> norm_num at ha <;>
      norm_num [keyBox, hostBox, portBox, shiftRect, keyRect, hostRect,
        BlockTwoNormal.keyPort, BlockTwoNormal.keyHostPort, BlockTwoNormal.rectangle,
        Rect.extrude, Axis.project, Axis.tangent, max_lt_iff, lt_min_iff] <;>
      (repeat' constructor) <;> linarith

theorem host_rear_bound (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < -h)
    {x : Point} (hx : x ∈ (hostPlate o L h hh hL).solid) : x .x ≤ o .x := by
  obtain ⟨b, hb, hx⟩ := hx
  rw [host_boxes] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    have hbnd := (hx Axis.x).2 <;>
    norm_num [hostBox, portBox, shiftRect, hostRect, BlockTwoNormal.keyHostPort,
      BlockTwoNormal.rectangle, Rect.extrude, Axis.project, Axis.tangent] at hbnd <;>
    linarith

theorem key_front (o : Point) (L h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (hL : L < -h) :
    Disjoint (FrontRegion (keyPlate o h hh hs) .posX) (hostPlate o L h hh hL).solid := by
  apply BlockTwoNormal.key_front_empty_of_material rfl
  intro x hx
  left
  have hb := host_rear_bound o L h hh hL hx
  change x .x < o .x + h
  linarith

#print axioms ordinary_mask
#print axioms ordinary_face
#print axioms ordinary_path
#print axioms key_mask
#print axioms key_face
#print axioms key_front

end
end Conj1.BlockTwoNormalCycle.Ports
