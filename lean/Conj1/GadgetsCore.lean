import Mathlib
import Conj1.Model
import Conj1.LockComb


/-!
# Exact local box geometry

Local lists describe actual material, never filled protection envelopes.
The interface to `Plate` is an equality of constituent boxes; construction of
the connected global profile remains a separate obligation. All local
coordinates and the positive half-thickness are symbolic.
-/

namespace Conj1
namespace Gadgets

@[simp] theorem axis_x_ne_y : Axis.x ≠ Axis.y := by decide
@[simp] theorem axis_x_ne_z : Axis.x ≠ Axis.z := by decide
@[simp] theorem axis_y_ne_x : Axis.y ≠ Axis.x := by decide
@[simp] theorem axis_y_ne_z : Axis.y ≠ Axis.z := by decide
@[simp] theorem axis_z_ne_x : Axis.z ≠ Axis.x := by decide
@[simp] theorem axis_z_ne_y : Axis.z ≠ Axis.y := by decide

def xyz (x y z : ℝ) : Point
  | .x => x
  | .y => y
  | .z => z

theorem axis_forall (P : Axis → Prop) :
    (∀ a, P a) ↔ P .x ∧ P .y ∧ P .z := by
  constructor
  · intro h
    exact ⟨h _, h _, h _⟩
  · rintro ⟨hx, hy, hz⟩ a
    cases a <;> assumption

/-- A finite union of open constituent boxes, exactly as in Model.Collision. -/
def Hits (bs cs : List Box) (u : Point) : Prop :=
  ∃ b ∈ bs, ∃ c ∈ cs, ∃ x : Point,
    x ∈ (b.translate u).openSet ∧ x ∈ c.openSet

def Solid (bs : List Box) : Set Point :=
  {x | ∃ b ∈ bs, x ∈ b.closed}

theorem collision_eq_hits (p q : Plate) : Collision p q = Hits p.boxes q.boxes := rfl

/-- Strict interval overlap is equivalent to an actual interior witness. -/
theorem box_overlap_iff (b c : Box) (u : Point) :
    (∃ x : Point, x ∈ (b.translate u).openSet ∧ x ∈ c.openSet) ↔
    ∀ a, max (b.lo a + u a) (c.lo a) < min (b.hi a + u a) (c.hi a) := by
  constructor
  · rintro ⟨x, hx, hy⟩ a
    have hx' := hx a
    have hy' := hy a
    change b.lo a + u a < x a ∧ x a < b.hi a + u a at hx'
    exact lt_trans (max_lt hx'.1 hy'.1) (lt_min hx'.2 hy'.2)
  · intro h
    let x : Point := fun a =>
      (max (b.lo a + u a) (c.lo a) + min (b.hi a + u a) (c.hi a)) / 2
    have hm a : max (b.lo a + u a) (c.lo a) < x a ∧
        x a < min (b.hi a + u a) (c.hi a) := by
      dsimp [x]
      constructor <;> linarith [h a]
    refine ⟨x, ?_, ?_⟩
    · intro a
      change b.lo a + u a < x a ∧ x a < b.hi a + u a
      exact ⟨lt_of_le_of_lt (le_max_left _ _) (hm a).1,
        lt_of_lt_of_le (hm a).2 (min_le_left _ _)⟩
    · intro a
      exact ⟨lt_of_le_of_lt (le_max_right _ _) (hm a).1,
        lt_of_lt_of_le (hm a).2 (min_le_right _ _)⟩

theorem hits_iff (bs cs : List Box) (u : Point) :
    Hits bs cs u ↔ ∃ b ∈ bs, ∃ c ∈ cs,
      ∀ a, max (b.lo a + u a) (c.lo a) < min (b.hi a + u a) (c.hi a) := by
  simp only [Hits, box_overlap_iff]

/-- The local collision bounds imply the exact binding-model singleton mask. -/
theorem F_singleton_of_window (p q : Plate) (e : Dir) (r : ℝ) (hr : 0 < r)
    (hsafe : ∀ t, 0 < t → t < r → ¬ Collision p q (e.displacement t))
    (hblock : ∀ d, d ≠ e → ∀ t, 0 < t → t < r →
      Collision p q (d.displacement t)) : F p q = {e} := by
  classical
  ext d
  simp only [mem_F, Finset.mem_singleton]
  constructor
  · rintro ⟨η, hη, hfree⟩
    by_contra hde
    let t := min η r / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htr : t < r := by dsimp [t]; have := min_le_right η r; linarith
    have htη : t < η := by dsimp [t]; have := min_le_left η r; linarith
    exact hfree t ht htη (hblock d hde t ht htr)
  · rintro rfl
    exact ⟨r, hr, hsafe⟩

theorem realJoint_of_singleton {p q : Plate} {e : Dir} (he : F p q = {e}) :
    RealJoint p q := by
  classical
  unfold RealJoint
  rw [he]
  refine ⟨Finset.singleton_nonempty e, ?_⟩
  cases e
  · exact ⟨.negX, .posY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .posY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .negY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .posY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .posY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .posY, by simp, by simp, by decide⟩

/-- An oriented common rectangle, with positive lengths in both tangents. -/
theorem faceContact_of_boxes {p q : Plate} {b c : Box} (hb : b ∈ p.boxes)
    (hc : c ∈ q.boxes) (a : Axis) (heq : b.hi a = c.lo a)
    (hov : ∀ i, i ≠ a → max (b.lo i) (c.lo i) < min (b.hi i) (c.hi i)) :
    FaceContact p q := by
  let f : FacePatch a := {
    box := {
      lo := fun i => if i = a then b.hi a else max (b.lo i) (c.lo i)
      hi := fun i => if i = a then b.hi a else min (b.hi i) (c.hi i)
      ordered := by
        intro i
        split_ifs with hi
        · exact le_rfl
        · exact (hov i hi).le }
    flat := by simp
    positive := by intro i hi; simpa [hi] using hov i hi }
  refine ⟨a, f, ?_⟩
  intro x hx
  have hx' : ∀ i, (if i = a then b.hi a else max (b.lo i) (c.lo i)) ≤ x i ∧
      x i ≤ (if i = a then b.hi a else min (b.hi i) (c.hi i)) := hx
  constructor
  · refine ⟨b, hb, ?_⟩
    intro i
    by_cases hi : i = a
    · subst i
      have hi := hx' a
      simp only [ite_true] at hi
      exact ⟨le_trans (b.ordered a) hi.1, hi.2⟩
    · have hh := hx' i
      simp only [if_neg hi] at hh
      exact ⟨le_trans (le_max_left _ _) hh.1, le_trans hh.2 (min_le_left _ _)⟩
  · refine ⟨c, hc, ?_⟩
    intro i
    by_cases hi : i = a
    · subst i
      have hi := hx' a
      simp only [ite_true, heq] at hi
      exact ⟨hi.1, le_trans hi.2 (c.ordered a)⟩
    · have hh := hx' i
      simp only [if_neg hi] at hh
      exact ⟨le_trans (le_max_right _ _) hh.1, le_trans hh.2 (min_le_right _ _)⟩

/-- A coordinate brick with arbitrary origin and positive scale. -/
def brick (o : Point) (h : ℝ) (hh : 0 < h)
    (xl xu yl yu zl zu : ℝ) (hx : xl ≤ xu) (hy : yl ≤ yu) (hz : zl ≤ zu) : Box where
  lo := o + h • xyz xl yl zl
  hi := o + h • xyz xu yu zu
  ordered := by
    intro a
    cases a <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, xyz] <;>
      nlinarith

/-- Closed T, canonical free direction +x, sender normal z, receiver normal x.
This active core is also the XY and YZ ordinary bridge wedge core. -/
def tSender (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 1 8 (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num)]

def tReceiver (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 1 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 (-2) 2 (-2) (-1) (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 (-2) 2 1 2 (by norm_num) (by norm_num) (by norm_num)]


/- -/
structure RayCore (bs cs : List Box) (e : Dir) (h : ℝ) : Prop where
  escape : ∀ t : ℝ, 0 ≤ t → ¬ Hits bs cs (e.displacement t)
  blocked : ∀ d : Dir, d ≠ e → ∀ t : ℝ, 0 < t → t < h →
    Hits bs cs (d.displacement t)

theorem RayCore.initial {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : RayCore bs cs e h) : ¬ Hits bs cs 0 := by
  simpa using H.escape 0 le_rfl

theorem hits_mono {bs cs bs' cs' : List Box} {u : Point}
    (hb : ∀ b ∈ bs, b ∈ bs') (hc : ∀ c ∈ cs, c ∈ cs')
    (H : Hits bs cs u) : Hits bs' cs' u := by
  obtain ⟨b, hb', c, hc', x, hx, hy⟩ := H
  exact ⟨b, hb b hb', c, hc c hc', x, hx, hy⟩

/-- Local blockers survive adding material; the complete-plate free window is
a separate, visible hypothesis. -/
theorem RayCore.full_mask {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : RayCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : ∀ b ∈ bs, b ∈ p.boxes) (hq : ∀ c ∈ cs, c ∈ q.boxes)
    (hsafe : ∀ t, 0 < t → t < h → ¬ Collision p q (e.displacement t)) :
    F p q = {e} := by
  apply F_singleton_of_window p q e h hh hsafe
  intro d hd t ht hth
  exact hits_mono hp hq (H.blocked d hd t ht hth)

theorem RayCore.exact_mask {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : RayCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : p.boxes = bs) (hq : q.boxes = cs) : F p q = {e} := by
  apply H.full_mask hh p q (by simpa [hp]) (by simpa [hq])
  intro t ht _
  change ¬ Hits p.boxes q.boxes (e.displacement t)
  rw [hp, hq]
  exact H.escape t ht.le

def negativeTSender (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-8) (-1) (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)]

def halfLapSender (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-1) 1 10 11 (-3) 3 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 1 11 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 0 11 (-2) (-1) (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 0 11 1 2 (by norm_num) (by norm_num) (by norm_num)]

def halfLapReceiver (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-5) 3 0 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-2) (-1) 0 11 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 1 2 0 11 (-1) 1 (by norm_num) (by norm_num) (by norm_num)]

def slotSender (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-3) 6 21 22 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-2) (-1) 20 23 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 1 2 20 23 (-1) 1 (by norm_num) (by norm_num) (by norm_num)]

def slotReceiver (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-1) 1 20 23 (-2) (-1) (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 22 23 (-1) 0 (by norm_num) (by norm_num) (by norm_num)]

def rootWedge (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-1) 1 30 32 1 3 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 1 8 21 33 1 3 (by norm_num) (by norm_num) (by norm_num)]

def rootHost (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh (-1) 1 20 23 (-2) (-1) (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 22 23 (-1) 0 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 22 30 (-2) (-1) (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 29 30 (-2) 4 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 32 33 0 4 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 29 33 0 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh (-1) 1 29 33 3 4 (by norm_num) (by norm_num) (by norm_num)]

def uWedge (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh 10 11 (-1) 1 (-3) 3 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 1 11 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 0 11 (-1) 1 (-2) (-1) (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 0 11 (-1) 1 1 2 (by norm_num) (by norm_num) (by norm_num)]

def uHost (o : Point) (h : ℝ) (hh : 0 < h) : List Box :=
  [brick o h hh 0 1 (-40) 3 (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 0 9 (-2) (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num),
   brick o h hh 0 9 1 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num)]

theorem tSender_tReceiver_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (tSender o h hh) (tReceiver o h hh) .posX h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [tSender, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [tReceiver, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 1 8 (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender],
        brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender],
        brick o h hh (-1) 1 1 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender],
        brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender],
        brick o h hh (-1) 1 (-2) 2 1 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [tSender],
        brick o h hh (-1) 1 (-2) 2 (-2) (-1) (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem tSender_tReceiver_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = tSender o h hh)
    (hq : q.boxes = tReceiver o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh (-1) 1 1 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, tSender]) (by simp [hq, tReceiver]) .y
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem negativeTSender_tReceiver_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (negativeTSender o h hh) (tReceiver o h hh) .negX h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [negativeTSender, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [tReceiver, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-8) (-1) (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender],
        brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender],
        brick o h hh (-1) 1 1 2 (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender],
        brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender],
        brick o h hh (-1) 1 (-2) 2 1 2 (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [negativeTSender],
        brick o h hh (-1) 1 (-2) 2 (-2) (-1) (by norm_num) (by norm_num) (by norm_num), by simp [tReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem negativeTSender_tReceiver_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = negativeTSender o h hh)
    (hq : q.boxes = tReceiver o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh (-8) (-1) (-2) 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh (-1) 1 (-2) (-1) (-2) 2 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, negativeTSender]) (by simp [hq, tReceiver]) .x
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem halfLapSender_halfLapReceiver_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (halfLapSender o h hh) (halfLapReceiver o h hh) .posY h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [halfLapSender, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    all_goals
      simp only [halfLapReceiver, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 10 11 (-3) 3 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapSender],
        brick o h hh 1 2 0 11 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 10 11 (-3) 3 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapSender],
        brick o h hh (-2) (-1) 0 11 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 1 11 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapSender],
        brick o h hh (-5) 3 0 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 0 11 (-2) (-1) (by norm_num) (by norm_num) (by norm_num), by simp [halfLapSender],
        brick o h hh (-5) 3 0 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 0 11 1 2 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapSender],
        brick o h hh (-5) 3 0 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [halfLapReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem halfLapSender_halfLapReceiver_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = halfLapSender o h hh)
    (hq : q.boxes = halfLapReceiver o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh (-1) 1 10 11 (-3) 3 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh 1 2 0 11 (-1) 1 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, halfLapSender]) (by simp [hq, halfLapReceiver]) .x
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem slotSender_slotReceiver_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (slotSender o h hh) (slotReceiver o h hh) .posZ h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [slotSender, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [slotReceiver, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-2) (-1) 20 23 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num), by simp [slotReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 1 2 20 23 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num), by simp [slotReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-3) 6 21 22 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 22 23 (-1) 0 (by norm_num) (by norm_num) (by norm_num), by simp [slotReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-3) 6 21 22 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num), by simp [slotReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-3) 6 21 22 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 20 23 (-2) (-1) (by norm_num) (by norm_num) (by norm_num), by simp [slotReceiver], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem slotSender_slotReceiver_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = slotSender o h hh)
    (hq : q.boxes = slotReceiver o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh (-2) (-1) 20 23 (-1) 1 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, slotSender]) (by simp [hq, slotReceiver]) .x
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem slotSender_rootHost_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (slotSender o h hh) (rootHost o h hh) .posZ h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [slotSender, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      simp only [rootHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-2) (-1) 20 23 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 1 2 20 23 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-3) 6 21 22 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 22 23 (-1) 0 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-3) 6 21 22 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-3) 6 21 22 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [slotSender],
        brick o h hh (-1) 1 20 23 (-2) (-1) (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem slotSender_rootHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = slotSender o h hh)
    (hq : q.boxes = rootHost o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh (-2) (-1) 20 23 (-1) 1 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh (-1) 1 20 21 (-1) 0 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, slotSender]) (by simp [hq, rootHost]) .x
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem rootWedge_rootHost_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (rootWedge o h hh) (rootHost o h hh) .posX h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [rootWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      simp only [rootHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 1 8 21 33 1 3 (by norm_num) (by norm_num) (by norm_num), by simp [rootWedge],
        brick o h hh (-1) 1 29 30 (-2) 4 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 30 32 1 3 (by norm_num) (by norm_num) (by norm_num), by simp [rootWedge],
        brick o h hh (-1) 1 32 33 0 4 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 30 32 1 3 (by norm_num) (by norm_num) (by norm_num), by simp [rootWedge],
        brick o h hh (-1) 1 29 30 (-2) 4 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 30 32 1 3 (by norm_num) (by norm_num) (by norm_num), by simp [rootWedge],
        brick o h hh (-1) 1 29 33 3 4 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh (-1) 1 30 32 1 3 (by norm_num) (by norm_num) (by norm_num), by simp [rootWedge],
        brick o h hh (-1) 1 29 33 0 1 (by norm_num) (by norm_num) (by norm_num), by simp [rootHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem rootWedge_rootHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = rootWedge o h hh)
    (hq : q.boxes = rootHost o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh (-1) 1 30 32 1 3 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh (-1) 1 32 33 0 4 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, rootWedge]) (by simp [hq, rootHost]) .y
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith

theorem uWedge_uHost_rays (o : Point) (h : ℝ) (hh : 0 < h) :
    RayCore (uWedge o h hh) (uHost o h hh) .posX h := by
  constructor
  · intro t ht
    rw [hits_iff]
    rintro ⟨b, hb, c, hc, hv⟩
    simp only [uWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    all_goals
      simp only [uHost, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
    all_goals
      have hx := hv Axis.x
      have hy := hv Axis.y
      have hz := hv Axis.z
      simp only [max_lt_iff, lt_min_iff] at hx hy hz <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hx <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hy <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] at hz <;>
        linarith
  · intro d hd t ht hth
    cases d
    · exact False.elim (hd rfl)
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 1 11 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [uWedge],
        brick o h hh 0 1 (-40) 3 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [uHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 1 11 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [uWedge],
        brick o h hh 0 9 1 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [uHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 1 11 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [uWedge],
        brick o h hh 0 9 (-2) (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [uHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 0 11 (-1) 1 (-2) (-1) (by norm_num) (by norm_num) (by norm_num), by simp [uWedge],
        brick o h hh 0 1 (-40) 3 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [uHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith
    · apply (hits_iff _ _ _).mpr
      refine ⟨brick o h hh 0 11 (-1) 1 1 2 (by norm_num) (by norm_num) (by norm_num), by simp [uWedge],
        brick o h hh 0 1 (-40) 3 (-1) 1 (by norm_num) (by norm_num) (by norm_num), by simp [uHost], ?_⟩
      intro a
      cases a <;> simp only [max_lt_iff, lt_min_iff] <;>
        norm_num [brick, xyz, Dir.displacement, Dir.vec, Dir.axis, Dir.sign,
            max_lt_iff, lt_min_iff] <;> (repeat' constructor) <;> linarith

theorem uWedge_uHost_face (o : Point) (h : ℝ) (hh : 0 < h)
    (p q : Plate) (hp : p.boxes = uWedge o h hh)
    (hq : q.boxes = uHost o h hh) : FaceContact p q := by
  apply faceContact_of_boxes
    (b := brick o h hh 1 11 (-1) 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num)) (c := brick o h hh 0 9 1 2 (-1) 1 (by norm_num) (by norm_num) (by norm_num))
    (by simp [hp, uWedge]) (by simp [hq, uHost]) .y
  · dsimp [brick, xyz] <;> ring
  · intro a ha
    cases a <;> try { exact False.elim (ha rfl) }
    all_goals
      simp only [max_lt_iff, lt_min_iff] <;> norm_num [brick, xyz] <;>
        (repeat' constructor) <;> linarith


/-- The midpoint supplies a relative-interior point of every positive face. -/
theorem face_midpoint_mem {a : Axis} (f : FacePatch a) :
    (fun i => (f.box.lo i + f.box.hi i) / 2) ∈ f.relInterior := by
  constructor
  · change (f.box.lo a + f.box.hi a) / 2 = f.box.lo a
    linarith [f.flat]
  · intro i hi
    have hp := f.positive i hi
    constructor <;> linarith

theorem face_midpoint_closed {a : Axis} (f : FacePatch a) :
    (fun i => (f.box.lo i + f.box.hi i) / 2) ∈ f.box.closed := by
  intro i
  have hi := f.box.ordered i
  constructor <;> linarith

/-- For an axis-monotone finite nose, the ACTUAL closed Side cannot occur
before the nose plane. This uses the outward-face definition, including its
closed patch boundary; no silhouette approximation is substituted. -/
theorem frontRegion_lower (p : Plate) (d : Dir) (c : ℝ) (hsign : d.sign = 1)
    (hmono : ∀ x ∈ p.solid, ∀ t : ℝ, 0 ≤ t → x d.axis + t ≤ c →
      x + d.displacement t ∈ p.solid) :
    ∀ x ∈ FrontRegion p d, c ≤ x d.axis := by
  rintro x ⟨z, ⟨f, hf, hzf⟩, t, ht, rfl⟩
  have hc : c ≤ f.box.lo d.axis := by
    by_contra hn
    have hlt : f.box.lo d.axis < c := lt_of_not_ge hn
    let y : Point := fun i => (f.box.lo i + f.box.hi i) / 2
    have hyi : y ∈ f.relInterior := face_midpoint_mem f
    have hyc : y ∈ f.box.closed := face_midpoint_closed f
    have hya : y d.axis = f.box.lo d.axis := hyi.1
    obtain ⟨ε, hε, hout⟩ := hf.2 y hyi
    let s := min ε (c - f.box.lo d.axis) / 2
    have hs : 0 < s := by
      dsimp [s]
      exact div_pos (lt_min hε (sub_pos.mpr hlt)) (by norm_num)
    have hsε : s < ε := by
      dsimp [s]
      have := min_le_left ε (c - f.box.lo d.axis)
      linarith
    have hsc : y d.axis + s ≤ c := by
      rw [hya]
      dsimp [s]
      have := min_le_right ε (c - f.box.lo d.axis)
      linarith
    exact (hout s hs hsε).2 (hmono y (hf.1 hyc) s hs.le hsc)
  have hz := hzf d.axis
  have hza : z d.axis = f.box.lo d.axis := by
    rw [← f.flat] at hz
    exact le_antisymm hz.2 hz.1
  change c ≤ z d.axis + d.displacement t d.axis
  simp [Dir.displacement, Dir.vec, hsign] <;> linarith

theorem frontRegion_disjoint_of_upper (p q : Plate) (d : Dir) (c : ℝ)
    (hsign : d.sign = 1)
    (hmono : ∀ x ∈ p.solid, ∀ t : ℝ, 0 ≤ t → x d.axis + t ≤ c →
      x + d.displacement t ∈ p.solid)
    (hq : ∀ x ∈ q.solid, x d.axis < c) :
    Disjoint (FrontRegion p d) q.solid := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact (not_lt_of_ge (frontRegion_lower p d c hsign hmono x hx)) (hq x hy)


#print axioms tSender_tReceiver_rays
#print axioms rootWedge_rootHost_rays
#print axioms frontRegion_lower




end Gadgets
end Conj1

