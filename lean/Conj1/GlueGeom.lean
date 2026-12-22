import Mathlib
import Conj1.Model
import Conj1.LockComb
import Conj1.Graph

/- -/

namespace Conj1
namespace GlueGeom

/-- A coordinate separating two open boxes after moving the first one.
Equality is allowed: boundary sliding does not constitute collision. -/
def BoxClear (a b : Box) (u : Point) : Prop :=
  ∃ i : Axis, a.hi i + u i ≤ b.lo i ∨ b.hi i ≤ a.lo i + u i

/-- Strict separation is needed to exclude even point/edge touching. -/
def ClosedBoxClear (a b : Box) : Prop :=
  ∃ i : Axis, a.hi i < b.lo i ∨ b.hi i < a.lo i

def PlateClear (p q : Plate) (u : Point) : Prop :=
  ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, BoxClear a b u

theorem not_collision_of_clear {p q : Plate} {u : Point}
    (h : PlateClear p q u) : ¬ Collision p q u := by
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  obtain ⟨i, hi | hi⟩ := h a ha b hb
  · have hx' := ((Box.mem_open_translate a u x).mp hx) i
    change a.lo i < x i - u i ∧ x i - u i < a.hi i at hx'
    have hy' := hy i
    linarith [hx'.2, hy'.1]
  · have hx' := ((Box.mem_open_translate a u x).mp hx) i
    change a.lo i < x i - u i ∧ x i - u i < a.hi i at hx'
    have hy' := hy i
    linarith [hx'.1, hy'.2]

theorem not_touching_of_closed_clear {p q : Plate}
    (h : ∀ a ∈ p.boxes, ∀ b ∈ q.boxes, ClosedBoxClear a b) :
    ¬ Touching p q := by
  rintro ⟨x, ⟨a, ha, hx⟩, ⟨b, hb, hy⟩⟩
  obtain ⟨i, hi | hi⟩ := h a ha b hb
  · have hx' := hx i
    have hy' := hy i
    linarith [hx'.2, hy'.1]
  · have hx' := hx i
    have hy' := hy i
    linarith [hx'.1, hy'.2]

theorem touching_of_faceContact {p q : Plate} (h : FaceContact p q) :
    Touching p q := by
  obtain ⟨i, f, hf⟩ := h
  have hlo : f.box.lo ∈ f.box.closed := by
    intro a
    exact ⟨le_rfl, f.box.ordered a⟩
  exact ⟨f.box.lo, (hf hlo).1, (hf hlo).2⟩

theorem contacts_exact {V : Type*} (G : SimpleGraph V) (plate : V → Plate)
    (hedge : ∀ u v, G.Adj u v → FaceContact (plate u) (plate v))
    (hnonedge : ∀ u v, u ≠ v → ¬ G.Adj u v →
      ∀ a ∈ (plate u).boxes, ∀ b ∈ (plate v).boxes, ClosedBoxClear a b) :
    ∀ u v, u ≠ v → (G.Adj u v ↔ FaceContact (plate u) (plate v)) := by
  intro u v hne
  constructor
  · exact hedge u v
  · intro hf
    by_contra hn
    exact not_touching_of_closed_clear (hnonedge u v hne hn)
      (touching_of_faceContact hf)

/-- Every singleton six-ray mask satisfies the binding two-axis joint rule. -/
theorem realJoint_of_singleton {p q : Plate} {d : Dir} (h : F p q = {d}) :
    RealJoint p q := by
  unfold RealJoint
  rw [h]
  refine ⟨Finset.singleton_nonempty d, ?_⟩
  cases d
  · exact ⟨.negX, .posY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .posY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .negY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .posY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .posY, by simp, by simp, by decide⟩
  · exact ⟨.posX, .posY, by simp, by simp, by decide⟩

/-- Interval obligations for every finite segment, with cumulative displacement. -/
def SegmentsSafe (Q : Point → Prop) : Point → List AxisSegment → Prop
  | _, [] => True
  | base, s :: ss =>
      (∀ t : ℝ, 0 ≤ t → t ≤ s.length → Q (base + s.direction.displacement t)) ∧
      SegmentsSafe Q (base + s.offset) ss

theorem prefix_safe {Q : Point → Prop} (ss : List AxisSegment) (base : Point)
    (hbase : Q base) (h : SegmentsSafe Q base ss) :
    ∀ u ∈ prefixTrace ss, Q (base + u) := by
  induction ss generalizing base with
  | nil =>
      intro u hu
      have hu' : u = 0 := by simpa [prefixTrace] using hu
      simpa [hu'] using hbase
  | cons s ss ih =>
      intro u hu
      rcases hu with hu | hu
      · obtain ⟨t, ht, hlen, rfl⟩ := hu
        exact h.1 t ht hlen
      · have hend : Q (base + s.offset) :=
          h.1 s.length s.length_pos.le le_rfl
        have hh := ih (base + s.offset) hend h.2 (u - s.offset) hu
        have he : base + s.offset + (u - s.offset) = base + u := by abel
        rw [he] at hh
        exact hh

theorem path_safe {Q : Point → Prop} (γ : AxisPath)
    (hzero : Q 0) (hsegments : SegmentsSafe Q 0 γ.segments)
    (htail : ∀ t : ℝ, 0 ≤ t →
      Q (prefixEnd γ.segments + γ.finalDirection.displacement t)) :
    ∀ u ∈ γ.trace, Q u := by
  intro u hu
  rcases hu with hu | hu
  · simpa using prefix_safe γ.segments 0 hzero hsegments u hu
  · obtain ⟨t, ht, rfl⟩ := hu
    exact htail t ht

/- -/
structure MotionCertificate (p q : Plate) (γ : AxisPath) : Prop where
  initial : PlateClear p q 0
  segments : SegmentsSafe (PlateClear p q) 0 γ.segments
  tail : ∀ t : ℝ, 0 ≤ t →
    PlateClear p q (prefixEnd γ.segments + γ.finalDirection.displacement t)

theorem MotionCertificate.collision_free {p q : Plate} {γ : AxisPath}
    (h : MotionCertificate p q γ) :
    ∀ u ∈ γ.trace, ¬ Collision p q u := by
  intro u hu
  exact not_collision_of_clear
    (path_safe γ h.initial h.segments h.tail u hu)

/-- The five paths in FINAL_THEOREM §6, with strictly positive finite lengths. -/
def xPath (h : ℝ) (hh : 0 < h) : AxisPath where
  segments := [⟨.posY, 12 * h, by positivity⟩]
  finalDirection := .posX

def yPath (Δ : ℝ) (hΔ : 0 < Δ) : AxisPath where
  segments := [⟨.negX, Δ, hΔ⟩]
  finalDirection := .posY

def rootYPath : AxisPath where
  segments := []
  finalDirection := .posY

def zPath (h Δ Θ : ℝ) (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) : AxisPath where
  segments := [⟨.negX, Δ, hΔ⟩, ⟨.posZ, 5 * h, by positivity⟩, ⟨.negY, Θ, hΘ⟩]
  finalDirection := .posZ

def rootZPath (h Δ Θ : ℝ) (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) : AxisPath where
  segments := [⟨.posZ, 5 * h, by positivity⟩, ⟨.negX, Δ, hΔ⟩, ⟨.negY, Θ, hΘ⟩]
  finalDirection := .posZ

def rayPath (d : Dir) : AxisPath where
  segments := []
  finalDirection := d

@[simp] theorem mem_rayPath_trace (d : Dir) (u : Point) :
    u ∈ (rayPath d).trace ↔ ∃ t : ℝ, 0 ≤ t ∧ u = d.displacement t := by
  constructor
  · intro hu
    rcases hu with hu | hu
    · have hu' : u = 0 := by simpa [rayPath, prefixTrace] using hu
      exact ⟨0, le_rfl, by simp [hu']⟩
    · simpa [rayPath, prefixEnd] using hu
  · rintro ⟨t, ht, rfl⟩
    exact Or.inr ⟨t, ht, by simp [rayPath, prefixEnd]⟩

section Schedules

variable {P : Type*} [DecidableEq P]

/-- Later plates are compared as final, unchanged solids. -/
def SafeSchedule (plate : P → Plate) (path : P → AxisPath) : List P → Prop
  | [] => True
  | p :: rest =>
      (∀ q ∈ rest, ∀ u ∈ (path p).trace, ¬ Collision (plate p) (plate q) u) ∧
      SafeSchedule plate path rest

/-- A sequential whole-part extraction is a valid two-handed recursion.
The empty list is deliberately excluded, as in Model.Separable. -/
theorem separable_of_safeSchedule (plate : P → Plate) (path : P → AxisPath)
    (order : List P) (hnodup : order.Nodup) (hne : order ≠ [])
    (hsafe : SafeSchedule plate path order) : Separable plate order.toFinset := by
  induction order with
  | nil => exact (hne rfl).elim
  | cons p rest ih =>
      rcases List.nodup_cons.mp hnodup with ⟨hp, hrest⟩
      by_cases hempty : rest = []
      · subst rest
        simpa using Separable.singleton (plates := plate) p
      · have hsep := ih hrest hempty hsafe.2
        have hrestne : rest.toFinset.Nonempty := by
          cases rest with
          | nil => exact (hempty rfl).elim
          | cons q qs => exact ⟨q, by simp⟩
        apply Separable.split (S := {p}) (T := rest.toFinset)
        · exact Finset.singleton_nonempty p
        · exact hrestne
        · simpa using hp
        · simp
        · refine ⟨path p, ?_⟩
          intro a ha b hb u hu
          have hap : a = p := by simpa using ha
          subst a
          exact hsafe.1 b (by simpa using hb) u hu
        · exact Separable.singleton p
        · exact hsep

theorem safeSchedule_of_certificates (plate : P → Plate) (path : P → AxisPath)
    (order : List P)
    (h : order.Pairwise (fun p q => MotionCertificate (plate p) (plate q) (path p))) :
    SafeSchedule plate path order := by
  induction order with
  | nil => trivial
  | cons p rest ih =>
      rcases List.pairwise_cons.mp h with ⟨hp, hr⟩
      exact ⟨fun q hq => (hp q hq).collision_free, ih hr⟩

theorem separable_univ_of_schedule [Fintype P]
    (plate : P → Plate) (path : P → AxisPath) (order : List P)
    (hnodup : order.Nodup) (hne : order ≠ []) (hcomplete : ∀ p, p ∈ order)
    (hsafe : SafeSchedule plate path order) : Separable plate Finset.univ := by
  have he : order.toFinset = Finset.univ := by
    ext p
    simp [hcomplete p]
  rw [← he]
  exact separable_of_safeSchedule plate path order hnodup hne hsafe

end Schedules

/-- Local adapter; LockComb retains its independently compiled ray type. -/
def rayToDir : LockComb.Ray → Dir
  | .px => .posX | .nx => .negX | .py => .posY
  | .ny => .negY | .pz => .posZ | .nz => .negZ

def dirToRay : Dir → LockComb.Ray
  | .posX => .px | .negX => .nx | .posY => .py
  | .negY => .ny | .posZ => .pz | .negZ => .nz

@[simp] theorem rayToDir_dirToRay (d : Dir) : rayToDir (dirToRay d) = d := by
  cases d <;> rfl

@[simp] theorem dirToRay_rayToDir (d : LockComb.Ray) : dirToRay (rayToDir d) = d := by
  cases d <;> rfl

@[simp] theorem rayToDir_neg (d : LockComb.Ray) : rayToDir (-d) = -rayToDir d := by
  cases d <;> rfl

noncomputable def actualMasks {P : Type*} (plate : P → Plate) : LockComb.Masks P :=
  fun p q => Finset.univ.filter (fun d => rayToDir d ∈ F (plate p) (plate q))

@[simp] theorem mem_actualMasks {P : Type*} (plate : P → Plate) (p q : P)
    (d : LockComb.Ray) :
    d ∈ actualMasks plate p q ↔ rayToDir d ∈ F (plate p) (plate q) := by
  classical
  simp [actualMasks]

theorem actualMasks_antisymmetric {P : Type*} (plate : P → Plate) :
    LockComb.AntisymmetricMasks (actualMasks plate) := by
  intro p q
  ext d
  rw [LockComb.mem_negateMask, mem_actualMasks, mem_actualMasks, rayToDir_neg]
  exact mem_F_reverse (plate q) (plate p) (rayToDir d)

/-- Translate the established abstract lock theorem, without redoing its proof. -/
theorem localLock_of_lockComb {P : Type*} [Fintype P] [DecidableEq P]
    (plate : P → Plate) (K : Finset P)
    (h : LockComb.LocalLock (actualMasks plate) (K : Set P)) :
    Conj1.LocalLock plate K := by
  intro S _ _ hs ht d hfree
  have hs' : ¬ (S : Set P) ⊆ (K : Set P) := by
    intro hh
    exact hs (fun p hp => hh hp)
  have ht' : ¬ (S : Set P)ᶜ ⊆ (K : Set P) := by
    intro hh
    apply ht
    intro p hp
    exact hh (Finset.mem_sdiff.mp hp).2
  obtain ⟨a, b, ha, hb, hab⟩ := h (S : Set P) hs' ht' (dirToRay d)
  change b ∉ S at hb
  apply hab
  apply (mem_actualMasks plate a b (dirToRay d)).mpr
  simpa using hfree a ha b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)

#print axioms separable_of_safeSchedule
#print axioms localLock_of_lockComb

end GlueGeom
end Conj1
