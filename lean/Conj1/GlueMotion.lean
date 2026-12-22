import Mathlib
import Conj1.Model
import Conj1.GlueGeom
import Conj1.GlueGeomBounds

/- -/

namespace Conj1
namespace GlueMotion

open GlueGeom

/-- One separating coordinate works at both ends of a straight segment. -/
def EndpointClear (a b : Box) (u v : Point) : Prop :=
  ∃ i : Axis,
    (a.hi i + u i ≤ b.lo i ∧ a.hi i + v i ≤ b.lo i) ∨
    (b.hi i ≤ a.lo i + u i ∧ b.hi i ≤ a.lo i + v i)

/-- The separating gap cannot decrease on the indicated infinite ray. -/
def RayClear (a b : Box) (u : Point) (d : Dir) : Prop :=
  ∃ i : Axis,
    (a.hi i + u i ≤ b.lo i ∧ d.vec i ≤ 0) ∨
    (b.hi i ≤ a.lo i + u i ∧ 0 ≤ d.vec i)

def ListsClear (A B : List Box) (u : Point) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, BoxClear a b u

def SegmentTest (A B : List Box) (u v : Point) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, EndpointClear a b u v

def RayTest (A B : List Box) (u : Point) (d : Dir) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, RayClear a b u d

theorem EndpointClear.start {a b : Box} {u v : Point}
    (h : EndpointClear a b u v) : BoxClear a b u := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl hi.1⟩
  · exact ⟨i, Or.inr hi.1⟩

/-- No sampling: interpolation covers every real time in the closed segment. -/
theorem EndpointClear.segment {a b : Box} {u : Point} {d : Dir} {l t : ℝ}
    (h : EndpointClear a b u (u + d.displacement l))
    (ht : 0 ≤ t) (htl : t ≤ l) : BoxClear a b (u + d.displacement t) := by
  obtain ⟨i, hi⟩ := h
  have hbetween : min (0 : ℝ) (l * d.vec i) ≤ t * d.vec i ∧
      t * d.vec i ≤ max (0 : ℝ) (l * d.vec i) := by
    rcases le_total 0 (d.vec i) with hv | hv
    · have h0 := mul_nonneg ht hv
      have h1 := mul_le_mul_of_nonneg_right htl hv
      exact ⟨le_trans (min_le_left _ _) h0, le_trans h1 (le_max_right _ _)⟩
    · have h0 := mul_nonpos_of_nonneg_of_nonpos ht hv
      have h1 := mul_le_mul_of_nonpos_right htl hv
      exact ⟨le_trans (min_le_right _ _) h1, le_trans h0 (le_max_left _ _)⟩
  refine ⟨i, ?_⟩
  simp only [Pi.add_apply, Dir.displacement, Pi.smul_apply, smul_eq_mul] at hi ⊢
  rcases hi with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    have hmax : max (0 : ℝ) (l * d.vec i) ≤ b.lo i - a.hi i - u i :=
      max_le (by linarith) (by linarith)
    linarith [hbetween.2]
  · right
    have hmin : b.hi i - a.lo i - u i ≤ min (0 : ℝ) (l * d.vec i) :=
      le_min (by linarith) (by linarith)
    linarith [hbetween.1]

/-- The entire unbounded ray, including its starting point. -/
theorem RayClear.ray {a b : Box} {u : Point} {d : Dir} {t : ℝ}
    (h : RayClear a b u d) (ht : 0 ≤ t) : BoxClear a b (u + d.displacement t) := by
  obtain ⟨i, hi | hi⟩ := h
  · refine ⟨i, Or.inl ?_⟩
    have hm := mul_nonpos_of_nonneg_of_nonpos ht hi.2
    simp only [Pi.add_apply, Dir.displacement, Pi.smul_apply, smul_eq_mul]
    linarith [hi.1]
  · refine ⟨i, Or.inr ?_⟩
    have hm := mul_nonneg ht hi.2
    simp only [Pi.add_apply, Dir.displacement, Pi.smul_apply, smul_eq_mul]
    linarith [hi.1]

def EndpointSegments (A B : List Box) : Point → List AxisSegment → Prop
  | _, [] => True
  | base, s :: ss => SegmentTest A B base (base + s.offset) ∧
      EndpointSegments A B (base + s.offset) ss

/-- A finite list of inequalities: two endpoints per segment, one ray test. -/
def FiniteChecks (A B : List Box) (γ : AxisPath) : Prop :=
  EndpointSegments A B 0 γ.segments ∧
    RayTest A B (prefixEnd γ.segments) γ.finalDirection

theorem endpointSegments_safe {A B : List Box} (ss : List AxisSegment) (base : Point)
    (h : EndpointSegments A B base ss) : SegmentsSafe (ListsClear A B) base ss := by
  induction ss generalizing base with
  | nil => trivial
  | cons s ss ih =>
      refine ⟨?_, ih _ h.2⟩
      intro t ht htl a ha b hb
      exact (h.1 a ha b hb).segment ht htl

theorem finiteChecks_certificate {p q : Plate} {γ : AxisPath}
    (h : FiniteChecks p.boxes q.boxes γ) : MotionCertificate p q γ := by
  refine ⟨?_, endpointSegments_safe _ _ h.1, ?_⟩
  · cases hs : γ.segments with
    | nil =>
        intro a ha b hb
        have hr := (h.2 a ha b hb).ray (t := 0) le_rfl
        simpa [hs, prefixEnd] using hr
    | cons s ss =>
        have he : EndpointSegments p.boxes q.boxes 0 (s :: ss) := by
          simpa [hs] using h.1
        intro a ha b hb
        exact (he.1 a ha b hb).start
  · intro t ht a ha b hb
    exact (h.2 a ha b hb).ray ht

/-- Adapt directly to U's actual whole-Plate interface. -/
theorem finiteChecks_collision_free {p q : Plate} {γ : AxisPath}
    (h : FiniteChecks p.boxes q.boxes γ) :
    ∀ u ∈ γ.trace, ¬ Collision p q u :=
  (finiteChecks_certificate h).collision_free

/-- Explicit coordinates for the five path tables. -/
def xyz (x y z : ℝ) : Point
  | .x => x
  | .y => y
  | .z => z

@[simp] theorem xyz_zero : xyz 0 0 0 = 0 := by funext i; cases i <;> rfl
@[simp] theorem xyz_add (x y z x' y' z' : ℝ) :
    xyz x y z + xyz x' y' z' = xyz (x + x') (y + y') (z + z') := by
  funext i; cases i <;> rfl

@[simp] theorem displacement_posX (t : ℝ) : Dir.posX.displacement t = xyz t 0 0 := by
  funext i; cases i <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, xyz]
@[simp] theorem displacement_negX (t : ℝ) : Dir.negX.displacement t = xyz (-t) 0 0 := by
  funext i; cases i <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, xyz]
@[simp] theorem displacement_posY (t : ℝ) : Dir.posY.displacement t = xyz 0 t 0 := by
  funext i; cases i <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, xyz]
@[simp] theorem displacement_negY (t : ℝ) : Dir.negY.displacement t = xyz 0 (-t) 0 := by
  funext i; cases i <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, xyz]
@[simp] theorem displacement_posZ (t : ℝ) : Dir.posZ.displacement t = xyz 0 0 t := by
  funext i; cases i <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, xyz]

/-- These tables retain all old frames, low gates, far trees and bridge returns
because A and B are the final material lists; no adjacency filter is used. -/
def XTable (A B : List Box) (h : ℝ) : Prop :=
  SegmentTest A B 0 (xyz 0 (12*h) 0) ∧ RayTest A B (xyz 0 (12*h) 0) .posX

def YTable (A B : List Box) (Δ : ℝ) : Prop :=
  SegmentTest A B 0 (xyz (-Δ) 0 0) ∧ RayTest A B (xyz (-Δ) 0 0) .posY

def RootYTable (A B : List Box) : Prop := RayTest A B 0 .posY

def ZTable (A B : List Box) (h Δ Θ : ℝ) : Prop :=
  SegmentTest A B 0 (xyz (-Δ) 0 0) ∧
  SegmentTest A B (xyz (-Δ) 0 0) (xyz (-Δ) 0 (5*h)) ∧
  SegmentTest A B (xyz (-Δ) 0 (5*h)) (xyz (-Δ) (-Θ) (5*h)) ∧
  RayTest A B (xyz (-Δ) (-Θ) (5*h)) .posZ

def RootZTable (A B : List Box) (h Δ Θ : ℝ) : Prop :=
  SegmentTest A B 0 (xyz 0 0 (5*h)) ∧
  SegmentTest A B (xyz 0 0 (5*h)) (xyz (-Δ) 0 (5*h)) ∧
  SegmentTest A B (xyz (-Δ) 0 (5*h)) (xyz (-Δ) (-Θ) (5*h)) ∧
  RayTest A B (xyz (-Δ) (-Θ) (5*h)) .posZ

theorem xTable_checks {A B : List Box} {h : ℝ} (hh : 0 < h)
    (hT : XTable A B h) : FiniteChecks A B (xPath h hh) := by
  simpa [FiniteChecks, EndpointSegments, xPath, prefixEnd, AxisSegment.offset, XTable]
    using hT

theorem yTable_checks {A B : List Box} {Δ : ℝ} (hΔ : 0 < Δ)
    (hT : YTable A B Δ) : FiniteChecks A B (yPath Δ hΔ) := by
  simpa [FiniteChecks, EndpointSegments, yPath, prefixEnd, AxisSegment.offset, YTable]
    using hT

theorem rootYTable_checks {A B : List Box}
    (hT : RootYTable A B) : FiniteChecks A B rootYPath := by
  simpa [FiniteChecks, EndpointSegments, rootYPath, prefixEnd, RootYTable] using hT

theorem zTable_checks {A B : List Box} {h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) (hT : ZTable A B h Δ Θ) :
    FiniteChecks A B (zPath h Δ Θ hh hΔ hΘ) := by
  simpa [FiniteChecks, EndpointSegments, zPath, prefixEnd, AxisSegment.offset,
    ZTable, and_assoc] using hT

theorem rootZTable_checks {A B : List Box} {h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) (hT : RootZTable A B h Δ Θ) :
    FiniteChecks A B (rootZPath h Δ Θ hh hΔ hΘ) := by
  simpa [FiniteChecks, EndpointSegments, rootZPath, prefixEnd, AxisSegment.offset,
    RootZTable, and_assoc] using hT

theorem ray_checks {A B : List Box} {d : Dir} (hT : RayTest A B 0 d) :
    FiniteChecks A B (rayPath d) := by
  simpa [FiniteChecks, EndpointSegments, rayPath, prefixEnd] using hT

#print axioms EndpointClear.segment
#print axioms RayClear.ray
#print axioms finiteChecks_collision_free
#print axioms zTable_checks
#print axioms rootZTable_checks

end GlueMotion
end Conj1
