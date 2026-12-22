import Mathlib
import Conj1.Model
import Conj1.BlockGeomLayout

/- -/

namespace Conj1
namespace BlockGeom

def rectangle (x0 x1 y0 y1 : ℝ) (hx : x0 < x1) (hy : y0 < y1) : Rect where
  lo := ![x0, y0]
  hi := ![x1, y1]
  positive j := by fin_cases j <;> simp <;> assumption

theorem mem_rectangle {x0 x1 y0 y1 : ℝ} {hx : x0 < x1} {hy : y0 < y1}
    {p : PlanePoint} : p ∈ (rectangle x0 x1 y0 y1 hx hy).closed ↔
    x0 ≤ p 0 ∧ p 0 ≤ x1 ∧ y0 ≤ p 1 ∧ p 1 ≤ y1 := by
  constructor
  · intro hp
    exact ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2⟩
  · intro hp j
    fin_cases j
    · exact ⟨hp.1, hp.2.1⟩
    · exact ⟨hp.2.2.1, hp.2.2.2⟩

/-- All parameters are actual coordinates; the strict inequalities merely
ensure nondegenerate rectangles in the Model's Rect type. -/
structure CapEnvelope where
  u : ℝ
  v : ℝ
  width : ℝ
  right : ℝ
  top : ℝ
  width_pos : 0 < width
  right_room : u + width < right
  top_room : v + width < top

def CapEnvelope.rectangles (e : CapEnvelope) : List Rect :=
  [rectangle e.u e.right e.v (e.v + e.width)
      (by linarith [e.width_pos, e.right_room]) (by linarith [e.width_pos]),
   rectangle e.u (e.u + e.width) e.v e.top
      (by linarith [e.width_pos]) (by linarith [e.width_pos, e.top_room])]

def CapEnvelope.carrier (e : CapEnvelope) : Set PlanePoint := profileSet e.rectangles

theorem CapEnvelope.mem_carrier (e : CapEnvelope) (p : PlanePoint) :
    p ∈ e.carrier ↔
      (e.u ≤ p 0 ∧ p 0 ≤ e.right ∧ e.v ≤ p 1 ∧ p 1 ≤ e.v + e.width) ∨
      (e.u ≤ p 0 ∧ p 0 ≤ e.u + e.width ∧ e.v ≤ p 1 ∧ p 1 ≤ e.top) := by
  simp only [CapEnvelope.carrier, profileSet, CapEnvelope.rectangles,
    Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨r, hr | hr, hp⟩ <;> subst r
    · exact Or.inl (mem_rectangle.mp hp)
    · exact Or.inr (mem_rectangle.mp hp)
  · rintro (hp | hp)
    · exact ⟨_, Or.inl rfl, mem_rectangle.mpr hp⟩
    · exact ⟨_, Or.inr rfl, mem_rectangle.mpr hp⟩

theorem CapEnvelope.lower_coordinates {e : CapEnvelope} {p : PlanePoint}
    (hp : p ∈ e.carrier) : e.u ≤ p 0 ∧ e.v ≤ p 1 := by
  rcases (e.mem_carrier p).mp hp with h | h <;> exact ⟨h.1, h.2.2.1⟩

/-- The full L-shaped envelopes are disjoint even for arbitrarily long
arms. No support spacing along the arms is required. -/
theorem CapEnvelope.diagonal_disjoint {e f : CapEnvelope}
    (hx : f.u + f.width < e.u) (hy : f.v + f.width < e.v) :
    Disjoint e.carrier f.carrier := by
  rw [Set.disjoint_left]
  intro p he hf
  obtain ⟨hpx, hpy⟩ := e.lower_coordinates he
  rcases (f.mem_carrier p).mp hf with hf | hf
  · linarith [hf.2.2.2]
  · linarith [hf.2.1]

/-- The exact filled right slice, not only containment in a right band. -/
theorem CapEnvelope.right_slice {e : CapEnvelope} {L : ℝ}
    (hleft : e.u + e.width < L) (p : PlanePoint) :
    (p ∈ e.carrier ∧ L ≤ p 0) ↔
      (L ≤ p 0 ∧ p 0 ≤ e.right ∧ e.v ≤ p 1 ∧ p 1 ≤ e.v + e.width) := by
  constructor
  · rintro ⟨hp, hL⟩
    rcases (e.mem_carrier p).mp hp with hp | hp
    · exact ⟨hL, hp.2⟩
    · linarith [hp.2.1]
  · intro hp
    refine ⟨(e.mem_carrier p).mpr (Or.inl ?_), hp.1⟩
    exact ⟨by linarith [e.width_pos, hp.1], hp.2⟩

/-- Core, every full private row inside J, and every private column inside
the left macro band are contained in the explicit envelope. -/
theorem CapEnvelope.contains_horizontal {e : CapEnvelope} {p : PlanePoint}
    (hx0 : e.u ≤ p 0) (hx1 : p 0 ≤ e.right)
    (hy0 : e.v ≤ p 1) (hy1 : p 1 ≤ e.v + e.width) : p ∈ e.carrier :=
  (e.mem_carrier p).mpr (Or.inl ⟨hx0, hx1, hy0, hy1⟩)

theorem CapEnvelope.contains_vertical {e : CapEnvelope} {p : PlanePoint}
    (hx0 : e.u ≤ p 0) (hx1 : p 0 ≤ e.u + e.width)
    (hy0 : e.v ≤ p 1) (hy1 : p 1 ≤ e.top) : p ∈ e.carrier :=
  (e.mem_carrier p).mpr (Or.inr ⟨hx0, hx1, hy0, hy1⟩)

/-- Coordinate adapter into the expansion theorem's ordinary product plane. -/
def CapEnvelope.fibreSet (e : CapEnvelope) : Set (ℝ × ℝ) :=
  {p | ![p.1, p.2] ∈ e.carrier}

theorem CapEnvelope.mem_fibreSet (e : CapEnvelope) (p : ℝ × ℝ) :
    p ∈ e.fibreSet ↔
      (e.u ≤ p.1 ∧ p.1 ≤ e.right ∧ e.v ≤ p.2 ∧ p.2 ≤ e.v + e.width) ∨
      (e.u ≤ p.1 ∧ p.1 ≤ e.u + e.width ∧ e.v ≤ p.2 ∧ p.2 ≤ e.top) := by
  exact e.mem_carrier ![p.1, p.2]

theorem CapEnvelope.filled_boundary {e : CapEnvelope} {L : ℝ}
    (hleft : e.u + e.width < L) {p : ℝ × ℝ}
    (hp : p ∈ e.fibreSet) (hLp : L ≤ p.1) : (L, p.2) ∈ e.fibreSet := by
  have hr := (e.right_slice hleft ![p.1, p.2]).mp ⟨hp, hLp⟩
  apply (e.mem_fibreSet (L, p.2)).mpr
  left
  exact ⟨by linarith [e.width_pos], le_trans hLp hr.2.1, hr.2.2⟩

/- -/
theorem CapEnvelope.fibre_gap {e f : CapEnvelope} {rho : ℝ} (hrho : 0 ≤ rho)
    (hx : f.u + f.width + rho ≤ e.u) (hy : f.v + f.width < e.v)
    {p q : ℝ × ℝ} (hp : p ∈ e.fibreSet) (hq : q ∈ f.fibreSet)
    (hfibre : p.2 = q.2) : rho ≤ |p.1 - q.1| := by
  obtain ⟨hpx, hpy⟩ := e.lower_coordinates hp
  change e.u ≤ p.1 at hpx
  change e.v ≤ p.2 at hpy
  rcases (f.mem_fibreSet q).mp hq with hq | hq
  · exfalso
    linarith [hq.2.2.2]
  · have hsep : rho ≤ p.1 - q.1 := by linarith [hq.2.1]
    rw [abs_of_nonneg (le_trans hrho hsep)]
    exact hsep

theorem CapEnvelope.right_fibres_disjoint {e f : CapEnvelope} {L : ℝ}
    (heL : e.u + e.width < L) (hfL : f.u + f.width < L)
    (hy : f.v + f.width < e.v)
    {p q : ℝ × ℝ} (hp : p ∈ e.fibreSet) (hq : q ∈ f.fibreSet)
    (hfibre : p.2 = q.2) : ¬ (L ≤ p.1 ∧ L ≤ q.1) := by
  rintro ⟨hpL, hqL⟩
  have hp' := (e.right_slice heL ![p.1, p.2]).mp ⟨hp, hpL⟩
  have hq' := (f.right_slice hfL ![q.1, q.2]).mp ⟨hq, hqL⟩
  change L ≤ p.1 ∧ p.1 ≤ e.right ∧ e.v ≤ p.2 ∧ p.2 ≤ e.v + e.width at hp'
  change L ≤ q.1 ∧ q.1 ≤ f.right ∧ f.v ≤ q.2 ∧ q.2 ≤ f.v + f.width at hq'
  linarith [hp'.2.2.1, hq'.2.2.2]

/-- Instantiates the expansion theorem with the actual two-rectangle
envelopes, including the coordinate adapter and all filling/gap premises. -/
theorem CapEnvelope.stretched_slide_disjoint {e f : CapEnvelope}
    {L lam rho delta t : ℝ} (hlam : 0 < lam) (hrho : 0 ≤ rho)
    (hdelta : delta < rho) (ht : 0 ≤ t) (htop : t ≤ lam * delta)
    (heL : e.u + e.width < L) (hfL : f.u + f.width < L)
    (hx : f.u + f.width + rho ≤ e.u) (hy : f.v + f.width < e.v) :
    Disjoint ((fun p => slide2 t (stretch2 L lam p)) '' e.fibreSet)
      (stretch2 L lam '' f.fibreSet) := by
  apply stretched_envelopes_disjoint_during_slide hlam hrho hdelta ht htop
  · intro p hp q hq hfibre
    exact CapEnvelope.fibre_gap hrho hx hy hp hq hfibre
  · intro p hp hpL
    exact CapEnvelope.filled_boundary heL hp hpL
  · intro q hq hqL
    exact CapEnvelope.filled_boundary hfL hq hqL
  · intro p hp q hq hfibre
    exact CapEnvelope.right_fibres_disjoint heL hfL hy hp hq hfibre

/-- The southwest cap can also move first. Cap depth is independent of
the st-removal order, so both orientations are needed. -/
theorem CapEnvelope.stretched_slide_disjoint_rev {e f : CapEnvelope}
    {L lam rho delta t : ℝ} (hlam : 0 < lam) (hrho : 0 ≤ rho)
    (hdelta : delta < rho) (ht : 0 ≤ t) (htop : t ≤ lam * delta)
    (heL : e.u + e.width < L) (hfL : f.u + f.width < L)
    (hx : f.u + f.width + rho ≤ e.u) (hy : f.v + f.width < e.v) :
    Disjoint ((fun p => slide2 t (stretch2 L lam p)) '' f.fibreSet)
      (stretch2 L lam '' e.fibreSet) := by
  apply stretched_envelopes_disjoint_during_slide hlam hrho hdelta ht htop
  · intro p hp q hq hfibre
    simpa only [abs_sub_comm] using
      CapEnvelope.fibre_gap hrho hx hy hq hp hfibre.symm
  · intro p hp hpL
    exact CapEnvelope.filled_boundary hfL hp hpL
  · intro q hq hqL
    exact CapEnvelope.filled_boundary heL hq hqL
  · intro p hp q hq hfibre hboth
    exact CapEnvelope.right_fibres_disjoint heL hfL hy hq hp hfibre.symm
      ⟨hboth.2, hboth.1⟩

def macroWidth (N : ℕ) : ℝ := 100 * ((N : ℝ) + 1)
def capOrigin (base width k : ℝ) : ℝ := base - 100 - 3 * width * (k + 1)

theorem macroWidth_pos (N : ℕ) : 0 < macroWidth N := by
  unfold macroWidth
  positivity

theorem capOrigin_far_left {base width k : ℝ} (hw : 0 < width) (hk : 0 ≤ k) :
    capOrigin base width k + width < base - 90 := by
  unfold capOrigin
  nlinarith

theorem capOrigin_diagonal_gap {base width k l : ℝ}
    (hw : 0 < width) (hkl : k + 1 ≤ l) :
    capOrigin base width l + width < capOrigin base width k := by
  unfold capOrigin
  have hmul := mul_le_mul_of_nonneg_left hkl hw.le
  nlinarith

theorem private_band_inside {N i : ℕ} (hi : i < N) (v : ℝ) :
    v < v + 10 * ((i : ℝ) + 1) - 1 ∧
    v + 10 * ((i : ℝ) + 1) + 1 < v + macroWidth N := by
  have hi' : (i : ℝ) < (N : ℝ) := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := by positivity
  unfold macroWidth
  constructor <;> linarith

/-- A concrete two-rectangle envelope at each diagonal macro depth. -/
def macroCapEnvelope (N : ℕ) (k : ℕ) (aMin aMax bMin bMax : ℝ)
    (ha : aMin ≤ aMax) (hb : bMin ≤ bMax) : CapEnvelope where
  u := capOrigin aMin (macroWidth N) k
  v := capOrigin bMin (macroWidth N) k
  width := macroWidth N
  right := aMax + 1
  top := bMax + 1
  width_pos := macroWidth_pos N
  right_room := by
    have := capOrigin_far_left (base := aMin) (macroWidth_pos N)
      (show (0 : ℝ) ≤ (k : ℝ) by positivity)
    linarith
  top_room := by
    have := capOrigin_far_left (base := bMin) (macroWidth_pos N)
      (show (0 : ℝ) ≤ (k : ℝ) by positivity)
    linarith

theorem macroCapEnvelope_disjoint {N k l : ℕ} {aMin aMax bMin bMax : ℝ}
    {ha : aMin ≤ aMax} {hb : bMin ≤ bMax} (hkl : k < l) :
    Disjoint (macroCapEnvelope N k aMin aMax bMin bMax ha hb).carrier
      (macroCapEnvelope N l aMin aMax bMin bMax ha hb).carrier := by
  apply CapEnvelope.diagonal_disjoint
  · exact capOrigin_diagonal_gap (macroWidth_pos N)
      (by exact_mod_cast (Nat.add_one_le_iff.mpr hkl))
  · exact capOrigin_diagonal_gap (macroWidth_pos N)
      (by exact_mod_cast (Nat.add_one_le_iff.mpr hkl))

#print axioms CapEnvelope.diagonal_disjoint
#print axioms CapEnvelope.right_slice
#print axioms macroCapEnvelope_disjoint
#print axioms CapEnvelope.stretched_slide_disjoint
#print axioms CapEnvelope.stretched_slide_disjoint_rev

end BlockGeom
end Conj1
