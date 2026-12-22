import Mathlib
import Conj1.GateWord

/- -/

namespace Conj1
namespace Routing

open Set

noncomputable section

/-- Closed axis rectangle `[a,b] × [c,d]`. -/
def rect (a b c d : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d

lemma mem_rect {a b c d : ℝ} {p : ℝ × ℝ} :
    p ∈ rect a b c d ↔ a ≤ p.1 ∧ p.1 ≤ b ∧ c ≤ p.2 ∧ p.2 ≤ d := by
  unfold rect
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  tauto

lemma rect_isConnected {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsConnected (rect a b c d) :=
  (isConnected_Icc hab).prod (isConnected_Icc hcd)

/-- A finite union of non-degenerate (positive width and height) closed axis rectangles. -/
def IsRectUnion (S : Set (ℝ × ℝ)) : Prop :=
  ∃ T : Set (Set (ℝ × ℝ)), T.Finite ∧
    (∀ R ∈ T, ∃ a b c d : ℝ, a < b ∧ c < d ∧ R = rect a b c d) ∧ S = ⋃₀ T

lemma IsRectUnion.isCompact {S : Set (ℝ × ℝ)} (hS : IsRectUnion S) : IsCompact S := by
  obtain ⟨T, hT, hR, rfl⟩ := hS
  refine hT.isCompact_sUnion ?_
  intro R hRT
  obtain ⟨a, b, c, d, -, -, rfl⟩ := hR R hRT
  exact isCompact_Icc.prod isCompact_Icc

/-- Two disjoint finite unions of rectangles are a positive distance apart. -/
lemma IsRectUnion.exists_pos_le_dist {S T : Set (ℝ × ℝ)} (hS : IsRectUnion S)
    (hT : IsRectUnion T) (hd : Disjoint S T) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S, ∀ q ∈ T, r ≤ dist p q := by
  obtain ⟨r, hr, h⟩ :=
    Metric.exists_pos_forall_lt_edist hS.isCompact hT.isCompact.isClosed hd
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro p hp q hq
  have h1 := h p hp q hq
  rw [edist_nndist, ENNReal.coe_lt_coe] at h1
  have h2 : (r : ℝ) < dist p q := by
    rw [← coe_nndist]
    exact_mod_cast h1
  exact h2.le

lemma exists_pos_lb {ι : Type*} [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ r i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i0, -, h⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨r i0, hr i0, fun i => h i (Finset.mem_univ i)⟩

/-- The label word has no pattern `a, b, a, b` with `a ≠ b`. -/
def NonAlternating {L : Type*} {n : ℕ} (lab : Fin n → L) : Prop :=
  ∀ i j k l : Fin n, i < j → j < k → k < l → lab i = lab k → lab j = lab l → lab i = lab j

section Comb

variable {L : Type*} {n : ℕ} (lab : Fin n → L)

open Classical in
/-- Gates carrying the same label as gate `i`. -/
def same (i : Fin n) : Finset (Fin n) := Finset.univ.filter (fun j => lab j = lab i)

lemma mem_same {i j : Fin n} : j ∈ same lab i ↔ lab j = lab i := by
  simp [same]

/-- First gate with the label of gate `i`. -/
def fst (i : Fin n) : Fin n := (same lab i).min' ⟨i, (mem_same lab).2 rfl⟩

/-- Last gate with the label of gate `i`. -/
def lst (i : Fin n) : Fin n := (same lab i).max' ⟨i, (mem_same lab).2 rfl⟩

lemma lab_fst (i : Fin n) : lab (fst lab i) = lab i :=
  (mem_same lab).1 (Finset.min'_mem _ _)

lemma lab_lst (i : Fin n) : lab (lst lab i) = lab i :=
  (mem_same lab).1 (Finset.max'_mem _ _)

lemma fst_le {i j : Fin n} (h : lab j = lab i) : fst lab i ≤ j :=
  Finset.min'_le _ _ ((mem_same lab).2 h)

lemma le_lst {i j : Fin n} (h : lab j = lab i) : j ≤ lst lab i :=
  Finset.le_max' _ _ ((mem_same lab).2 h)

lemma fst_congr {i j : Fin n} (h : lab i = lab j) : fst lab i = fst lab j :=
  le_antisymm (fst_le lab ((lab_fst lab j).trans h.symm)) (fst_le lab ((lab_fst lab i).trans h))

lemma lst_congr {i j : Fin n} (h : lab i = lab j) : lst lab i = lst lab j :=
  le_antisymm (le_lst lab ((lab_lst lab i).trans h)) (le_lst lab ((lab_lst lab j).trans h.symm))

/-- Nesting level of the label of gate `i`: length of its span. -/
def lev (i : Fin n) : ℕ := (lst lab i : ℕ) - (fst lab i : ℕ)

lemma lev_congr {i j : Fin n} (h : lab i = lab j) : lev lab i = lev lab j := by
  unfold lev
  rw [fst_congr lab h, lst_congr lab h]

lemma lev_lt_of_mem_span (hna : NonAlternating lab) {i j : Fin n} (hne : lab i ≠ lab j)
    (h1 : fst lab j ≤ i) (h2 : i ≤ lst lab j) : lev lab i < lev lab j := by
  have a1 : fst lab j < i :=
    lt_of_le_of_ne h1 (fun e => hne ((congrArg lab e).symm.trans (lab_fst lab j)))
  have a2 : i < lst lab j :=
    lt_of_le_of_ne h2 (fun e => hne ((congrArg lab e).trans (lab_lst lab j)))
  have b1 : fst lab j < fst lab i := by
    by_contra hc
    have hc' : fst lab i < fst lab j :=
      lt_of_le_of_ne (not_lt.1 hc)
        (fun e => hne (((lab_fst lab i).symm.trans (congrArg lab e)).trans (lab_fst lab j)))
    have r := hna (fst lab i) (fst lab j) i (lst lab j) hc' a1 a2 (lab_fst lab i)
      ((lab_fst lab j).trans (lab_lst lab j).symm)
    exact hne ((lab_fst lab i).symm.trans (r.trans (lab_fst lab j)))
  have b2 : lst lab i < lst lab j := by
    by_contra hc
    have hc' : lst lab j < lst lab i :=
      lt_of_le_of_ne (not_lt.1 hc)
        (fun e => hne (((lab_lst lab i).symm.trans (congrArg lab e.symm)).trans (lab_lst lab j)))
    have r := hna (fst lab j) i (lst lab j) (lst lab i) a1 a2 hc'
      ((lab_fst lab j).trans (lab_lst lab j).symm) (lab_lst lab i).symm
    exact hne (r.symm.trans (lab_fst lab j))
  have c : fst lab i ≤ lst lab i := fst_le lab (lab_lst lab i)
  have b1' := Fin.lt_def.1 b1
  have b2' := Fin.lt_def.1 b2
  have c' := Fin.le_def.1 c
  unfold lev
  omega

/-- Spans of two different labels on the same level are disjoint. -/
lemma span_disjoint (hna : NonAlternating lab) {i j : Fin n} (hne : lab i ≠ lab j)
    (hlev : lev lab i = lev lab j) : lst lab i < fst lab j ∨ lst lab j < fst lab i := by
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  have h1 := not_lt.1 h1
  have h2 := not_lt.1 h2
  rcases le_total (fst lab i) (fst lab j) with h | h
  · have hne' : lab (fst lab j) ≠ lab i := fun e => hne (e.symm.trans (lab_fst lab j))
    have := lev_lt_of_mem_span lab hna hne' h h1
    rw [lev_congr lab (lab_fst lab j)] at this
    omega
  · have hne' : lab (fst lab i) ≠ lab j := fun e => hne ((lab_fst lab i).symm.trans e)
    have := lev_lt_of_mem_span lab hna hne' h h2
    rw [lev_congr lab (lab_fst lab i)] at this
    omega

variable (x : Fin n → ℝ) (w h : ℝ)

/-- Bottom ordinate of the bar of the label of gate `i`. -/
def bot (i : Fin n) : ℝ := -(((lev lab i : ℕ) : ℝ) + 1) * h

/-- Horizontal bar of the label of gate `i`. -/
def bar (i : Fin n) : Set (ℝ × ℝ) :=
  rect (x (fst lab i) - w) (x (lst lab i) + w) (bot lab h i) (bot lab h i + h / 2)

/-- Vertical leg under gate `i`. -/
def leg (i : Fin n) : Set (ℝ × ℝ) := rect (x i - w) (x i + w) (bot lab h i) 0

/-- Corridor of label `a`. -/
def corridor (a : L) : Set (ℝ × ℝ) :=
  ⋃ i ∈ {i : Fin n | lab i = a}, (bar lab x w h i ∪ leg lab x w h i)

lemma mem_corridor {a : L} {p : ℝ × ℝ} :
    p ∈ corridor lab x w h a ↔
      ∃ i, lab i = a ∧ (p ∈ bar lab x w h i ∨ p ∈ leg lab x w h i) := by
  unfold corridor
  constructor
  · intro hp
    obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.1 hp
    exact ⟨i, hi, hp⟩
  · rintro ⟨i, hi, hp⟩
    exact Set.mem_iUnion₂.2 ⟨i, hi, hp⟩

variable {lab x w h}

lemma x_mono (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hw : 0 < w) {i j : Fin n}
    (hij : i ≤ j) : x i ≤ x j := by
  rcases eq_or_lt_of_le hij with e | e
  · rw [e]
  · have := hx i j e
    linarith

lemma bot_lt_of_lev_lt (hh : 0 < h) {i j : Fin n} (hlt : lev lab i < lev lab j) :
    bot lab h j + h / 2 < bot lab h i := by
  have h1 : ((lev lab i : ℕ) : ℝ) + 1 ≤ ((lev lab j : ℕ) : ℝ) := by exact_mod_cast hlt
  have h2 := mul_le_mul_of_nonneg_right h1 hh.le
  unfold bot
  linarith

lemma leg_leg_false (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) {i j : Fin n}
    (hij : i ≠ j) {p : ℝ × ℝ} (hi : p ∈ leg lab x w h i) (hj : p ∈ leg lab x w h j) : False := by
  unfold leg at hi hj
  rw [mem_rect] at hi hj
  rcases lt_or_gt_of_ne hij with e | e
  · have := hx i j e
    linarith [hi.2.1, hj.1]
  · have := hx j i e
    linarith [hj.2.1, hi.1]

lemma bar_bar_false (hna : NonAlternating lab) (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hh : 0 < h) {i j : Fin n} (hne : lab i ≠ lab j) {p : ℝ × ℝ}
    (hi : p ∈ bar lab x w h i) (hj : p ∈ bar lab x w h j) : False := by
  unfold bar at hi hj
  rw [mem_rect] at hi hj
  rcases lt_trichotomy (lev lab i) (lev lab j) with e | e | e
  · have := bot_lt_of_lev_lt (lab := lab) hh e
    linarith [hi.2.2.1, hj.2.2.2]
  · rcases span_disjoint lab hna hne e with d | d
    · have := hx _ _ d
      linarith [hi.2.1, hj.1]
    · have := hx _ _ d
      linarith [hj.2.1, hi.1]
  · have := bot_lt_of_lev_lt (lab := lab) hh e
    linarith [hj.2.2.1, hi.2.2.2]

lemma leg_bar_false (hna : NonAlternating lab) (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hh : 0 < h) {i j : Fin n} (hne : lab i ≠ lab j) {p : ℝ × ℝ}
    (hi : p ∈ leg lab x w h i) (hj : p ∈ bar lab x w h j) : False := by
  unfold leg at hi
  unfold bar at hj
  rw [mem_rect] at hi hj
  by_cases h1 : fst lab j ≤ i
  · by_cases h2 : i ≤ lst lab j
    · have := bot_lt_of_lev_lt (lab := lab) hh (lev_lt_of_mem_span lab hna hne h1 h2)
      linarith [hi.2.2.1, hj.2.2.2]
    · have := hx _ _ (not_le.1 h2)
      linarith [hj.2.1, hi.1]
  · have := hx _ _ (not_le.1 h1)
    linarith [hi.2.1, hj.1]

lemma corridor_disjoint (hna : NonAlternating lab)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hh : 0 < h) {a b : L} (hab : a ≠ b) :
    Disjoint (corridor lab x w h a) (corridor lab x w h b) := by
  rw [Set.disjoint_left]
  intro p hpa hpb
  obtain ⟨i, hi, hpi⟩ := (mem_corridor lab x w h).1 hpa
  obtain ⟨j, hj, hpj⟩ := (mem_corridor lab x w h).1 hpb
  have hne : lab i ≠ lab j := by rw [hi, hj]; exact hab
  have hij : i ≠ j := fun e => hne (congrArg lab e)
  rcases hpi with hpi | hpi <;> rcases hpj with hpj | hpj
  · exact bar_bar_false hna hx hh hne hpi hpj
  · exact leg_bar_false hna hx hh hne.symm hpj hpi
  · exact leg_bar_false hna hx hh hne hpi hpj
  · exact leg_leg_false hx hij hpi hpj

lemma bot_congr {i j : Fin n} (e : lab i = lab j) : bot lab h i = bot lab h j := by
  unfold bot
  rw [lev_congr lab e]

lemma bot_le (hh : 0 < h) (i : Fin n) : bot lab h i ≤ -h := by
  have h0 : (0 : ℝ) ≤ ((lev lab i : ℕ) : ℝ) := Nat.cast_nonneg _
  have := mul_nonneg h0 hh.le
  unfold bot
  linarith

lemma neg_le_bot (hh : 0 < h) (i : Fin n) : -(((n : ℕ) : ℝ) + 1) * h ≤ bot lab h i := by
  have h0 : lev lab i + 1 ≤ n := by
    have := (lst lab i).isLt
    unfold lev
    omega
  have h1 : ((lev lab i : ℕ) : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h0
  have := mul_le_mul_of_nonneg_right h1 hh.le
  unfold bot
  linarith

lemma fst_le_lst (i : Fin n) : fst lab i ≤ lst lab i := fst_le lab (lab_lst lab i)

lemma corridor_isConnected (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hw : 0 < w)
    (hh : 0 < h) {a : L} (i0 : Fin n) (hi0 : lab i0 = a) :
    IsConnected (corridor lab x w h a) := by
  have hb0 := bot_le (lab := lab) hh
  refine ⟨⟨(x i0, bot lab h i0), (mem_corridor lab x w h).2 ⟨i0, hi0, Or.inr ?_⟩⟩, ?_⟩
  · unfold leg
    rw [mem_rect]
    have := hb0 i0
    refine ⟨?_, ?_, le_rfl, ?_⟩ <;> simp only <;> linarith
  · have e : corridor lab x w h a =
        ⋃₀ ((fun i => bar lab x w h i ∪ leg lab x w h i) '' {i : Fin n | lab i = a}) := by
      unfold corridor
      rw [Set.sUnion_image]
    rw [e]
    apply isPreconnected_sUnion (x (fst lab i0), bot lab h i0)
    · rintro s ⟨i, hi, rfl⟩
      have hc : lab i = lab i0 := Eq.trans hi hi0.symm
      left
      unfold bar
      rw [mem_rect, fst_congr lab hc, lst_congr lab hc, bot_congr hc]
      have := x_mono hx hw (fst_le_lst (lab := lab) i0)
      refine ⟨?_, ?_, le_rfl, ?_⟩ <;> simp only <;> linarith
    · rintro s ⟨i, hi, rfl⟩
      have m1 := x_mono hx hw (fst_le lab (rfl : lab i = lab i))
      have m2 := x_mono hx hw (le_lst lab (rfl : lab i = lab i))
      have := hb0 i
      refine IsPreconnected.union (x i, bot lab h i) ?_ ?_
        (rect_isConnected (by linarith) (by linarith)).isPreconnected
        (rect_isConnected (by linarith) (by linarith)).isPreconnected
      · unfold bar
        rw [mem_rect]
        refine ⟨?_, ?_, le_rfl, ?_⟩ <;> simp only <;> linarith
      · unfold leg
        rw [mem_rect]
        refine ⟨?_, ?_, le_rfl, ?_⟩ <;> simp only <;> linarith

lemma corridor_isRectUnion (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hw : 0 < w)
    (hh : 0 < h) (a : L) : IsRectUnion (corridor lab x w h a) := by
  refine ⟨(fun i => bar lab x w h i) '' {i : Fin n | lab i = a} ∪
      (fun i => leg lab x w h i) '' {i : Fin n | lab i = a}, ?_, ?_, ?_⟩
  · exact ((Set.toFinite _).image _).union ((Set.toFinite _).image _)
  · rintro R (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩)
    · have := x_mono hx hw (fst_le_lst (lab := lab) i)
      exact ⟨_, _, _, _, by linarith, by linarith, rfl⟩
    · have := bot_le (lab := lab) hh i
      exact ⟨_, _, _, _, by linarith, by linarith, rfl⟩
  · ext p
    rw [mem_corridor, Set.mem_sUnion]
    constructor
    · rintro ⟨i, hi, hp | hp⟩
      · exact ⟨_, Or.inl ⟨i, hi, rfl⟩, hp⟩
      · exact ⟨_, Or.inr ⟨i, hi, rfl⟩, hp⟩
    · rintro ⟨R, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩), hp⟩
      · exact ⟨i, hi, Or.inl hp⟩
      · exact ⟨i, hi, Or.inr hp⟩

end Comb

/-- **Fixed-gate routing lemma, rectilinear comb form.**
Gates `[x i - w, x i + w] × {0}` (pairwise disjoint, listed left to right) carry labels `lab i`
whose word is non-alternating.  Then for every depth `D > 0` there are corridors `C a`, one per
label, and a collar depth `δ > 0`, such that: each `C a` is a finite union of non-degenerate
closed axis rectangles; it is connected if the label has a gate and empty otherwise; different
labels have disjoint corridors; `C (lab i)` contains the full-width collar of depth `δ` below
gate `i`; `C a` lies in the band `-D ≤ y ≤ 0` between the first and the last gate of `a`; and
inside the collar band `y ≥ -δ` the corridor `C a` consists only of the columns under the gates
of `a` (so it meets the gate line only in its own gates and enters normally). -/
theorem comb_routing {L : Type*} {n : ℕ} (lab : Fin n → L) (x : Fin n → ℝ) (w D : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hna : NonAlternating lab) :
    ∃ (C : L → Set (ℝ × ℝ)) (δ : ℝ), 0 < δ ∧
      (∀ a, IsRectUnion (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, rect (x i - w) (x i + w) (-δ) 0 ⊆ C (lab i)) ∧
      (∀ a p, p ∈ C a → -D ≤ p.2 ∧ p.2 ≤ 0 ∧
        ∃ i j, lab i = a ∧ lab j = a ∧ x i - w ≤ p.1 ∧ p.1 ≤ x j + w) ∧
      (∀ a p, p ∈ C a → -δ ≤ p.2 → ∃ i, lab i = a ∧ x i - w ≤ p.1 ∧ p.1 ≤ x i + w) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := D / ((n : ℝ) + 1) with hdef
  have hh : 0 < h := div_pos hD hn
  have hDh : ((n : ℝ) + 1) * h = D := by
    rw [hdef]; field_simp
  refine ⟨corridor lab x w h, h / 4, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact corridor_isRectUnion hx hw hh
  · rintro a ⟨i, hi⟩
    exact corridor_isConnected hx hw hh i hi
  · intro a ha
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨i, hi, -⟩ := (mem_corridor lab x w h).1 hp
    exact ha ⟨i, hi⟩
  · intro a b hab
    exact corridor_disjoint hna hx hh hab
  · intro i p hp
    rw [mem_rect] at hp
    refine (mem_corridor lab x w h).2 ⟨i, rfl, Or.inr ?_⟩
    have := bot_le (lab := lab) hh i
    unfold leg
    rw [mem_rect]
    refine ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2⟩
  · intro a p hp
    obtain ⟨i, hi, hp⟩ := (mem_corridor lab x w h).1 hp
    have b1 := bot_le (lab := lab) hh i
    have b2 := neg_le_bot (lab := lab) hh i
    have m1 := x_mono hx hw (fst_le lab (rfl : lab i = lab i))
    have m2 := x_mono hx hw (le_lst lab (rfl : lab i = lab i))
    rcases hp with hp | hp
    · unfold bar at hp
      rw [mem_rect] at hp
      refine ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2], fst lab i, lst lab i,
        (lab_fst lab i).trans hi, (lab_lst lab i).trans hi, hp.1, hp.2.1⟩
    · unfold leg at hp
      rw [mem_rect] at hp
      exact ⟨by linarith [hp.2.2.1], hp.2.2.2, i, i, hi, hi, hp.1, hp.2.1⟩
  · intro a p hp hδ
    obtain ⟨i, hi, hp⟩ := (mem_corridor lab x w h).1 hp
    have b1 := bot_le (lab := lab) hh i
    rcases hp with hp | hp
    · unfold bar at hp
      rw [mem_rect] at hp
      linarith [hp.2.2.2]
    · unfold leg at hp
      rw [mem_rect] at hp
      exact ⟨i, hi, hp.1, hp.2.1⟩
  · have key : ∀ ij : Fin n × Fin n, ∃ r : ℝ, 0 < r ∧ (lab ij.1 ≠ lab ij.2 →
        ∀ p ∈ corridor lab x w h (lab ij.1), ∀ q ∈ corridor lab x w h (lab ij.2),
          r ≤ dist p q) := by
      intro ij
      by_cases hne : lab ij.1 = lab ij.2
      · exact ⟨1, one_pos, fun hc => absurd hne hc⟩
      · obtain ⟨r, hr, hrd⟩ := IsRectUnion.exists_pos_le_dist
          (corridor_isRectUnion hx hw hh (lab ij.1)) (corridor_isRectUnion hx hw hh (lab ij.2))
          (corridor_disjoint hna hx hh hne)
        exact ⟨r, hr, fun _ => hrd⟩
    choose r hr hrd using key
    obtain ⟨ε, hε, hεr⟩ := exists_pos_lb r hr
    refine ⟨ε, hε, ?_⟩
    intro a b hab p hp q hq
    obtain ⟨i, hi, -⟩ := (mem_corridor lab x w h).1 hp
    obtain ⟨j, hj, -⟩ := (mem_corridor lab x w h).1 hq
    subst hi
    subst hj
    exact (hεr (i, j)).trans (hrd (i, j) hab p hp q hq)

/- -/

lemma interior_rect (a b c d : ℝ) : interior (rect a b c d) = Ioo a b ×ˢ Ioo c d := by
  unfold rect
  rw [interior_prod_eq, interior_Icc, interior_Icc]

lemma mem_interior_rect {a b c d : ℝ} {p : ℝ × ℝ} :
    p ∈ interior (rect a b c d) ↔ a < p.1 ∧ p.1 < b ∧ c < p.2 ∧ p.2 < d := by
  rw [interior_rect, Set.mem_prod, Set.mem_Ioo, Set.mem_Ioo]
  tauto

/-- Connected interior, and contained in the closure of the interior. -/
def Fat (S : Set (ℝ × ℝ)) : Prop :=
  IsPreconnected (interior S) ∧ S ⊆ closure (interior S)

lemma fat_empty : Fat (∅ : Set (ℝ × ℝ)) :=
  ⟨by rw [interior_empty]; exact isPreconnected_empty, Set.empty_subset _⟩

lemma fat_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) : Fat (rect a b c d) := by
  refine ⟨?_, ?_⟩
  · rw [interior_rect]
    exact isPreconnected_Ioo.prod isPreconnected_Ioo
  · rw [interior_rect, closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
    exact subset_rfl

lemma Fat.isPreconnected {S : Set (ℝ × ℝ)} (h : Fat S) : IsPreconnected S :=
  h.1.subset_closure interior_subset h.2

lemma Fat.union {S T : Set (ℝ × ℝ)} (hS : Fat S) (hT : Fat T)
    (h : (interior S ∩ interior T).Nonempty) : Fat (S ∪ T) := by
  obtain ⟨p, hpS, hpT⟩ := h
  have hV : IsPreconnected (interior S ∪ interior T) :=
    IsPreconnected.union p hpS hpT hS.1 hT.1
  have hsub : interior S ∪ interior T ⊆ interior (S ∪ T) :=
    Set.union_subset (interior_mono Set.subset_union_left)
      (interior_mono Set.subset_union_right)
  have hcl : S ∪ T ⊆ closure (interior S ∪ interior T) :=
    Set.union_subset (hS.2.trans (closure_mono Set.subset_union_left))
      (hT.2.trans (closure_mono Set.subset_union_right))
  exact ⟨hV.subset_closure hsub (interior_subset.trans hcl), hcl.trans (closure_mono hsub)⟩

lemma Fat.iUnion {ι : Type*} {S : ι → Set (ℝ × ℝ)} (p : ℝ × ℝ) (hS : ∀ i, Fat (S i))
    (hp : ∀ i, p ∈ interior (S i)) : Fat (⋃ i, S i) := by
  have hV : IsPreconnected (⋃ i, interior (S i)) :=
    isPreconnected_iUnion ⟨p, Set.mem_iInter.2 hp⟩ (fun i => (hS i).1)
  have hsub : (⋃ i, interior (S i)) ⊆ interior (⋃ i, S i) :=
    Set.iUnion_subset fun i => interior_mono (Set.subset_iUnion S i)
  have hcl : (⋃ i, S i) ⊆ closure (⋃ i, interior (S i)) :=
    Set.iUnion_subset fun i =>
      (hS i).2.trans (closure_mono (Set.subset_iUnion (fun i => interior (S i)) i))
  exact ⟨hV.subset_closure hsub (interior_subset.trans hcl), hcl.trans (closure_mono hsub)⟩

lemma isRectUnion_empty : IsRectUnion (∅ : Set (ℝ × ℝ)) :=
  ⟨∅, Set.finite_empty, by simp, by simp⟩

lemma isRectUnion_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsRectUnion (rect a b c d) :=
  ⟨{rect a b c d}, Set.finite_singleton _, by
    rintro R rfl
    exact ⟨a, b, c, d, hab, hcd, rfl⟩, by simp⟩

lemma IsRectUnion.union {S T : Set (ℝ × ℝ)} (hS : IsRectUnion S) (hT : IsRectUnion T) :
    IsRectUnion (S ∪ T) := by
  obtain ⟨A, hA, hAr, rfl⟩ := hS
  obtain ⟨B, hB, hBr, rfl⟩ := hT
  refine ⟨A ∪ B, hA.union hB, ?_, (Set.sUnion_union A B).symm⟩
  rintro R (h | h)
  · exact hAr R h
  · exact hBr R h

lemma isRectUnion_iUnion {ι : Type*} [Finite ι] {S : ι → Set (ℝ × ℝ)}
    (h : ∀ i, IsRectUnion (S i)) : IsRectUnion (⋃ i, S i) := by
  choose T hT hR hS using h
  refine ⟨⋃ i, T i, Set.finite_iUnion hT, ?_, ?_⟩
  · intro R hR'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hR'
    exact hR i R hi
  · rw [Set.sUnion_iUnion]
    exact Set.iUnion_congr hS

/-- Uniform positive separation between the corridors of different labels. -/
lemma exists_uniform_sep {L : Type*} {n : ℕ} (lab : Fin n → L) (C : L → Set (ℝ × ℝ))
    (hru : ∀ a, IsRectUnion (C a)) (hd : ∀ a b, a ≠ b → Disjoint (C a) (C b))
    (hemp : ∀ a, (¬ ∃ i, lab i = a) → C a = ∅) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q := by
  have key : ∀ ij : Fin n × Fin n, ∃ r : ℝ, 0 < r ∧ (lab ij.1 ≠ lab ij.2 →
      ∀ p ∈ C (lab ij.1), ∀ q ∈ C (lab ij.2), r ≤ dist p q) := by
    intro ij
    by_cases hne : lab ij.1 = lab ij.2
    · exact ⟨1, one_pos, fun hc => absurd hne hc⟩
    · obtain ⟨r, hr, hrd⟩ := IsRectUnion.exists_pos_le_dist (hru (lab ij.1)) (hru (lab ij.2))
        (hd _ _ hne)
      exact ⟨r, hr, fun _ => hrd⟩
  choose r hr hrd using key
  obtain ⟨ε, hε, hεr⟩ := exists_pos_lb r hr
  refine ⟨ε, hε, ?_⟩
  intro a b hab p hp q hq
  have ha : ∃ i, lab i = a := by
    by_contra hc
    rw [hemp a hc] at hp
    exact hp
  have hb : ∃ j, lab j = b := by
    by_contra hc
    rw [hemp b hc] at hq
    exact hq
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  subst hi
  subst hj
  exact (hεr (i, j)).trans (hrd (i, j) hab p hp q hq)

section Bus

variable {L : Type*} {n : ℕ} (lab : Fin n → L) (x : Fin n → ℝ) (w h Y T : ℝ)

/-- Bottom ordinate of the bar of the label of slot `i`, for a comb hanging from `y = Y`. -/
def gbot (i : Fin n) : ℝ := Y - (((lev lab i : ℕ) : ℝ) + 1) * h

/-- Bar of the label of slot `i` (comb hanging from `y = Y`). -/
def gbar (i : Fin n) : Set (ℝ × ℝ) :=
  rect (x (fst lab i) - w) (x (lst lab i) + w) (gbot lab h Y i) (gbot lab h Y i + h / 2)

/-- Leg under slot `i`, from its bar up to the ordinate `T`. -/
def gleg (i : Fin n) : Set (ℝ × ℝ) := rect (x i - w) (x i + w) (gbot lab h Y i) T

/-- The bus region: the band of depth `D` under the line `y = Y`, between the outermost slots. -/
def busRegion (x : Fin n → ℝ) (w D Y : ℝ) : Set (ℝ × ℝ) :=
  {p | Y - D ≤ p.2 ∧ p.2 ≤ Y ∧ ∃ j k : Fin n, x j - w ≤ p.1 ∧ p.1 ≤ x k + w}

/-- Corridor of label `a`: bars, legs and the leads `P i` of its slots. -/
def busCorr (P : Fin n → Set (ℝ × ℝ)) (a : L) : Set (ℝ × ℝ) :=
  ⋃ i : {i : Fin n // lab i = a},
    (gbar lab x w h Y i ∪ gleg lab x w h Y T i ∪ P i)

variable {lab x w h Y T}

lemma mem_busCorr {P : Fin n → Set (ℝ × ℝ)} {a : L} {p : ℝ × ℝ} :
    p ∈ busCorr lab x w h Y T P a ↔
      ∃ i, lab i = a ∧ (p ∈ gbar lab x w h Y i ∨ p ∈ gleg lab x w h Y T i ∨ p ∈ P i) := by
  unfold busCorr
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, hi⟩, (hp | hp) | hp⟩
    · exact ⟨i, hi, Or.inl hp⟩
    · exact ⟨i, hi, Or.inr (Or.inl hp)⟩
    · exact ⟨i, hi, Or.inr (Or.inr hp)⟩
  · rintro ⟨i, hi, hp | hp | hp⟩
    · exact ⟨⟨i, hi⟩, Or.inl (Or.inl hp)⟩
    · exact ⟨⟨i, hi⟩, Or.inl (Or.inr hp)⟩
    · exact ⟨⟨i, hi⟩, Or.inr hp⟩

lemma mem_gbar {i : Fin n} {p : ℝ × ℝ} :
    p ∈ gbar lab x w h Y i ↔ x (fst lab i) - w ≤ p.1 ∧ p.1 ≤ x (lst lab i) + w ∧
      gbot lab h Y i ≤ p.2 ∧ p.2 ≤ gbot lab h Y i + h / 2 := by
  unfold gbar
  exact mem_rect

lemma mem_gleg {i : Fin n} {p : ℝ × ℝ} :
    p ∈ gleg lab x w h Y T i ↔ x i - w ≤ p.1 ∧ p.1 ≤ x i + w ∧
      gbot lab h Y i ≤ p.2 ∧ p.2 ≤ T := by
  unfold gleg
  exact mem_rect

lemma mem_int_gbar {i : Fin n} {p : ℝ × ℝ} :
    p ∈ interior (gbar lab x w h Y i) ↔ x (fst lab i) - w < p.1 ∧ p.1 < x (lst lab i) + w ∧
      gbot lab h Y i < p.2 ∧ p.2 < gbot lab h Y i + h / 2 := by
  unfold gbar
  exact mem_interior_rect

lemma mem_int_gleg {i : Fin n} {p : ℝ × ℝ} :
    p ∈ interior (gleg lab x w h Y T i) ↔ x i - w < p.1 ∧ p.1 < x i + w ∧
      gbot lab h Y i < p.2 ∧ p.2 < T := by
  unfold gleg
  exact mem_interior_rect

lemma gbot_lt_of_lev_lt (hh : 0 < h) {i j : Fin n} (hlt : lev lab i < lev lab j) :
    gbot lab h Y j + h / 2 < gbot lab h Y i := by
  have h1 : ((lev lab i : ℕ) : ℝ) + 1 ≤ ((lev lab j : ℕ) : ℝ) := by exact_mod_cast hlt
  have h2 := mul_le_mul_of_nonneg_right h1 hh.le
  unfold gbot
  linarith

lemma gbot_congr {i j : Fin n} (e : lab i = lab j) : gbot lab h Y i = gbot lab h Y j := by
  unfold gbot
  rw [lev_congr lab e]

lemma gbot_le (hh : 0 < h) (i : Fin n) : gbot lab h Y i ≤ Y - h := by
  have h0 : (0 : ℝ) ≤ ((lev lab i : ℕ) : ℝ) := Nat.cast_nonneg _
  have := mul_nonneg h0 hh.le
  unfold gbot
  linarith

lemma le_gbot (hh : 0 < h) (i : Fin n) : Y - (((n : ℕ) : ℝ) + 1) * h ≤ gbot lab h Y i := by
  have h0 : lev lab i + 1 ≤ n := by
    have := (lst lab i).isLt
    unfold lev
    omega
  have h1 : ((lev lab i : ℕ) : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast h0
  have := mul_le_mul_of_nonneg_right h1 hh.le
  unfold gbot
  linarith

lemma col_false (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) {i j : Fin n} (hij : i ≠ j)
    {t : ℝ} (h1 : x i - w ≤ t) (h2 : t ≤ x i + w) (h3 : x j - w ≤ t) (h4 : t ≤ x j + w) :
    False := by
  rcases lt_or_gt_of_ne hij with e | e
  · have := hx i j e
    linarith
  · have := hx j i e
    linarith

lemma gbar_gbar_false (hna : NonAlternating lab) (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hh : 0 < h) {i j : Fin n} (hne : lab i ≠ lab j) {p : ℝ × ℝ}
    (hi : p ∈ gbar lab x w h Y i) (hj : p ∈ gbar lab x w h Y j) : False := by
  rw [mem_gbar] at hi hj
  rcases lt_trichotomy (lev lab i) (lev lab j) with e | e | e
  · have := gbot_lt_of_lev_lt (lab := lab) (Y := Y) hh e
    linarith [hi.2.2.1, hj.2.2.2]
  · rcases span_disjoint lab hna hne e with d | d
    · have := hx _ _ d
      linarith [hi.2.1, hj.1]
    · have := hx _ _ d
      linarith [hj.2.1, hi.1]
  · have := gbot_lt_of_lev_lt (lab := lab) (Y := Y) hh e
    linarith [hj.2.2.1, hi.2.2.2]

lemma gleg_gbar_false (hna : NonAlternating lab) (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hh : 0 < h) {i j : Fin n} (hne : lab i ≠ lab j) {p : ℝ × ℝ}
    (hi : p ∈ gleg lab x w h Y T i) (hj : p ∈ gbar lab x w h Y j) : False := by
  rw [mem_gleg] at hi
  rw [mem_gbar] at hj
  by_cases h1 : fst lab j ≤ i
  · by_cases h2 : i ≤ lst lab j
    · have := gbot_lt_of_lev_lt (lab := lab) (Y := Y) hh (lev_lt_of_mem_span lab hna hne h1 h2)
      linarith [hi.2.2.1, hj.2.2.2]
    · have := hx _ _ (not_le.1 h2)
      linarith [hj.2.1, hi.1]
  · have := hx _ _ (not_le.1 h1)
    linarith [hi.2.1, hj.1]

lemma gleg_gleg_false (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) {i j : Fin n}
    (hij : i ≠ j) {p : ℝ × ℝ} (hi : p ∈ gleg lab x w h Y T i)
    (hj : p ∈ gleg lab x w h Y T j) : False := by
  rw [mem_gleg] at hi hj
  exact col_false hx hij hi.1 hi.2.1 hj.1 hj.2.1

end Bus

/-- **Fixed-gate routing with leads and a forbidden set.**
Terminals (boundary gates and interior-box gates alike) are indexed by `Fin n` and carry labels
`lab i`.  Terminal `i` comes with a lead `P i` (a fat finite union of rectangles containing its
collar) which ends in the stub `[x i - w, x i + w] × [Y, Y + κ]` over slot `i` of a free bus
band of depth `D` under the line `y = Y`.  Leads of different labels are disjoint, leads meet
the bus region only in their own slot, and leads and bus avoid the forbidden set `F`.  If the
word of labels in slot order is non-alternating, there are corridors `C a`: fat finite unions
of rectangles (connected interior), connected when the label has a terminal and empty
otherwise, pairwise disjoint with a uniform positive gap, containing all leads of their
label, disjoint from `F`, and contained in the leads of their label plus the bus region. -/
theorem bus_routing {L : Type*} {n : ℕ} (lab : Fin n → L) (x : Fin n → ℝ) (w D Y κ : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hκ : 0 < κ)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hna : NonAlternating lab)
    (F : Set (ℝ × ℝ)) (P : Fin n → Set (ℝ × ℝ))
    (hPru : ∀ i, IsRectUnion (P i)) (hPfat : ∀ i, Fat (P i))
    (hPstub : ∀ i, rect (x i - w) (x i + w) Y (Y + κ) ⊆ P i)
    (hPbus : ∀ i p, p ∈ P i → p ∈ busRegion x w D Y →
      p.2 = Y ∧ x i - w ≤ p.1 ∧ p.1 ≤ x i + w)
    (hPdisj : ∀ i j, lab i ≠ lab j → Disjoint (P i) (P j))
    (hPF : ∀ i, Disjoint (P i) F) (hbusF : Disjoint (busRegion x w D Y) F) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, P i ⊆ C (lab i)) ∧
      (∀ a, Disjoint (C a) F) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ P i) ∨ p ∈ busRegion x w D Y) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := D / ((n : ℝ) + 1) with hdef
  have hh : 0 < h := div_pos hD hn
  have hDh : ((n : ℝ) + 1) * h = D := by
    rw [hdef]; field_simp
  -- bars lie in the bus region, strictly below the line
  have A1 : ∀ i p, p ∈ gbar lab x w h Y i → p ∈ busRegion x w D Y ∧ p.2 < Y := by
    intro i p hp
    rw [mem_gbar] at hp
    have b1 := gbot_le (lab := lab) (Y := Y) hh i
    have b2 := le_gbot (lab := lab) (Y := Y) hh i
    refine ⟨⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2], fst lab i, lst lab i, hp.1, hp.2.1⟩,
      by linarith [hp.2.2.2]⟩
  -- legs lie in their lead or in the bus region
  have A2 : ∀ i p, p ∈ gleg lab x w h Y (Y + κ) i →
      p ∈ P i ∨ (p ∈ busRegion x w D Y ∧ x i - w ≤ p.1 ∧ p.1 ≤ x i + w) := by
    intro i p hp
    rw [mem_gleg] at hp
    by_cases hY : Y ≤ p.2
    · left
      exact hPstub i (mem_rect.2 ⟨hp.1, hp.2.1, hY, hp.2.2.2⟩)
    · right
      have b2 := le_gbot (lab := lab) (Y := Y) hh i
      exact ⟨⟨by linarith [hp.2.2.1], (not_le.1 hY).le, i, i, hp.1, hp.2.1⟩, hp.1, hp.2.1⟩
  have barP : ∀ i j p, p ∈ gbar lab x w h Y i → p ∈ P j → False := by
    intro i j p hi hj
    obtain ⟨hb, hlt⟩ := A1 i p hi
    have := (hPbus j p hj hb).1
    linarith
  have legP : ∀ i j p, lab i ≠ lab j → p ∈ gleg lab x w h Y (Y + κ) i → p ∈ P j → False := by
    intro i j p hne hi hj
    rcases A2 i p hi with hpi | ⟨hb, c1, c2⟩
    · exact Set.disjoint_left.1 (hPdisj i j hne) hpi hj
    · have hc := hPbus j p hj hb
      exact col_false hx (fun e => hne (congrArg lab e)) c1 c2 hc.2.1 hc.2.2
  have hloc : ∀ a p, p ∈ busCorr lab x w h Y (Y + κ) P a →
      (∃ i, lab i = a ∧ p ∈ P i) ∨ p ∈ busRegion x w D Y := by
    intro a p hp
    obtain ⟨i, hi, hp | hp | hp⟩ := mem_busCorr.1 hp
    · exact Or.inr (A1 i p hp).1
    · rcases A2 i p hp with hpi | ⟨hb, -, -⟩
      · exact Or.inl ⟨i, hi, hpi⟩
      · exact Or.inr hb
    · exact Or.inl ⟨i, hi, hp⟩
  have hru : ∀ a, IsRectUnion (busCorr lab x w h Y (Y + κ) P a) := by
    intro a
    unfold busCorr
    refine isRectUnion_iUnion ?_
    rintro ⟨i, hi⟩
    have m := x_mono hx hw (fst_le_lst (lab := lab) i)
    have b1 := gbot_le (lab := lab) (Y := Y) hh i
    refine ((isRectUnion_rect ?_ ?_).union (isRectUnion_rect ?_ ?_)).union (hPru i)
    · linarith
    · linarith
    · linarith
    · linarith
  have hfatpiece : ∀ i : Fin n,
      Fat (gbar lab x w h Y i ∪ gleg lab x w h Y (Y + κ) i ∪ P i) := by
    intro i
    have m := x_mono hx hw (fst_le_lst (lab := lab) i)
    have m1 := x_mono hx hw (fst_le lab (rfl : lab i = lab i))
    have m2 := x_mono hx hw (le_lst lab (rfl : lab i = lab i))
    have b1 := gbot_le (lab := lab) (Y := Y) hh i
    have f1 : Fat (gbar lab x w h Y i ∪ gleg lab x w h Y (Y + κ) i) := by
      refine (fat_rect ?_ ?_).union (fat_rect ?_ ?_)
        ⟨(x i, gbot lab h Y i + h / 4), mem_int_gbar.2 ?_, mem_int_gleg.2 ?_⟩
      · linarith
      · linarith
      · linarith
      · linarith
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    refine f1.union (hPfat i) ⟨(x i, Y + κ / 2),
      interior_mono Set.subset_union_right (mem_int_gleg.2 ?_),
      interior_mono (hPstub i) (mem_interior_rect.2 ?_)⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  have hfat : ∀ a, Fat (busCorr lab x w h Y (Y + κ) P a) := by
    intro a
    by_cases ha : ∃ i, lab i = a
    · obtain ⟨i0, hi0⟩ := ha
      unfold busCorr
      refine Fat.iUnion (x (fst lab i0), gbot lab h Y i0 + h / 4) (fun i => hfatpiece i) ?_
      rintro ⟨i, hi⟩
      have hc : lab i = lab i0 := hi.trans hi0.symm
      have m := x_mono hx hw (fst_le_lst (lab := lab) i0)
      refine interior_mono (Set.subset_union_left.trans Set.subset_union_left)
        (mem_int_gbar.2 ?_)
      rw [fst_congr lab hc, lst_congr lab hc, gbot_congr hc]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · have : busCorr lab x w h Y (Y + κ) P a = ∅ := by
        ext p
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hp
        obtain ⟨i, hi, -⟩ := mem_busCorr.1 hp
        exact ha ⟨i, hi⟩
      rw [this]
      exact fat_empty
  have hemp : ∀ a, (¬ ∃ i, lab i = a) → busCorr lab x w h Y (Y + κ) P a = ∅ := by
    intro a ha
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨i, hi, -⟩ := mem_busCorr.1 hp
    exact ha ⟨i, hi⟩
  have hdisj : ∀ a b, a ≠ b → Disjoint (busCorr lab x w h Y (Y + κ) P a)
      (busCorr lab x w h Y (Y + κ) P b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro p hpa hpb
    obtain ⟨i, hi, hpi⟩ := mem_busCorr.1 hpa
    obtain ⟨j, hj, hpj⟩ := mem_busCorr.1 hpb
    have hne : lab i ≠ lab j := by rw [hi, hj]; exact hab
    have hij : i ≠ j := fun e => hne (congrArg lab e)
    rcases hpi with hpi | hpi | hpi <;> rcases hpj with hpj | hpj | hpj
    · exact gbar_gbar_false hna hx hh hne hpi hpj
    · exact gleg_gbar_false hna hx hh hne.symm hpj hpi
    · exact barP i j p hpi hpj
    · exact gleg_gbar_false hna hx hh hne hpi hpj
    · exact gleg_gleg_false hx hij hpi hpj
    · exact legP i j p hne hpi hpj
    · exact barP j i p hpj hpi
    · exact legP j i p hne.symm hpj hpi
    · exact Set.disjoint_left.1 (hPdisj i j hne) hpi hpj
  refine ⟨busCorr lab x w h Y (Y + κ) P, hru, hfat, ?_, hemp, hdisj, ?_, ?_, hloc,
    exists_uniform_sep lab _ hru hdisj hemp⟩
  · rintro a ⟨i, hi⟩
    refine ⟨⟨(x i, Y), mem_busCorr.2 ⟨i, hi, Or.inr (Or.inr (hPstub i (mem_rect.2 ?_)))⟩⟩,
      (hfat a).isPreconnected⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · intro i p hp
    exact mem_busCorr.2 ⟨i, rfl, Or.inr (Or.inr hp)⟩
  · intro a
    rw [Set.disjoint_left]
    intro p hp hF
    rcases hloc a p hp with ⟨i, -, hpi⟩ | hb
    · exact Set.disjoint_left.1 (hPF i) hpi hF
    · exact Set.disjoint_left.1 hbusF hb hF

lemma Fat.union_iUnion {ι : Type*} {S : Set (ℝ × ℝ)} {T : ι → Set (ℝ × ℝ)} (hS : Fat S)
    (hT : ∀ e, Fat (T e)) (h : ∀ e, (interior S ∩ interior (T e)).Nonempty) :
    Fat (S ∪ ⋃ e, T e) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Set.iUnion_of_empty, Set.union_empty]
    exact hS
  · obtain ⟨p, hpS, -⟩ := h (Classical.arbitrary ι)
    rw [Set.union_iUnion]
    exact Fat.iUnion p (fun e => hS.union (hT e) (h e))
      (fun e => interior_mono Set.subset_union_left hpS)

/-- Lead of terminal `i` together with the private paths `Q e` of the boxes attached to it. -/
def withBoxes {n m : ℕ} (g : Fin m → Fin n) (P : Fin n → Set (ℝ × ℝ))
    (Q : Fin m → Set (ℝ × ℝ)) (i : Fin n) : Set (ℝ × ℝ) :=
  P i ∪ ⋃ e : {e : Fin m // g e = i}, Q e

lemma mem_withBoxes {n m : ℕ} {g : Fin m → Fin n} {P : Fin n → Set (ℝ × ℝ)}
    {Q : Fin m → Set (ℝ × ℝ)} {i : Fin n} {p : ℝ × ℝ} :
    p ∈ withBoxes g P Q i ↔ p ∈ P i ∨ ∃ e, g e = i ∧ p ∈ Q e := by
  unfold withBoxes
  rw [Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (hp | ⟨⟨e, he⟩, hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨e, he, hp⟩
  · rintro (hp | ⟨e, he, hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨⟨e, he⟩, hp⟩

/-- **Fixed-gate routing with leads, a forbidden set and attached interior boxes.**
As `bus_routing`, with in addition `m` interior boxes.  Box `e` has the label of terminal
`g e` and a private path `Q e` (a fat finite union of rectangles containing the collar of its
designated gate) whose interior meets the interior of the lead `P (g e)`.  The paths avoid
the bus region, the forbidden set, the leads of other labels and the paths of boxes of other
labels.  The corridors then also contain every `Q e`. -/
theorem bus_routing_boxes {L : Type*} {n m : ℕ} (lab : Fin n → L) (x : Fin n → ℝ)
    (w D Y κ : ℝ) (hw : 0 < w) (hD : 0 < D) (hκ : 0 < κ)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hna : NonAlternating lab)
    (F : Set (ℝ × ℝ)) (P : Fin n → Set (ℝ × ℝ))
    (hPru : ∀ i, IsRectUnion (P i)) (hPfat : ∀ i, Fat (P i))
    (hPstub : ∀ i, rect (x i - w) (x i + w) Y (Y + κ) ⊆ P i)
    (hPbus : ∀ i p, p ∈ P i → p ∈ busRegion x w D Y →
      p.2 = Y ∧ x i - w ≤ p.1 ∧ p.1 ≤ x i + w)
    (hPdisj : ∀ i j, lab i ≠ lab j → Disjoint (P i) (P j))
    (hPF : ∀ i, Disjoint (P i) F) (hbusF : Disjoint (busRegion x w D Y) F)
    (g : Fin m → Fin n) (Q : Fin m → Set (ℝ × ℝ))
    (hQru : ∀ e, IsRectUnion (Q e)) (hQfat : ∀ e, Fat (Q e))
    (hQmeet : ∀ e, (interior (P (g e)) ∩ interior (Q e)).Nonempty)
    (hQbus : ∀ e, Disjoint (Q e) (busRegion x w D Y))
    (hQP : ∀ e i, lab (g e) ≠ lab i → Disjoint (Q e) (P i))
    (hQQ : ∀ e e', lab (g e) ≠ lab (g e') → Disjoint (Q e) (Q e'))
    (hQF : ∀ e, Disjoint (Q e) F) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, P i ⊆ C (lab i)) ∧ (∀ e, Q e ⊆ C (lab (g e))) ∧
      (∀ a, Disjoint (C a) F) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ P i) ∨ (∃ e, lab (g e) = a ∧ p ∈ Q e) ∨
        p ∈ busRegion x w D Y) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) := by
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    bus_routing lab x w D Y κ hw hD hκ hx hna F (withBoxes g P Q)
      (by
        intro i
        unfold withBoxes
        exact (hPru i).union (isRectUnion_iUnion fun e => hQru e))
      (by
        intro i
        unfold withBoxes
        refine (hPfat i).union_iUnion (fun e => hQfat e) ?_
        rintro ⟨e, he⟩
        have := hQmeet e
        rw [he] at this
        exact this)
      (fun i => (hPstub i).trans Set.subset_union_left)
      (by
        intro i p hp hb
        rcases mem_withBoxes.1 hp with hp | ⟨e, -, hp⟩
        · exact hPbus i p hp hb
        · exact absurd hb (Set.disjoint_left.1 (hQbus e) hp))
      (by
        intro i j hne
        rw [Set.disjoint_left]
        intro p hpi hpj
        rcases mem_withBoxes.1 hpi with hpi | ⟨e, he, hpi⟩ <;>
          rcases mem_withBoxes.1 hpj with hpj | ⟨e', he', hpj⟩
        · exact Set.disjoint_left.1 (hPdisj i j hne) hpi hpj
        · exact Set.disjoint_left.1 (hQP e' i (by rw [he']; exact hne.symm)) hpj hpi
        · exact Set.disjoint_left.1 (hQP e j (by rw [he]; exact hne)) hpi hpj
        · exact Set.disjoint_left.1 (hQQ e e' (by rw [he, he']; exact hne)) hpi hpj)
      (by
        intro i
        rw [Set.disjoint_left]
        intro p hp hF
        rcases mem_withBoxes.1 hp with hp | ⟨e, -, hp⟩
        · exact Set.disjoint_left.1 (hPF i) hp hF
        · exact Set.disjoint_left.1 (hQF e) hp hF)
      hbusF
  refine ⟨C, h1, h2, h3, h4, h5, ?_, ?_, h7, ?_, h9⟩
  · intro i p hp
    exact h6 i (mem_withBoxes.2 (Or.inl hp))
  · intro e p hp
    exact h6 (g e) (mem_withBoxes.2 (Or.inr ⟨e, rfl, hp⟩))
  · intro a p hp
    rcases h8 a p hp with ⟨i, hi, hpi⟩ | hb
    · rcases mem_withBoxes.1 hpi with hpi | ⟨e, he, hpi⟩
      · exact Or.inl ⟨i, hi, hpi⟩
      · exact Or.inr (Or.inl ⟨e, by rw [he]; exact hi, hpi⟩)
    · exact Or.inr (Or.inr hb)

/-- L-shaped lead of terminal `i`: a column of half-width `w` over slot `x i` from the bus
line `y = Y` up to height `v i + w`, and an arm of half-width `w` at height `v i` from the
column to the abscissa `u i` (where the gate is).  With `u i = x i + w` it is a plain column. -/
def lLead {n : ℕ} (x u v : Fin n → ℝ) (w Y : ℝ) (i : Fin n) : Set (ℝ × ℝ) :=
  rect (x i - w) (x i + w) Y (v i + w) ∪ rect (x i - w) (u i) (v i - w) (v i + w)

lemma lLead_false {n : ℕ} {x u v : Fin n → ℝ} {w Y : ℝ} {i j : Fin n}
    (hsp : x i + 2 * w < x j) (hc : u i < x j - w ∨ v j + 2 * w < v i) {p : ℝ × ℝ}
    (hi : p ∈ lLead x u v w Y i) (hj : p ∈ lLead x u v w Y j) : False := by
  unfold lLead at hi hj
  rw [Set.mem_union, mem_rect, mem_rect] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · linarith [hi.2.1, hj.1]
  · linarith [hi.2.1, hj.1]
  · rcases hc with hc | hc
    · linarith [hi.2.1, hj.1]
    · linarith [hi.2.2.1, hj.2.2.2]
  · rcases hc with hc | hc
    · linarith [hi.2.1, hj.1]
    · linarith [hi.2.2.1, hj.2.2.2]

/-- **Fixed-gate routing with L-shaped leads** (the geometry of two families of gates, one
facing down and one facing left, as in the two-direction strip application), with a forbidden
set and attached interior boxes.  Terminals are listed by increasing slot abscissa `x i`.
For terminals `i < j` of different labels, either the arm of `i` stops before the column of
`j`, or the lead of `j` lies below the arm of `i`. -/
theorem lshape_routing {L : Type*} {n m : ℕ} (lab : Fin n → L) (x u v : Fin n → ℝ)
    (w D Y : ℝ) (hw : 0 < w) (hD : 0 < D)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hna : NonAlternating lab)
    (hv : ∀ i, Y < v i - w) (hu : ∀ i, x i + w ≤ u i)
    (hcross : ∀ i j : Fin n, i < j → lab i ≠ lab j → u i < x j - w ∨ v j + 2 * w < v i)
    (F : Set (ℝ × ℝ)) (hLF : ∀ i, Disjoint (lLead x u v w Y i) F)
    (hbusF : Disjoint (busRegion x w D Y) F)
    (g : Fin m → Fin n) (Q : Fin m → Set (ℝ × ℝ))
    (hQru : ∀ e, IsRectUnion (Q e)) (hQfat : ∀ e, Fat (Q e))
    (hQmeet : ∀ e, (interior (lLead x u v w Y (g e)) ∩ interior (Q e)).Nonempty)
    (hQbus : ∀ e, Disjoint (Q e) (busRegion x w D Y))
    (hQP : ∀ e i, lab (g e) ≠ lab i → Disjoint (Q e) (lLead x u v w Y i))
    (hQQ : ∀ e e', lab (g e) ≠ lab (g e') → Disjoint (Q e) (Q e'))
    (hQF : ∀ e, Disjoint (Q e) F) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lLead x u v w Y i ⊆ C (lab i)) ∧ (∀ e, Q e ⊆ C (lab (g e))) ∧
      (∀ a, Disjoint (C a) F) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lLead x u v w Y i) ∨
        (∃ e, lab (g e) = a ∧ p ∈ Q e) ∨ p ∈ busRegion x w D Y) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) := by
  obtain ⟨κ, hκ, hκv⟩ := exists_pos_lb (fun i : Fin n => v i + w - Y)
    (fun i => by have := hv i; linarith)
  refine bus_routing_boxes lab x w D Y κ hw hD hκ hx hna F (lLead x u v w Y) ?_ ?_ ?_ ?_ ?_
    hLF hbusF g Q hQru hQfat hQmeet hQbus hQP hQQ hQF
  · intro i
    have := hv i
    have := hu i
    unfold lLead
    exact (isRectUnion_rect (by linarith) (by linarith)).union
      (isRectUnion_rect (by linarith) (by linarith))
  · intro i
    have := hv i
    have := hu i
    unfold lLead
    refine (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x i, v i), mem_interior_rect.2 ?_, mem_interior_rect.2 ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · intro i p hp
    rw [mem_rect] at hp
    have := hκv i
    unfold lLead
    exact Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
  · intro i p hp hb
    have := hv i
    unfold lLead at hp
    rw [Set.mem_union, mem_rect, mem_rect] at hp
    obtain ⟨-, hb2, -⟩ := hb
    rcases hp with hp | hp
    · exact ⟨le_antisymm hb2 hp.2.2.1, hp.1, hp.2.1⟩
    · linarith [hp.2.2.1]
  · intro i j hne
    rw [Set.disjoint_left]
    intro p hpi hpj
    rcases lt_or_gt_of_ne (fun e => hne (congrArg lab e) : i ≠ j) with e | e
    · exact lLead_false (hx i j e) (hcross i j e hne) hpi hpj
    · exact lLead_false (hx j i e) (hcross j i e hne.symm) hpj hpi

/-- Forbidden half-infinite strip of terminal `i`.  For a `B`-terminal (`isB i`): the upward
strip `[x i - r, x i + r] × [v i + w, ∞)`.  For an `A`-terminal: the rightward strip
`[u i, ∞) × [v i - r, v i + r]`. -/
def tStrip {n : ℕ} (isB : Fin n → Prop) (x u v : Fin n → ℝ) (w r : ℝ) (i : Fin n) :
    Set (ℝ × ℝ) :=
  {p | (isB i ∧ x i - r ≤ p.1 ∧ p.1 ≤ x i + r ∧ v i + w ≤ p.2) ∨
    (¬ isB i ∧ u i ≤ p.1 ∧ v i - r ≤ p.2 ∧ p.2 ≤ v i + r)}

/-- Bottom gate of the strip of terminal `i`: a segment of half-width `w` on the end of the
strip. -/
def tGate {n : ℕ} (isB : Fin n → Prop) (x u v : Fin n → ℝ) (w : ℝ) (i : Fin n) :
    Set (ℝ × ℝ) :=
  {p | (isB i ∧ x i - w ≤ p.1 ∧ p.1 ≤ x i + w ∧ p.2 = v i + w) ∨
    (¬ isB i ∧ p.1 = u i ∧ v i - w ≤ p.2 ∧ p.2 ≤ v i + w)}

/-- All strips with their bottom gates removed. -/
def stripForbidden {n : ℕ} (isB : Fin n → Prop) (x u v : Fin n → ℝ) (w r : ℝ) :
    Set (ℝ × ℝ) :=
  (⋃ i, tStrip isB x u v w r i) \ ⋃ i, tGate isB x u v w i

/-- **Fixed-gate routing for two families of half-infinite forbidden strips.**
Each terminal `i` owns a forbidden strip (upward for `B`-terminals, rightward for
`A`-terminals) and its gate is a segment of half-width `w` on the end of that strip.  Under
the listed separation inequalities and a non-alternating slot word there are corridors as in
`lshape_routing` which meet the strips only in gates: `C a` meets the strip of `j` at most in
the gate of `j`, and not at all unless `a = lab j`.  In particular a corridor avoids the
strips of its own label except at their bottom gates. -/
theorem strip_routing {L : Type*} {n m : ℕ} (lab : Fin n → L) (isB : Fin n → Prop)
    (x u v : Fin n → ℝ) (w r D Y : ℝ) (hw : 0 < w) (hD : 0 < D)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hna : NonAlternating lab)
    (hv : ∀ i, Y < v i - w) (hvr : ∀ i, ¬ isB i → Y < v i - r) (hu : ∀ i, x i + w ≤ u i)
    (hBu : ∀ i, isB i → u i = x i + w)
    (hcross : ∀ i j : Fin n, i < j → lab i ≠ lab j → u i < x j - w ∨ v j + 2 * w < v i)
    (hS1 : ∀ i j, ¬ isB j → x i + w < u j)
    (hS2 : ∀ i j, ¬ isB i → ¬ isB j → i ≠ j → v i + w + r < v j ∨ v j + w + r < v i)
    (hS3 : ∀ i j, isB j → i ≠ j → u i < x j - r ∨ x j + r < x i - w ∨ v i < v j)
    (g : Fin m → Fin n) (Q : Fin m → Set (ℝ × ℝ))
    (hQru : ∀ e, IsRectUnion (Q e)) (hQfat : ∀ e, Fat (Q e))
    (hQmeet : ∀ e, (interior (lLead x u v w Y (g e)) ∩ interior (Q e)).Nonempty)
    (hQbus : ∀ e, Disjoint (Q e) (busRegion x w D Y))
    (hQP : ∀ e i, lab (g e) ≠ lab i → Disjoint (Q e) (lLead x u v w Y i))
    (hQQ : ∀ e e', lab (g e) ≠ lab (g e') → Disjoint (Q e) (Q e'))
    (hQF : ∀ e, Disjoint (Q e) (stripForbidden isB x u v w r)) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lLead x u v w Y i ⊆ C (lab i)) ∧ (∀ e, Q e ⊆ C (lab (g e))) ∧
      (∀ i, tGate isB x u v w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ tStrip isB x u v w r j ⊆ tGate isB x u v w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (tStrip isB x u v w r j)) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lLead x u v w Y i) ∨
        (∃ e, lab (g e) = a ∧ p ∈ Q e) ∨ p ∈ busRegion x w D Y) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) := by
  -- a lead meets a strip only in the gate of its own strip
  have key : ∀ i j p, p ∈ lLead x u v w Y i → p ∈ tStrip isB x u v w r j →
      i = j ∧ p ∈ tGate isB x u v w j := by
    intro i j p hp hs
    unfold lLead at hp
    rw [Set.mem_union, mem_rect, mem_rect] at hp
    have hui := hu i
    rcases hs with ⟨hB, c1, c2, c3⟩ | ⟨hA, c1, c2, c3⟩
    · by_cases e : i = j
      · subst e
        have := hBu i hB
        refine ⟨rfl, Or.inl ⟨hB, ?_, ?_, ?_⟩⟩
        · rcases hp with hp | hp <;> exact hp.1
        · rcases hp with hp | hp <;> linarith [hp.2.1]
        · rcases hp with hp | hp <;> exact le_antisymm hp.2.2.2 c3
      · exfalso
        rcases hS3 i j hB e with a | a | a
        · rcases hp with hp | hp <;> linarith [hp.2.1]
        · rcases hp with hp | hp <;> linarith [hp.1]
        · rcases hp with hp | hp <;> linarith [hp.2.2.2]
    · have s1 := hS1 i j hA
      rcases hp with hp | hp
      · exfalso
        linarith [hp.2.1]
      · by_cases e : i = j
        · subst e
          exact ⟨rfl, Or.inr ⟨hA, le_antisymm hp.2.1 c1, hp.2.2.1, hp.2.2.2⟩⟩
        · exfalso
          by_cases hBi : isB i
          · have := hBu i hBi
            linarith [hp.2.1]
          · rcases hS2 i j hBi hA e with a | a
            · linarith [hp.2.2.2]
            · linarith [hp.2.2.1]
  have hgate : ∀ i, tGate isB x u v w i ⊆ lLead x u v w Y i := by
    intro i p hp
    have := hv i
    have := hu i
    unfold lLead
    rw [Set.mem_union, mem_rect, mem_rect]
    rcases hp with ⟨-, c1, c2, c3⟩ | ⟨-, c1, c2, c3⟩
    · exact Or.inl ⟨c1, c2, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, c2, c3⟩
  have hLF : ∀ i, Disjoint (lLead x u v w Y i) (stripForbidden isB x u v w r) := by
    intro i
    rw [Set.disjoint_left]
    rintro p hp ⟨hs, hg⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
    exact hg (Set.mem_iUnion.2 ⟨j, (key i j p hp hj).2⟩)
  have hbusF : Disjoint (busRegion x w D Y) (stripForbidden isB x u v w r) := by
    rw [Set.disjoint_left]
    rintro p ⟨-, hb, -⟩ ⟨hs, -⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
    rcases hj with ⟨-, -, -, c3⟩ | ⟨hA, -, c2, -⟩
    · have := hv j
      linarith
    · have := hvr j hA
      linarith
  obtain ⟨C, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    lshape_routing lab x u v w D Y hw hD hx hna hv hu hcross (stripForbidden isB x u v w r)
      hLF hbusF g Q hQru hQfat hQmeet hQbus hQP hQQ hQF
  have hin : ∀ a j, C a ∩ tStrip isB x u v w r j ⊆ tGate isB x u v w j := by
    rintro a j p ⟨hpC, hps⟩
    by_contra hng
    refine Set.disjoint_left.1 (h8 a) hpC ⟨Set.mem_iUnion.2 ⟨j, hps⟩, ?_⟩
    intro hg
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hg
    obtain ⟨e, -⟩ := key k j p (hgate k hk) hps
    subst e
    exact hng hk
  refine ⟨C, h1, h2, h3, h4, h5, h6, h7, fun i => (hgate i).trans (h6 i), hin, ?_, h9, h10⟩
  intro a j hne
  rw [Set.disjoint_left]
  intro p hpC hps
  exact Set.disjoint_left.1 (h5 a (lab j) hne) hpC (h6 j (hgate j (hin a j ⟨hpC, hps⟩)))

/- -/

lemma rect_disjoint_rect {a b c d a' b' c' d' : ℝ}
    (h : b < a' ∨ b' < a ∨ d < c' ∨ d' < c) : Disjoint (rect a b c d) (rect a' b' c' d') := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [mem_rect] at hp hq
  rcases h with h | h | h | h
  · linarith [hp.2.1, hq.1]
  · linarith [hq.2.1, hp.1]
  · linarith [hp.2.2.2, hq.2.2.1]
  · linarith [hq.2.2.2, hp.2.2.1]

lemma isClosed_rect (a b c d : ℝ) : IsClosed (rect a b c d) := by
  unfold rect
  exact isClosed_Icc.prod isClosed_Icc

/-- Numeric criterion: the L-channel of terminal `i` misses a closed rectangle. -/
lemma lLead_disjoint_rect {n : ℕ} {x u v : Fin n → ℝ} {w Y : ℝ} {i : Fin n}
    {fa fb fc fd : ℝ}
    (hcol : fb < x i - w ∨ x i + w < fa ∨ v i + w < fc ∨ fd < Y)
    (harm : fb < x i - w ∨ u i < fa ∨ fd < v i - w ∨ v i + w < fc) :
    Disjoint (lLead x u v w Y i) (rect fa fb fc fd) := by
  unfold lLead
  rw [Set.disjoint_union_left]
  refine ⟨rect_disjoint_rect ?_, rect_disjoint_rect ?_⟩
  · rcases hcol with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases harm with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

/- -/
def tOb {n : ℕ} (isB fin : Fin n → Prop) (x u v r len : Fin n → ℝ) (w : ℝ) (i : Fin n) :
    Set (ℝ × ℝ) :=
  {p | (isB i ∧ x i - r i ≤ p.1 ∧ p.1 ≤ x i + r i ∧ v i + w ≤ p.2 ∧
      (fin i → p.2 ≤ v i + w + len i)) ∨
    (¬ isB i ∧ u i ≤ p.1 ∧ (fin i → p.1 ≤ u i + len i) ∧ v i - r i ≤ p.2 ∧ p.2 ≤ v i + r i)}

/-- Forbidden set of the glue setting: all terminal obstacles with their gates removed, and
finitely many closed rectangles. -/
def glueForbidden {n k : ℕ} (isB fin : Fin n → Prop) (x u v r len : Fin n → ℝ) (w : ℝ)
    (fa fb fc fd : Fin k → ℝ) : Set (ℝ × ℝ) :=
  ((⋃ i, tOb isB fin x u v r len w i) \ ⋃ i, tGate isB x u v w i) ∪
    ⋃ j, rect (fa j) (fb j) (fc j) (fd j)

/-- Numeric criterion: the L-channel of terminal `i` misses the obstacle of terminal `j`. -/
lemma lLead_disjoint_tOb {n : ℕ} {isB fin : Fin n → Prop} {x u v r len : Fin n → ℝ} {w Y : ℝ}
    {i j : Fin n} (hu : x i + w ≤ u i)
    (hB : isB j → u i < x j - r j ∨ x j + r j < x i - w ∨ v i < v j ∨
      (fin j ∧ v j + w + len j < v i - w ∧ x i + w < x j - r j))
    (hA : ¬ isB j → (x i + w < u j ∨ v i + w < v j - r j ∨ (fin j ∧ u j + len j < x i - w)) ∧
      (u i < u j ∨ v i + w < v j - r j ∨ v j + r j < v i - w ∨
        (fin j ∧ u j + len j < x i - w))) :
    Disjoint (lLead x u v w Y i) (tOb isB fin x u v r len w j) := by
  rw [Set.disjoint_left]
  intro p hp hs
  unfold lLead at hp
  rw [Set.mem_union, mem_rect, mem_rect] at hp
  rcases hs with ⟨hb, c1, c2, c3, c4⟩ | ⟨ha, c1, c2, c3, c4⟩
  · rcases hB hb with h | h | h | ⟨hf, h1, h2⟩
    · rcases hp with hp | hp <;> linarith [hp.2.1]
    · rcases hp with hp | hp <;> linarith [hp.1]
    · rcases hp with hp | hp <;> linarith [hp.2.2.2]
    · have := c4 hf
      rcases hp with hp | hp
      · linarith [hp.2.1]
      · linarith [hp.2.2.1]
  · obtain ⟨hc, ha'⟩ := hA ha
    rcases hp with hp | hp
    · rcases hc with h | h | ⟨hf, h⟩
      · linarith [hp.2.1]
      · linarith [hp.2.2.2]
      · have := c2 hf
        linarith [hp.1]
    · rcases ha' with h | h | h | ⟨hf, h⟩
      · linarith [hp.2.1]
      · linarith [hp.2.2.2]
      · linarith [hp.2.2.1]
      · have := c2 hf
        linarith [hp.1]

/-- Uniform positive distance between the corridors and finitely many closed sets. -/
lemma exists_uniform_sep_closed {L : Type*} {n k : ℕ} (lab : Fin n → L)
    (C : L → Set (ℝ × ℝ)) (G : Fin k → Set (ℝ × ℝ)) (hru : ∀ a, IsRectUnion (C a))
    (hG : ∀ j, IsClosed (G j)) (hd : ∀ a j, Disjoint (C a) (G j))
    (hemp : ∀ a, (¬ ∃ i, lab i = a) → C a = ∅) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ G j, ε ≤ dist p q := by
  have key : ∀ ij : Fin n × Fin k, ∃ r : ℝ, 0 < r ∧
      ∀ p ∈ C (lab ij.1), ∀ q ∈ G ij.2, r ≤ dist p q := by
    intro ij
    obtain ⟨r, hr, h⟩ :=
      Metric.exists_pos_forall_lt_edist (hru (lab ij.1)).isCompact (hG ij.2) (hd _ _)
    refine ⟨r, by exact_mod_cast hr, ?_⟩
    intro p hp q hq
    have h1 := h p hp q hq
    rw [edist_nndist, ENNReal.coe_lt_coe] at h1
    have h2 : (r : ℝ) < dist p q := by
      rw [← coe_nndist]
      exact_mod_cast h1
    exact h2.le
  choose r hr hrd using key
  obtain ⟨ε, hε, hεr⟩ := exists_pos_lb r hr
  refine ⟨ε, hε, ?_⟩
  intro a j p hp q hq
  have ha : ∃ i, lab i = a := by
    by_contra hc
    rw [hemp a hc] at hp
    exact hp
  obtain ⟨i, hi⟩ := ha
  subst hi
  exact (hεr (i, j)).trans (hrd (i, j) p hp q hq)

/-- **Routing with constructed leads (free L-channels).**
Terminals `i : Fin n` (boundary gates at the ends of half-infinite strips, and designated gates
of interior boxes) are listed by increasing slot abscissa `x i`; the slot word `lab` is
non-alternating.  The L-channel `lLead … i` of every terminal is free of the obstacles of the
other terminals and of the forbidden rectangles; the bus band lies below everything.  Then the
corridors exist: fat finite unions of rectangles inside `D = rect X0 X1 Y0 Y1`, pairwise at a
uniform positive distance, containing the channel (hence the collar) and the gate of each of
their terminals, meeting an obstacle only in the gate of an obstacle of their own label, and at
a uniform positive distance from the forbidden rectangles. -/
theorem channel_routing {L : Type*} {n k : ℕ} (lab : Fin n → L) (isB fin : Fin n → Prop)
    (x u v r len : Fin n → ℝ) (fa fb fc fd : Fin k → ℝ) (w D Y X0 X1 Y0 Y1 : ℝ)
    (hw : 0 < w) (hD : 0 < D)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j) (hna : NonAlternating lab)
    (hv : ∀ i, Y < v i - w) (hvr : ∀ i, ¬ isB i → Y < v i - r i) (hu : ∀ i, x i + w ≤ u i)
    (hBu : ∀ i, isB i → u i = x i + w) (hAu : ∀ i, ¬ isB i → x i + w < u i)
    (hcross : ∀ i j : Fin n, i < j → lab i ≠ lab j → u i < x j - w ∨ v j + 2 * w < v i)
    (hfree : ∀ i j, i ≠ j → Disjoint (lLead x u v w Y i) (tOb isB fin x u v r len w j))
    (hrect : ∀ i j, Disjoint (lLead x u v w Y i) (rect (fa j) (fb j) (fc j) (fd j)))
    (hrectY : ∀ j, Y < fc j)
    (hX0 : ∀ i, X0 ≤ x i - w) (hX1 : ∀ i, u i ≤ X1) (hY0 : Y0 ≤ Y - D)
    (hY1 : ∀ i, v i + w ≤ Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lLead x u v w Y i ⊆ C (lab i)) ∧
      (∀ i, tGate isB x u v w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ tOb isB fin x u v r len w j ⊆ tGate isB x u v w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (tOb isB fin x u v r len w j)) ∧
      (∀ a, Disjoint (C a) (glueForbidden isB fin x u v r len w fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lLead x u v w Y i) ∨ p ∈ busRegion x w D Y) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  -- a channel meets its own obstacle only in its gate
  have own : ∀ i p, p ∈ lLead x u v w Y i → p ∈ tOb isB fin x u v r len w i →
      p ∈ tGate isB x u v w i := by
    intro i p hp hs
    unfold lLead at hp
    rw [Set.mem_union, mem_rect, mem_rect] at hp
    rcases hs with ⟨hB, c1, c2, c3, -⟩ | ⟨hA, c1, -, c3, c4⟩
    · have := hBu i hB
      refine Or.inl ⟨hB, ?_, ?_, ?_⟩
      · rcases hp with hp | hp <;> exact hp.1
      · rcases hp with hp | hp <;> linarith [hp.2.1]
      · rcases hp with hp | hp <;> exact le_antisymm hp.2.2.2 c3
    · have := hAu i hA
      rcases hp with hp | hp
      · exfalso
        linarith [hp.2.1]
      · exact Or.inr ⟨hA, le_antisymm hp.2.1 c1, hp.2.2.1, hp.2.2.2⟩
  have key : ∀ i j p, p ∈ lLead x u v w Y i → p ∈ tOb isB fin x u v r len w j →
      i = j ∧ p ∈ tGate isB x u v w j := by
    intro i j p hp hs
    by_cases e : i = j
    · subst e
      exact ⟨rfl, own i p hp hs⟩
    · exact absurd hs (Set.disjoint_left.1 (hfree i j e) hp)
  have hgate : ∀ i, tGate isB x u v w i ⊆ lLead x u v w Y i := by
    intro i p hp
    have := hv i
    have := hu i
    unfold lLead
    rw [Set.mem_union, mem_rect, mem_rect]
    rcases hp with ⟨-, c1, c2, c3⟩ | ⟨-, c1, c2, c3⟩
    · exact Or.inl ⟨c1, c2, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, c2, c3⟩
  have hLF : ∀ i, Disjoint (lLead x u v w Y i)
      (glueForbidden isB fin x u v r len w fa fb fc fd) := by
    intro i
    rw [Set.disjoint_left]
    intro p hp hF
    unfold glueForbidden at hF
    rcases hF with ⟨hs, hg⟩ | hr
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
      exact hg (Set.mem_iUnion.2 ⟨j, (key i j p hp hj).2⟩)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hr
      exact Set.disjoint_left.1 (hrect i j) hp hj
  have hbusF : Disjoint (busRegion x w D Y)
      (glueForbidden isB fin x u v r len w fa fb fc fd) := by
    rw [Set.disjoint_left]
    rintro p ⟨-, hb, -⟩ hF
    unfold glueForbidden at hF
    rcases hF with ⟨hs, -⟩ | hr
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
      rcases hj with ⟨-, -, -, c3, -⟩ | ⟨hA, -, -, c3, -⟩
      · have := hv j
        linarith
      · have := hvr j hA
        linarith
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hr
      rw [mem_rect] at hj
      have := hrectY j
      linarith [hj.2.2.1]
  obtain ⟨C, h1, h2, h3, h4, h5, h6, -, h8, h9, h10⟩ :=
    lshape_routing (m := 0) lab x u v w D Y hw hD hx hna hv hu hcross
      (glueForbidden isB fin x u v r len w fa fb fc fd) hLF hbusF
      (fun e => e.elim0) (fun _ => ∅) (fun e => e.elim0) (fun e => e.elim0)
      (fun e => e.elim0) (fun e => e.elim0) (fun e => e.elim0) (fun e => e.elim0)
      (fun e => e.elim0)
  have hin : ∀ a j, C a ∩ tOb isB fin x u v r len w j ⊆ tGate isB x u v w j := by
    rintro a j p ⟨hpC, hps⟩
    by_contra hng
    refine Set.disjoint_left.1 (h8 a) hpC (Or.inl ⟨Set.mem_iUnion.2 ⟨j, hps⟩, ?_⟩)
    intro hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hg
    obtain ⟨e, -⟩ := key i j p (hgate i hi) hps
    subst e
    exact hng hi
  have hCrect : ∀ a j, Disjoint (C a) (rect (fa j) (fb j) (fc j) (fd j)) := by
    intro a j
    rw [Set.disjoint_left]
    intro p hp hr
    exact Set.disjoint_left.1 (h8 a) hp (Or.inr (Set.mem_iUnion.2 ⟨j, hr⟩))
  have hbox : ∀ a, C a ⊆ rect X0 X1 Y0 Y1 := by
    intro a p hp
    rw [mem_rect]
    rcases h9 a p hp with ⟨i, -, hpi⟩ | ⟨e, -, -⟩ | ⟨b1, b2, j, k', b3, b4⟩
    · have := hv i
      have := hu i
      have := hX0 i
      have := hX1 i
      have := hY1 i
      unfold lLead at hpi
      rw [Set.mem_union, mem_rect, mem_rect] at hpi
      rcases hpi with q | q
      · exact ⟨by linarith [q.1], by linarith [q.2.1], by linarith [q.2.2.1],
          by linarith [q.2.2.2]⟩
      · exact ⟨by linarith [q.1], by linarith [q.2.1], by linarith [q.2.2.1],
          by linarith [q.2.2.2]⟩
    · exact e.elim0
    · have := hX0 j
      have := hu k'
      have := hX1 k'
      have := hv k'
      have := hY1 k'
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨C, h1, h2, h3, h4, h5, h6, fun i => (hgate i).trans (h6 i), hin, ?_, h8, hbox, ?_,
    h10, exists_uniform_sep_closed lab C _ h1 (fun j => isClosed_rect _ _ _ _) hCrect h4⟩
  · intro a j hne
    rw [Set.disjoint_left]
    intro p hpC hps
    exact Set.disjoint_left.1 (h5 a (lab j) hne) hpC (h6 j (hgate j (hin a j ⟨hpC, hps⟩)))
  · intro a p hp
    rcases h9 a p hp with h | ⟨e, -, -⟩ | h
    · exact Or.inl h
    · exact e.elim0
    · exact Or.inr h

/-- If the sub-word of the `core` terminals is non-alternating and every other terminal is
anchored to a core terminal of its own label, with only terminals of that label between them
in slot order, then the whole slot word is non-alternating. -/
lemma nonAlternating_of_anchored {L : Type*} {n : ℕ} (lab : Fin n → L) (core : Fin n → Prop)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hanch : ∀ e, ¬ core e → ∃ g, core g ∧ lab g = lab e ∧
      ∀ t, (e < t ∧ t < g) ∨ (g < t ∧ t < e) → lab t = lab e) :
    NonAlternating lab := by
  have key : ∀ t, ∃ g, core g ∧ lab g = lab t ∧
      ∀ s, (t < s ∧ s < g) ∨ (g < s ∧ s < t) → lab s = lab t := by
    intro t
    by_cases ht : core t
    · refine ⟨t, ht, rfl, ?_⟩
      intro s hs
      rcases hs with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact absurd (a1.trans a2) (lt_irrefl _)
      · exact absurd (a1.trans a2) (lt_irrefl _)
    · exact hanch t ht
  choose φ hφc hφl hφb using key
  have mono : ∀ s t, s < t → lab s ≠ lab t → φ s < φ t := by
    intro s t hst hne
    have a1 : φ s < t := by
      by_contra hc
      have hc' : t < φ s := lt_of_le_of_ne (not_lt.1 hc)
        (fun e => hne ((hφl s).symm.trans (congrArg lab e.symm)))
      exact hne (hφb s t (Or.inl ⟨hst, hc'⟩)).symm
    by_contra hc
    have hc' : φ t < φ s := lt_of_le_of_ne (not_lt.1 hc)
      (fun e => hne (((hφl s).symm.trans (congrArg lab e.symm)).trans (hφl t)))
    exact hne ((hφl s).symm.trans (hφb t (φ s) (Or.inr ⟨hc', a1⟩)))
  intro i j k l hij hjk hkl e1 e2
  by_contra hne
  have hjk' : lab j ≠ lab k := fun e => hne (e1.trans e.symm)
  have hkl' : lab k ≠ lab l := fun e => hne (e1.trans (e.trans e2.symm))
  have key2 := hcore (φ i) (φ j) (φ k) (φ l) (hφc i) (hφc j) (hφc k) (hφc l)
    (mono i j hij hne) (mono j k hjk hjk') (mono k l hkl hkl')
    (((hφl i).trans e1).trans (hφl k).symm) (((hφl j).trans e2).trans (hφl l).symm)
  exact hne (((hφl i).symm.trans key2).trans (hφl j))

/-- **Final routing theorem for the glue construction: geometric hypotheses only.**

Data.  `D = rect X0 X1 Y0 Y1`.  Terminals `i : Fin n`, listed by increasing slot abscissa
`x i`, with labels `lab i`.  Terminal `i` owns the obstacle `tOb … i`: a half-infinite strip
(upward if `isB i`, rightward otherwise) or, when `fin i`, an interior box; its gate
`tGate … i` is the segment of half-width `w` on the lower (resp. left) face of the obstacle.
`core i` marks the boundary gates (and one chosen box for a label without boundary gate).
Forbidden rectangles `rect (fa j) (fb j) (fc j) (fd j)`, `j : Fin k`.

Hypotheses (all numeric): slots are `> 2w` apart; the word of the core terminals is
non-alternating and every other terminal sits next to a core terminal of its own label
(`hanch`); `hcross`, `hOb`, `hRect` say that the L-channel of each terminal (column over its
slot, arm at height `v i`) is free; `hv`, `hvr`, `hrectY` put the bus line `y = Y` below all
obstacles; `hX0 … hY1` put everything inside `D`.

Conclusion: corridors `C a`, one per label: finite unions of non-degenerate rectangles with
connected interior, inside `D`, pairwise at a uniform positive distance, each containing the
channels (collars) and gates of its terminals, meeting an obstacle only in the gate of an
obstacle of its own label, disjoint from the forbidden set and at a uniform positive distance
from the forbidden rectangles.  No lead or path is assumed. -/
theorem routing_for_glue {L : Type*} {n k : ℕ} (lab : Fin n → L)
    (isB fin core : Fin n → Prop)
    (x u v r len : Fin n → ℝ) (fa fb fc fd : Fin k → ℝ) (w D Y X0 X1 Y0 Y1 : ℝ)
    (hw : 0 < w) (hD : 0 < D)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hanch : ∀ e, ¬ core e → ∃ g, core g ∧ lab g = lab e ∧
      ∀ t, (e < t ∧ t < g) ∨ (g < t ∧ t < e) → lab t = lab e)
    (hv : ∀ i, Y < v i - w) (hvr : ∀ i, ¬ isB i → Y < v i - r i) (hu : ∀ i, x i + w ≤ u i)
    (hBu : ∀ i, isB i → u i = x i + w) (hAu : ∀ i, ¬ isB i → x i + w < u i)
    (hcross : ∀ i j : Fin n, i < j → lab i ≠ lab j → u i < x j - w ∨ v j + 2 * w < v i)
    (hOb : ∀ i j : Fin n, i ≠ j →
      (isB j → u i < x j - r j ∨ x j + r j < x i - w ∨ v i < v j ∨
        (fin j ∧ v j + w + len j < v i - w ∧ x i + w < x j - r j)) ∧
      (¬ isB j → (x i + w < u j ∨ v i + w < v j - r j ∨ (fin j ∧ u j + len j < x i - w)) ∧
        (u i < u j ∨ v i + w < v j - r j ∨ v j + r j < v i - w ∨
          (fin j ∧ u j + len j < x i - w))))
    (hRect : ∀ (i : Fin n) (j : Fin k),
      (fb j < x i - w ∨ x i + w < fa j ∨ v i + w < fc j) ∧
      (fb j < x i - w ∨ u i < fa j ∨ fd j < v i - w ∨ v i + w < fc j))
    (hrectY : ∀ j, Y < fc j)
    (hX0 : ∀ i, X0 ≤ x i - w) (hX1 : ∀ i, u i ≤ X1) (hY0 : Y0 ≤ Y - D)
    (hY1 : ∀ i, v i + w ≤ Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lLead x u v w Y i ⊆ C (lab i)) ∧
      (∀ i, tGate isB x u v w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ tOb isB fin x u v r len w j ⊆ tGate isB x u v w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (tOb isB fin x u v r len w j)) ∧
      (∀ a, Disjoint (C a) (glueForbidden isB fin x u v r len w fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lLead x u v w Y i) ∨ p ∈ busRegion x w D Y) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) :=
  channel_routing lab isB fin x u v r len fa fb fc fd w D Y X0 X1 Y0 Y1 hw hD hx
    (nonAlternating_of_anchored lab core hcore hanch) hv hvr hu hBu hAu hcross
    (fun i j hij => lLead_disjoint_tOb (hu i) (hOb i j hij).1 (hOb i j hij).2)
    (fun i j => lLead_disjoint_rect
      ((hRect i j).1.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h))
        (fun h => Or.inr (Or.inr (Or.inl h)))))
      (hRect i j).2)
    hrectY hX0 hX1 hY0 hY1

/-- The hypotheses of `routing_for_glue` are consistent: one upward strip with its bottom gate
and one interior box with a gate on its left face, both of the same label. -/
example : ∃ C : Unit → Set (ℝ × ℝ), ∀ a, Fat (C a) ∧ IsConnected (C a) := by
  obtain ⟨C, -, h2, h3, -⟩ := routing_for_glue (k := 0) (fun _ : Fin 2 => ())
    (fun i => i = 0) (fun i => i = 1) (fun i => i = 0)
    ![0, 5] ![1 / 2, 20] ![10, 5] (fun _ => 1) (fun _ => 3)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (1 / 2) 1 0 (-1) 20 (-1) 11 (by norm_num) (by norm_num)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun e _ => ⟨0, rfl, rfl, fun _ _ => rfl⟩)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i _; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i hi; subst hi; norm_num)
    (by intro i hi; fin_cases i <;> simp at hi ⊢ <;> norm_num)
    (fun i j _ h => absurd rfl h)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num)
    (fun i j => j.elim0) (fun j => j.elim0)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by norm_num) (by intro i; fin_cases i <;> norm_num)
  exact ⟨C, fun a => ⟨h2 a, h3 a ⟨0, rfl⟩⟩⟩

/- -/

lemma abs_fst_le_dist (p q : ℝ × ℝ) : |p.1 - q.1| ≤ dist p q := by
  rw [Prod.dist_eq, Real.dist_eq]
  exact le_max_left _ _

lemma abs_snd_le_dist (p q : ℝ × ℝ) : |p.2 - q.2| ≤ dist p q := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact le_max_right _ _

lemma dist_le_of_coords {p q : ℝ × ℝ} {s : ℝ} (h1 : |p.1 - q.1| ≤ s) (h2 : |p.2 - q.2| ≤ s) :
    dist p q ≤ s := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le h1 h2

lemma lt_dist_of_fst {p q : ℝ × ℝ} {r : ℝ} (h : p.1 + r < q.1 ∨ q.1 + r < p.1) :
    r < dist p q := by
  refine lt_of_lt_of_le (lt_abs.2 ?_) (abs_fst_le_dist p q)
  rcases h with h | h
  · right; linarith
  · left; linarith

lemma lt_dist_of_snd {p q : ℝ × ℝ} {r : ℝ} (h : p.2 + r < q.2 ∨ q.2 + r < p.2) :
    r < dist p q := by
  refine lt_of_lt_of_le (lt_abs.2 ?_) (abs_snd_le_dist p q)
  rcases h with h | h
  · right; linarith
  · left; linarith

section Finger

variable {n : ℕ} (core : Fin n → Prop) (x : Fin n → ℝ) (w Y0 κ0 ρ0 XL XR Yb : ℝ)
  (K Lam : Fin n → Set (ℝ × ℝ)) (Arch : Fin n → ℝ → ℝ → Set (ℝ × ℝ)) (F : Set (ℝ × ℝ))

/-- Static data of the poles.  The terminals `j` with `¬ core j` are interior boxes.  `K j` is
the box together with its lead, `Lam j ⊆ K j` the lead (it stands on the line `y = Y0` over
the slot `[x j - w, x j + w]`), and `Arch j s s'` is an arch around `K j` at distance between
`s` and `s'`, with feet `[x j - w - s', x j - w - s]` and `[x j + w + s, x j + w + s']` on the
line `y = Y0`.  Different boxes are more than `2 ρ0` apart; `F` is the forbidden set. -/
structure PoleSys : Prop where
  hw : 0 < w
  hκ0 : 0 < κ0
  hρ0 : 0 < ρ0
  hρκ : ρ0 ≤ κ0
  hxB : ∀ j j', ¬ core j → ¬ core j' → j ≠ j' →
    x j + 2 * w + 2 * ρ0 < x j' ∨ x j' + 2 * w + 2 * ρ0 < x j
  hXB : ∀ j, ¬ core j → XL ≤ x j - w - ρ0 ∧ x j + w + ρ0 ≤ XR
  hLamK : ∀ j, ¬ core j → Lam j ⊆ K j
  hLamru : ∀ j, ¬ core j → IsRectUnion (Lam j)
  hLamfat : ∀ j, ¬ core j → Fat (Lam j)
  hLamstub : ∀ j, ¬ core j → rect (x j - w) (x j + w) Y0 (Y0 + κ0) ⊆ Lam j
  hLamF : ∀ j, ¬ core j → Disjoint (Lam j) F
  hKbase : ∀ j, ¬ core j → ∀ p ∈ K j,
    Y0 ≤ p.2 ∧ (p.2 ≤ Y0 + κ0 → x j - w ≤ p.1 ∧ p.1 ≤ x j + w)
  hKK : ∀ j j', ¬ core j → ¬ core j' → j ≠ j' → ∀ p ∈ K j, ∀ q ∈ K j', 2 * ρ0 < dist p q
  hAru : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ0 → IsRectUnion (Arch j s s')
  hAfat : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ0 → Fat (Arch j s s')
  hAfootL : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ0 →
    rect (x j - w - s') (x j - w - s) Y0 (Y0 + κ0) ⊆ Arch j s s'
  hAfootR : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ0 →
    rect (x j + w + s) (x j + w + s') Y0 (Y0 + κ0) ⊆ Arch j s s'
  hAbase : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ0 → ∀ p ∈ Arch j s s',
    Y0 ≤ p.2 ∧ (p.2 ≤ Y0 + κ0 →
      (x j - w - s' ≤ p.1 ∧ p.1 ≤ x j - w - s) ∨ (x j + w + s ≤ p.1 ∧ p.1 ≤ x j + w + s'))
  hAnear : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ0 → ∀ p ∈ Arch j s s',
    ∃ q ∈ K j, dist p q ≤ s'
  hAfar : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ0 → ∀ p ∈ Arch j s s',
    ∀ q ∈ K j, s ≤ dist p q
  hAF : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ0 → Disjoint (Arch j s s') F
  hFY : ∀ p ∈ F, Y0 < p.2

/- -/
def hair (j : Fin n) (s s' b1 b2 : ℝ) : Set (ℝ × ℝ) :=
  Arch j s s' ∪ rect (x j - w - s') (x j - w - s) b1 (Y0 + κ0) ∪
    rect (x j + w + s) (x j + w + s') b2 (Y0 + κ0)

/-- Horizontal lane `[a, b] × [z1, z2]` which crosses every pole of `V` strictly between `a`
and `b` by a hairpin of radius `[s, s']`. -/
def lane (V : Finset (Fin n)) (s s' a b z1 z2 : ℝ) : Set (ℝ × ℝ) :=
  {p | a ≤ p.1 ∧ p.1 ≤ b ∧ z1 ≤ p.2 ∧ p.2 ≤ z2 ∧
      ∀ j ∈ V, p.1 ≤ x j - w - s ∨ x j + w + s ≤ p.1} ∪
    ⋃ j ∈ {j : Fin n | j ∈ V ∧ a < x j ∧ x j < b}, hair x w Y0 κ0 Arch j s s' z1 z1

/-- The region where the finger moves take place. -/
def fingerRegion : Set (ℝ × ℝ) :=
  {p | (∃ j, ¬ core j ∧ ∃ q ∈ K j, dist p q ≤ ρ0) ∨
    (Yb ≤ p.2 ∧ p.2 ≤ Y0 + κ0 ∧ XL ≤ p.1 ∧ p.1 ≤ XR)}

variable {core x w Y0 κ0 ρ0 XL XR Yb K Lam Arch F}

lemma mem_lane {V : Finset (Fin n)} {s s' a b z1 z2 : ℝ} {p : ℝ × ℝ} :
    p ∈ lane x w Y0 κ0 Arch V s s' a b z1 z2 ↔
      (a ≤ p.1 ∧ p.1 ≤ b ∧ z1 ≤ p.2 ∧ p.2 ≤ z2 ∧
        ∀ j ∈ V, p.1 ≤ x j - w - s ∨ x j + w + s ≤ p.1) ∨
      ∃ j, (j ∈ V ∧ a < x j ∧ x j < b) ∧ p ∈ hair x w Y0 κ0 Arch j s s' z1 z1 := by
  unfold lane
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · obtain ⟨j, hj, hp⟩ := Set.mem_iUnion₂.1 h
      exact Or.inr ⟨j, hj, hp⟩
  · rintro (h | ⟨j, hj, hp⟩)
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hj, hp⟩)

lemma hair_ru (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j : Fin n} (hj : ¬ core j)
    {s s' b1 b2 : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ ρ0) (hb1 : b1 ≤ Y0)
    (hb2 : b2 ≤ Y0) : IsRectUnion (hair x w Y0 κ0 Arch j s s' b1 b2) := by
  have := hS.hκ0
  exact ((hS.hAru j hj s s' hs hss hs').union
    (isRectUnion_rect (by linarith) (by linarith))).union
    (isRectUnion_rect (by linarith) (by linarith))

lemma hair_fat (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j : Fin n} (hj : ¬ core j)
    {s s' b1 b2 : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ ρ0) (hb1 : b1 ≤ Y0)
    (hb2 : b2 ≤ Y0) : Fat (hair x w Y0 κ0 Arch j s s' b1 b2) := by
  have hκ := hS.hκ0
  have h1 : Fat (Arch j s s' ∪ rect (x j - w - s') (x j - w - s) b1 (Y0 + κ0)) := by
    refine (hS.hAfat j hj s s' hs hss hs').union (fat_rect (by linarith) (by linarith))
      ⟨(x j - w - (s + s') / 2, Y0 + κ0 / 2), ?_, ?_⟩
    · refine interior_mono (hS.hAfootL j hj s s' hs hss hs') (mem_interior_rect.2 ?_)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · refine mem_interior_rect.2 ?_
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  refine h1.union (fat_rect (by linarith) (by linarith))
    ⟨(x j + w + (s + s') / 2, Y0 + κ0 / 2), ?_, ?_⟩
  · refine interior_mono Set.subset_union_left
      (interior_mono (hS.hAfootR j hj s s' hs hss hs') (mem_interior_rect.2 ?_))
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · refine mem_interior_rect.2 ?_
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith

/-- A point of a hairpin is in the arch, or below `Y0` in one of the two risers. -/
lemma hair_cases (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j : Fin n} (hj : ¬ core j)
    {s s' b1 b2 : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ ρ0) {p : ℝ × ℝ}
    (hp : p ∈ hair x w Y0 κ0 Arch j s s' b1 b2) :
    p ∈ Arch j s s' ∨ (p.2 ≤ Y0 ∧
      ((x j - w - s' ≤ p.1 ∧ p.1 ≤ x j - w - s ∧ b1 ≤ p.2) ∨
        (x j + w + s ≤ p.1 ∧ p.1 ≤ x j + w + s' ∧ b2 ≤ p.2))) := by
  rcases hp with (hA | hL) | hR
  · exact Or.inl hA
  · rw [mem_rect] at hL
    by_cases h : p.2 ≤ Y0
    · exact Or.inr ⟨h, Or.inl ⟨hL.1, hL.2.1, hL.2.2.1⟩⟩
    · exact Or.inl (hS.hAfootL j hj s s' hs hss hs'
        (mem_rect.2 ⟨hL.1, hL.2.1, (not_le.1 h).le, hL.2.2.2⟩))
  · rw [mem_rect] at hR
    by_cases h : p.2 ≤ Y0
    · exact Or.inr ⟨h, Or.inr ⟨hR.1, hR.2.1, hR.2.2.1⟩⟩
    · exact Or.inl (hS.hAfootR j hj s s' hs hss hs'
        (mem_rect.2 ⟨hR.1, hR.2.1, (not_le.1 h).le, hR.2.2.2⟩))

/-- A point below `Y0 + κ0` outside the strip of radius `r` of the pole `j` is more than `r`
away from `K j`. -/
lemma far_of_low (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j : Fin n} (hj : ¬ core j)
    {p : ℝ × ℝ} {r : ℝ} (hr : r ≤ ρ0) (hp2 : p.2 ≤ Y0)
    (hp1 : p.1 < x j - w - r ∨ x j + w + r < p.1) : ∀ q ∈ K j, r < dist p q := by
  intro q hq
  obtain ⟨h1, h2⟩ := hS.hKbase j hj q hq
  by_cases h : q.2 ≤ Y0 + κ0
  · obtain ⟨h3, h4⟩ := h2 h
    refine lt_dist_of_fst ?_
    rcases hp1 with hp1 | hp1
    · left; linarith
    · right; linarith
  · refine lt_dist_of_snd (Or.inl ?_)
    have := hS.hρκ
    linarith

/-- Coordinates of the points of a hairpin that lie below `Y0 + κ0`. -/
lemma hair_low (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j : Fin n} (hj : ¬ core j)
    {s s' b1 b2 : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ ρ0) {p : ℝ × ℝ}
    (hp : p ∈ hair x w Y0 κ0 Arch j s s' b1 b2) (hp2 : p.2 ≤ Y0 + κ0) :
    (x j - w - s' ≤ p.1 ∧ p.1 ≤ x j - w - s) ∨ (x j + w + s ≤ p.1 ∧ p.1 ≤ x j + w + s') := by
  rcases hair_cases hS hj hs hss hs' hp with hA | ⟨-, h | h⟩
  · exact (hS.hAbase j hj s s' hs hss hs' p hA).2 hp2
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr ⟨h.1, h.2.1⟩

lemma hair_ge (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j : Fin n} (hj : ¬ core j)
    {s s' b1 b2 c : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ ρ0) (hc : c ≤ Y0)
    (hc1 : c ≤ b1) (hc2 : c ≤ b2) {p : ℝ × ℝ}
    (hp : p ∈ hair x w Y0 κ0 Arch j s s' b1 b2) : c ≤ p.2 := by
  rcases hair_cases hS hj hs hss hs' hp with hA | ⟨-, h | h⟩
  · exact hc.trans (hS.hAbase j hj s s' hs hss hs' p hA).1
  · exact hc1.trans h.2.2
  · exact hc2.trans h.2.2

lemma hair_notF (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j : Fin n} (hj : ¬ core j)
    {s s' b1 b2 : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ ρ0) {p : ℝ × ℝ}
    (hp : p ∈ hair x w Y0 κ0 Arch j s s' b1 b2) : p ∉ F := by
  intro hF
  rcases hair_cases hS hj hs hss hs' hp with hA | ⟨h, -⟩
  · exact Set.disjoint_left.1 (hS.hAF j hj s s' hs hss hs') hA hF
  · have := hS.hFY p hF
    linarith

/-- A hairpin of radius `[s, s']` over the pole `j` stays more than `r` away from every box
`K j'`, for `r < s`. -/
lemma hair_far (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j j' : Fin n}
    (hj : ¬ core j) (hj' : ¬ core j') {s s' b1 b2 r : ℝ} (hs : 0 < s) (hss : s < s')
    (hs' : s' ≤ ρ0) (hr : r < s) {p : ℝ × ℝ} (hp : p ∈ hair x w Y0 κ0 Arch j s s' b1 b2) :
    ∀ q ∈ K j', r < dist p q := by
  have hw := hS.hw
  rcases hair_cases hS hj hs hss hs' hp with hA | ⟨h2, h⟩
  · intro q hq
    by_cases e : j = j'
    · subst e
      exact lt_of_lt_of_le hr (hS.hAfar j hj s s' hs hss hs' p hA q hq)
    · obtain ⟨q0, hq0, hd⟩ := hS.hAnear j hj s s' hs hss hs' p hA
      have h1 := hS.hKK j j' hj hj' e q0 hq0 q hq
      have h3 := dist_triangle q0 p q
      rw [dist_comm q0 p] at h3
      linarith
  · refine far_of_low hS hj' (by linarith) h2 ?_
    by_cases e : j = j'
    · subst e
      rcases h with h | h
      · left; linarith [h.2.1]
      · right; linarith [h.1]
    · rcases hS.hxB j j' hj hj' e with h3 | h3
      · left
        rcases h with h | h
        · linarith [h.2.1]
        · linarith [h.2.1]
      · right
        rcases h with h | h
        · linarith [h.1]
        · linarith [h.1]

/-- Below `Y0 + κ0` a hairpin of radius `[s, s']` over `j` stays outside the strip of radius
`r < s` of every pole. -/
lemma hair_strip (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j j' : Fin n}
    (hj : ¬ core j) (hj' : ¬ core j') {s s' b1 b2 r : ℝ} (hs : 0 < s) (hss : s < s')
    (hs' : s' ≤ ρ0) (hr : r < s) {p : ℝ × ℝ} (hp : p ∈ hair x w Y0 κ0 Arch j s s' b1 b2)
    (hp2 : p.2 ≤ Y0 + κ0) : p.1 < x j' - w - r ∨ x j' + w + r < p.1 := by
  have hw := hS.hw
  have h := hair_low hS hj hs hss hs' hp hp2
  by_cases e : j = j'
  · subst e
    rcases h with h | h
    · left; linarith [h.2]
    · right; linarith [h.1]
  · rcases hS.hxB j j' hj hj' e with h3 | h3
    · left
      rcases h with h | h
      · linarith [h.2]
      · linarith [h.2]
    · right
      rcases h with h | h
      · linarith [h.1]
      · linarith [h.1]

lemma hair_region (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {j : Fin n}
    (hj : ¬ core j) {s s' b1 b2 : ℝ} (hs : 0 < s) (hss : s < s') (hs' : s' ≤ ρ0)
    (hb1 : Yb ≤ b1) (hb2 : Yb ≤ b2) {p : ℝ × ℝ}
    (hp : p ∈ hair x w Y0 κ0 Arch j s s' b1 b2) :
    p ∈ fingerRegion core Y0 κ0 ρ0 XL XR Yb K := by
  have hw := hS.hw
  have hκ := hS.hκ0
  obtain ⟨hx1, hx2⟩ := hS.hXB j hj
  rcases hair_cases hS hj hs hss hs' hp with hA | ⟨h2, h⟩
  · obtain ⟨q, hq, hd⟩ := hS.hAnear j hj s s' hs hss hs' p hA
    exact Or.inl ⟨j, hj, q, hq, hd.trans hs'⟩
  · rcases h with h | h
    · exact Or.inr ⟨hb1.trans h.2.2, by linarith, by linarith [h.1], by linarith [h.2.1]⟩
    · exact Or.inr ⟨hb2.trans h.2.2, by linarith, by linarith [h.1], by linarith [h.2.1]⟩

lemma lane_eq_rect {V : Finset (Fin n)} {s s' a b z1 z2 : ℝ} (hw : 0 < w) (hs : 0 < s)
    (hsρ : s ≤ ρ0) (hV : ∀ j ∈ V, x j + w + ρ0 ≤ a ∨ b ≤ x j - w - ρ0) :
    lane x w Y0 κ0 Arch V s s' a b z1 z2 = rect a b z1 z2 := by
  ext p
  rw [mem_lane, mem_rect]
  constructor
  · rintro (⟨h1, h2, h3, h4, -⟩ | ⟨j, ⟨hj, ha, hb⟩, -⟩)
    · exact ⟨h1, h2, h3, h4⟩
    · exfalso
      rcases hV j hj with h | h <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine Or.inl ⟨h1, h2, h3, h4, ?_⟩
    intro j hj
    rcases hV j hj with h | h
    · right; linarith
    · left; linarith

/-- A lane is a fat finite union of rectangles. -/
lemma lane_ok (hS : PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F) {s s' r z1 z2 : ℝ}
    (hs : 0 < s) (hss : s < s') (hr : s' ≤ r) (hrρ : r ≤ ρ0) (hz : z1 < z2) (hz2 : z2 ≤ Y0) :
    ∀ (N : ℕ) (V : Finset (Fin n)) (a b : ℝ), V.card = N → a < b → (∀ j ∈ V, ¬ core j) →
      (∀ j ∈ V, x j + w + r ≤ a ∨ b ≤ x j - w - r ∨
        (a ≤ x j - w - r ∧ x j + w + r ≤ b)) →
      IsRectUnion (lane x w Y0 κ0 Arch V s s' a b z1 z2) ∧
        Fat (lane x w Y0 κ0 Arch V s s' a b z1 z2) := by
  have hw := hS.hw
  have hρ := hS.hρ0
  have hκ := hS.hκ0
  have hs' : s' ≤ ρ0 := hr.trans hrρ
  intro N
  induction N with
  | zero =>
    intro V a b hc hab hVc hV
    rw [Finset.card_eq_zero] at hc
    subst hc
    rw [lane_eq_rect (ρ0 := r) hw hs (hss.le.trans hr) (by simp)]
    exact ⟨isRectUnion_rect hab hz, fat_rect hab hz⟩
  | succ N ih =>
    intro V a b hc hab hVc hV
    by_cases hin : ∃ j ∈ V, a < x j ∧ x j < b
    · classical
      obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image
        (V.filter (fun j => a < x j ∧ x j < b)) x
        (by obtain ⟨j, hj, h⟩ := hin; exact ⟨j, Finset.mem_filter.2 ⟨hj, h⟩⟩)
      rw [Finset.mem_filter] at hj0
      obtain ⟨hj0V, hj0a, hj0b⟩ := hj0
      have hj0c := hVc j0 hj0V
      have hin0 : a ≤ x j0 - w - r ∧ x j0 + w + r ≤ b := by
        rcases hV j0 hj0V with h | h | h
        · linarith
        · linarith
        · exact h
      have key : ∀ j ∈ V, j ≠ j0 → a < x j → x j < b → x j0 + 2 * w + 2 * ρ0 < x j := by
        intro j hj e ha hb
        have h1 := hmin j (Finset.mem_filter.2 ⟨hj, ha, hb⟩)
        rcases hS.hxB j0 j hj0c (hVc j hj) (Ne.symm e) with h | h
        · exact h
        · linarith
      have hdec : lane x w Y0 κ0 Arch V s s' a b z1 z2 =
          rect a (x j0 - w - s) z1 z2 ∪ hair x w Y0 κ0 Arch j0 s s' z1 z1 ∪
            lane x w Y0 κ0 Arch (V.erase j0) s s' (x j0 + w + s) b z1 z2 := by
        ext p
        simp only [Set.mem_union]
        rw [mem_lane, mem_lane, mem_rect]
        constructor
        · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨j, ⟨hj, ha, hb⟩, hp⟩)
          · rcases h5 j0 hj0V with h | h
            · exact Or.inl (Or.inl ⟨h1, h, h3, h4⟩)
            · exact Or.inr (Or.inl ⟨h, h2, h3, h4,
                fun j hj => h5 j (Finset.mem_of_mem_erase hj)⟩)
          · by_cases e : j = j0
            · subst e
              exact Or.inl (Or.inr hp)
            · have := key j hj e ha hb
              exact Or.inr (Or.inr ⟨j, ⟨Finset.mem_erase.2 ⟨e, hj⟩, by linarith, hb⟩, hp⟩)
        · rintro ((⟨h1, h2, h3, h4⟩ | hp) | (⟨h1, h2, h3, h4, h5⟩ | ⟨j, ⟨hj, ha, hb⟩, hp⟩))
          · refine Or.inl ⟨h1, by linarith, h3, h4, ?_⟩
            intro j hj
            by_cases e : j = j0
            · subst e
              exact Or.inl h2
            · rcases hV j hj with h | h | h
              · right; linarith
              · left; linarith
              · have := key j hj e (by linarith) (by linarith)
                left; linarith
          · exact Or.inr ⟨j0, ⟨hj0V, hj0a, hj0b⟩, hp⟩
          · refine Or.inl ⟨by linarith, h2, h3, h4, ?_⟩
            intro j hj
            by_cases e : j = j0
            · subst e
              exact Or.inr h1
            · exact h5 j (Finset.mem_erase.2 ⟨e, hj⟩)
          · exact Or.inr ⟨j, ⟨Finset.mem_of_mem_erase hj, by linarith, hb⟩, hp⟩
      have hV' : ∀ j ∈ V.erase j0, x j + w + r ≤ x j0 + w + s ∨ b ≤ x j - w - r ∨
          (x j0 + w + s ≤ x j - w - r ∧ x j + w + r ≤ b) := by
        intro j hj
        obtain ⟨e, hjV⟩ := Finset.mem_erase.1 hj
        rcases hV j hjV with h | h | h
        · left; linarith
        · right; left; exact h
        · have := key j hjV e (by linarith) (by linarith)
          right; right; exact ⟨by linarith, h.2⟩
      obtain ⟨ih1, ih2⟩ := ih (V.erase j0) (x j0 + w + s) b
        (by rw [Finset.card_erase_of_mem hj0V, hc]; simp) (by linarith)
        (fun j hj => hVc j (Finset.mem_of_mem_erase hj)) hV'
      have hsub : rect (x j0 + w + s) (x j0 + w + s') z1 z2 ⊆
          lane x w Y0 κ0 Arch (V.erase j0) s s' (x j0 + w + s) b z1 z2 := by
        intro p hp
        rw [mem_rect] at hp
        refine mem_lane.2 (Or.inl ⟨hp.1, by linarith [hp.2.1], hp.2.2.1, hp.2.2.2, ?_⟩)
        intro j hj
        rcases hV' j hj with h | h | h
        · right; linarith [hp.1]
        · left; linarith [hp.2.1]
        · left; linarith [hp.2.1]
      rw [hdec]
      refine ⟨((isRectUnion_rect (by linarith) hz).union
        (hair_ru hS hj0c hs hss hs' (by linarith) (by linarith))).union ih1, ?_⟩
      have f1 : Fat (rect a (x j0 - w - s) z1 z2 ∪ hair x w Y0 κ0 Arch j0 s s' z1 z1) := by
        refine (fat_rect (by linarith) hz).union
          (hair_fat hS hj0c hs hss hs' (by linarith) (by linarith))
          ⟨(x j0 - w - (s + s') / 2, (z1 + z2) / 2), ?_, ?_⟩
        · refine mem_interior_rect.2 ?_
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
        · have hsub1 : rect (x j0 - w - s') (x j0 - w - s) z1 (Y0 + κ0) ⊆
              hair x w Y0 κ0 Arch j0 s s' z1 z1 := fun p hp => Or.inl (Or.inr hp)
          refine interior_mono hsub1 (mem_interior_rect.2 ?_)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      refine f1.union ih2 ⟨(x j0 + w + (s + s') / 2, (z1 + z2) / 2), ?_, ?_⟩
      · have hsub2 : rect (x j0 + w + s) (x j0 + w + s') z1 (Y0 + κ0) ⊆
            rect a (x j0 - w - s) z1 z2 ∪ hair x w Y0 κ0 Arch j0 s s' z1 z1 :=
          fun p hp => Or.inr (Or.inr hp)
        refine interior_mono hsub2 (mem_interior_rect.2 ?_)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · refine interior_mono hsub (mem_interior_rect.2 ?_)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · have hV0 : ∀ j ∈ V, x j + w + r ≤ a ∨ b ≤ x j - w - r := by
        intro j hj
        rcases hV j hj with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ⟨j, hj, by linarith, by linarith⟩ hin
      rw [lane_eq_rect (ρ0 := r) hw hs (hss.le.trans hr) hV0]
      exact ⟨isRectUnion_rect hab hz, fat_rect hab hz⟩

variable (core x w Y0 κ0 ρ0 XL XR Yb K F)
variable {L : Type*} (lab : Fin n → L)

/-- State of the construction.  `U` is the set of boxes not yet attached, `y = Y` the current
bus line, `ρ` the radius of the tubes still reserved around the boxes of `U`.  The boundary
terminal `c` (`core c`) has the lead `P c`, which ends in the stub
`[xs c - ws c, xs c + ws c] × [Y, Y + κ]`. -/
structure FState (U : Finset (Fin n)) (Y κ ρ : ℝ) (P : Fin n → Set (ℝ × ℝ))
    (xs ws : Fin n → ℝ) : Prop where
  hU : ∀ j ∈ U, ¬ core j
  hρ : 0 < ρ
  hρ0 : ρ ≤ ρ0
  hκ : 0 < κ
  hY : Y ≤ Y0
  hYb : Yb < Y
  hru : ∀ c, core c → IsRectUnion (P c)
  hfat : ∀ c, core c → Fat (P c)
  hws : ∀ c, core c → 0 < ws c
  hstub : ∀ c, core c → rect (xs c - ws c) (xs c + ws c) Y (Y + κ) ⊆ P c
  hbase : ∀ c, core c → ∀ p ∈ P c,
    Y ≤ p.2 ∧ (p.2 ≤ Y + κ → xs c - ws c ≤ p.1 ∧ p.1 ≤ xs c + ws c)
  hdisj : ∀ c c', core c → core c' → lab c ≠ lab c' → Disjoint (P c) (P c')
  hF : ∀ c, core c → Disjoint (P c) F
  hK : ∀ j ∈ U, ∀ c, core c → ∀ p ∈ P c, ∀ q ∈ K j, ρ < dist p q
  hstrip : ∀ j ∈ U, ∀ c, core c → ∀ p ∈ P c, p.2 ≤ Y0 + κ0 →
    p.1 < x j - w - ρ ∨ x j + w + ρ < p.1
  hord : ∀ c c', core c → core c' → c < c' → xs c + ws c < xs c' - ws c'
  hXs : ∀ c, core c → XL ≤ xs c - ws c ∧ xs c + ws c ≤ XR

/-- What a point `p` of the new lead of the terminal `c` has to satisfy with respect to the
previous state. -/
structure Good (U' : Finset (Fin n)) (Y Y' ρ' : ℝ) (P : Fin n → Set (ℝ × ℝ))
    (xs ws : Fin n → ℝ) (c : Fin n) (p : ℝ × ℝ) : Prop where
  notF : p ∉ F
  ge : Y' ≤ p.2
  reg : p ∈ P c ∨ p ∈ fingerRegion core Y0 κ0 ρ0 XL XR Yb K
  far : ∀ j ∈ U', ∀ q ∈ K j, ρ' < dist p q
  strip : ∀ j ∈ U', p.2 ≤ Y0 + κ0 → p.1 < x j - w - ρ' ∨ x j + w + ρ' < p.1
  other : ∀ c', core c' → c' ≠ c → (lab c' ≠ lab c → p ∉ P c') ∧
    ¬ (p.2 < Y ∧ xs c' - ws c' ≤ p.1 ∧ p.1 ≤ xs c' + ws c')

variable {core x w Y0 κ0 ρ0 XL XR Yb K F lab}

local notation "Sys" => PoleSys core x w Y0 κ0 ρ0 XL XR K Lam Arch F
local notation "St" => FState core x w Y0 κ0 ρ0 XL XR Yb K F lab
local notation "Gd" => Good core x w Y0 κ0 ρ0 XL XR Yb K F lab
local notation "Wr" => fingerRegion core Y0 κ0 ρ0 XL XR Yb K

variable {U : Finset (Fin n)} {Y κ ρ : ℝ} {P : Fin n → Set (ℝ × ℝ)} {xs ws : Fin n → ℝ}

/-- The slot of a boundary terminal lies outside the strip of every box not yet attached. -/
lemma FState.slot_out (hS : Sys) (st : St U Y κ ρ P xs ws) {j c : Fin n} (hj : j ∈ U)
    (hc : core c) : xs c + ws c < x j - w - ρ ∨ x j + w + ρ < xs c - ws c := by
  have hws := st.hws c hc
  have hκ := st.hκ
  have hκ0 := hS.hκ0
  have hY := st.hY
  have hw := hS.hw
  have hρ := st.hρ
  have key : ∀ t, xs c - ws c ≤ t → t ≤ xs c + ws c →
      t < x j - w - ρ ∨ x j + w + ρ < t := by
    intro t h1 h2
    exact st.hstrip j hj c hc (t, Y)
      (st.hstub c hc (mem_rect.2 ⟨h1, h2, le_rfl, by dsimp only; linarith⟩))
      (by dsimp only; linarith)
  rcases key (xs c + ws c) (by linarith) le_rfl with h | h
  · exact Or.inl h
  · rcases key (xs c - ws c) le_rfl (by linarith) with h' | h'
    · exfalso
      rcases key (x j) (by linarith) (by linarith) with h'' | h'' <;> linarith
    · exact Or.inr h'

lemma FState.col_cases (st : St U Y κ ρ P xs ws) {c : Fin n} (hc : core c) {Y' : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ rect (xs c - ws c) (xs c + ws c) Y' (Y + κ)) :
    p ∈ P c ∨ (p.2 < Y ∧ Y' ≤ p.2 ∧ xs c - ws c ≤ p.1 ∧ p.1 ≤ xs c + ws c) := by
  rw [mem_rect] at hp
  by_cases h : Y ≤ p.2
  · exact Or.inl (st.hstub c hc (mem_rect.2 ⟨hp.1, hp.2.1, h, hp.2.2.2⟩))
  · exact Or.inr ⟨not_le.1 h, hp.2.2.1, hp.1, hp.2.1⟩

lemma good_old (st : St U Y κ ρ P xs ws) {U' : Finset (Fin n)} (hU' : U' ⊆ U) {Y' ρ' : ℝ}
    (hY' : Y' ≤ Y) (hρ' : ρ' ≤ ρ) {c : Fin n} (hc : core c) {p : ℝ × ℝ} (hp : p ∈ P c) :
    Gd U' Y Y' ρ' P xs ws c p where
  notF := fun h => Set.disjoint_left.1 (st.hF c hc) hp h
  ge := hY'.trans (st.hbase c hc p hp).1
  reg := Or.inl hp
  far := fun j hj q hq => lt_of_le_of_lt hρ' (st.hK j (hU' hj) c hc p hp q hq)
  strip := fun j hj h => by
    rcases st.hstrip j (hU' hj) c hc p hp h with h1 | h1
    · left; linarith
    · right; linarith
  other := fun c' hc' _ =>
    ⟨fun hne h => Set.disjoint_left.1 (st.hdisj c' c hc' hc hne) h hp, fun h => by
      have := (st.hbase c hc p hp).1
      linarith [h.1]⟩

lemma good_slab (hS : Sys) (st : St U Y κ ρ P xs ws) {U' : Finset (Fin n)} (hU' : U' ⊆ U)
    {Y' ρ' s : ℝ} (hYb : Yb ≤ Y') (hρs : ρ' < s) (hsρ : s ≤ ρ0) {c : Fin n} {p : ℝ × ℝ}
    (h1 : Y' ≤ p.2) (h2 : p.2 < Y) (h3 : XL ≤ p.1) (h4 : p.1 ≤ XR)
    (hav : ∀ j ∈ U', p.1 ≤ x j - w - s ∨ x j + w + s ≤ p.1)
    (hsl : ∀ c', core c' → c' ≠ c → p.1 < xs c' - ws c' ∨ xs c' + ws c' < p.1) :
    Gd U' Y Y' ρ' P xs ws c p where
  notF := fun h => by
    have := hS.hFY p h
    have := st.hY
    linarith
  ge := h1
  reg := Or.inr (Or.inr ⟨hYb.trans h1, by have := st.hY; have := hS.hκ0; linarith, h3, h4⟩)
  far := fun j hj => far_of_low hS (st.hU j (hU' hj)) (by linarith)
    (by have := st.hY; linarith) (by
      rcases hav j hj with h | h
      · left; linarith
      · right; linarith)
  strip := fun j hj _ => by
    rcases hav j hj with h | h
    · left; linarith
    · right; linarith
  other := fun c' hc' hne =>
    ⟨fun _ h => by
      have := (st.hbase c' hc' p h).1
      linarith, fun h => by
      rcases hsl c' hc' hne with h' | h' <;> linarith [h.2.1, h.2.2]⟩

lemma good_hair (hS : Sys) (st : St U Y κ ρ P xs ws) {U' : Finset (Fin n)} (hU' : U' ⊆ U)
    {Y' ρ' s s' b1 b2 : ℝ} (hYb : Yb ≤ Y') (hY' : Y' ≤ Y) (hρ' : 0 < ρ') (hρs : ρ' < s)
    (hss : s < s') (hs' : s' ≤ ρ) (hb1 : Y' ≤ b1) (hb2 : Y' ≤ b2) {j : Fin n} (hj : j ∈ U)
    {c : Fin n} {p : ℝ × ℝ} (hp : p ∈ hair x w Y0 κ0 Arch j s s' b1 b2) :
    Gd U' Y Y' ρ' P xs ws c p := by
  have hjc := st.hU j hj
  have hs : 0 < s := by linarith
  have hs0 : s' ≤ ρ0 := hs'.trans st.hρ0
  have hw := hS.hw
  have hκ0 := hS.hκ0
  have hY := st.hY
  refine ⟨hair_notF hS hjc hs hss hs0 hp, hair_ge hS hjc hs hss hs0 (hY'.trans hY) hb1 hb2 hp,
    Or.inr (hair_region hS hjc hs hss hs0 (hYb.trans hb1) (hYb.trans hb2) hp),
    fun j' hj' => hair_far hS hjc (st.hU j' (hU' hj')) hs hss hs0 hρs hp,
    fun j' hj' h => hair_strip hS hjc (st.hU j' (hU' hj')) hs hss hs0 hρs hp h, ?_⟩
  intro c' hc' _
  constructor
  · intro _ h
    rcases hair_cases hS hjc hs hss hs0 hp with hA | ⟨h2, hx⟩
    · obtain ⟨q, hq, hd⟩ := hS.hAnear j hjc s s' hs hss hs0 p hA
      have := st.hK j hj c' hc' p h q hq
      linarith
    · rcases st.hstrip j hj c' hc' p h (by linarith) with h' | h' <;>
        rcases hx with hx | hx <;> linarith [hx.1, hx.2.1]
  · intro h
    rcases hair_cases hS hjc hs hss hs0 hp with hA | ⟨h2, hx⟩
    · have := (hS.hAbase j hjc s s' hs hss hs0 p hA).1
      linarith [h.1]
    · rcases st.slot_out hS hj hc' with h' | h' <;>
        rcases hx with hx | hx <;> linarith [hx.1, hx.2.1, h.2.1, h.2.2]

lemma good_lam (hS : Sys) (st : St U Y κ ρ P xs ws) {U' : Finset (Fin n)} (hU' : U' ⊆ U)
    {Y' ρ' : ℝ} (hY' : Y' ≤ Y) (hρ' : ρ' ≤ ρ) {i : Fin n} (hi : i ∈ U) (hiU' : i ∉ U')
    {c : Fin n} {p : ℝ × ℝ} (hp : p ∈ Lam i) : Gd U' Y Y' ρ' P xs ws c p := by
  have hic := st.hU i hi
  have hpK := hS.hLamK i hic hp
  have base := hS.hKbase i hic p hpK
  have hw := hS.hw
  have hρ0 := hS.hρ0
  have hρ0' := st.hρ0
  have hY := st.hY
  refine ⟨Set.disjoint_left.1 (hS.hLamF i hic) hp, by linarith [base.1],
    Or.inr (Or.inl ⟨i, hic, p, hpK, by rw [dist_self]; exact hρ0.le⟩), ?_, ?_, ?_⟩
  · intro j hj q hq
    have hne : i ≠ j := fun e => hiU' (e ▸ hj)
    have := hS.hKK i j hic (st.hU j (hU' hj)) hne p hpK q hq
    linarith
  · intro j hj h
    have hne : i ≠ j := fun e => hiU' (e ▸ hj)
    obtain ⟨h1, h2⟩ := base.2 h
    rcases hS.hxB i j hic (st.hU j (hU' hj)) hne with h3 | h3
    · left; linarith
    · right; linarith
  · intro c' hc' _
    constructor
    · intro _ h
      have := st.hK i hi c' hc' p h p hpK
      rw [dist_self] at this
      linarith [st.hρ]
    · intro h
      linarith [base.1, h.1]

lemma good_coli (hS : Sys) (st : St U Y κ ρ P xs ws) {U' : Finset (Fin n)} (hU' : U' ⊆ U)
    {Y' ρ' : ℝ} (hYb : Yb ≤ Y') (hρ' : ρ' ≤ ρ) {i : Fin n} (hi : i ∈ U) (hiU' : i ∉ U')
    {c : Fin n} {p : ℝ × ℝ} (h1 : x i - w ≤ p.1) (h2 : p.1 ≤ x i + w) (h3 : Y' ≤ p.2)
    (h4 : p.2 ≤ Y0) : Gd U' Y Y' ρ' P xs ws c p := by
  have hic := st.hU i hi
  have hw := hS.hw
  have hρ0 := hS.hρ0
  have hρ0' := st.hρ0
  have hρ := st.hρ
  have hκ0 := hS.hκ0
  obtain ⟨hx1, hx2⟩ := hS.hXB i hic
  have out : ∀ j ∈ U', p.1 < x j - w - ρ' ∨ x j + w + ρ' < p.1 := by
    intro j hj
    have hne : i ≠ j := fun e => hiU' (e ▸ hj)
    rcases hS.hxB i j hic (st.hU j (hU' hj)) hne with h5 | h5
    · left; linarith
    · right; linarith
  refine ⟨fun h => by have := hS.hFY p h; linarith, h3,
    Or.inr (Or.inr ⟨hYb.trans h3, by linarith, by linarith, by linarith⟩),
    fun j hj => far_of_low hS (st.hU j (hU' hj)) (by linarith) h4 (out j hj),
    fun j hj _ => out j hj, ?_⟩
  intro c' hc' _
  constructor
  · intro _ h
    rcases st.hstrip i hi c' hc' p h (by linarith) with h' | h' <;> linarith
  · intro h
    rcases st.slot_out hS hi hc' with h' | h' <;> linarith [h.2.1, h.2.2]

/-- A new state from leads all of whose points are `Good`. -/
lemma FState.of_good (st : St U Y κ ρ P xs ws) {U' : Finset (Fin n)} {Y' κ' ρ' : ℝ}
    {P' : Fin n → Set (ℝ × ℝ)} {xs' ws' : Fin n → ℝ} (c0 : Fin n)
    (hU' : U' ⊆ U) (hρ' : 0 < ρ') (hρρ : ρ' ≤ ρ) (hκ' : 0 < κ') (hY' : Y' ≤ Y) (hYb : Yb < Y')
    (hru : ∀ c, core c → IsRectUnion (P' c)) (hfat : ∀ c, core c → Fat (P' c))
    (hws : ∀ c, core c → 0 < ws' c)
    (hstub : ∀ c, core c → rect (xs' c - ws' c) (xs' c + ws' c) Y' (Y' + κ') ⊆ P' c)
    (hbase : ∀ c, core c → ∀ p ∈ P' c, p.2 ≤ Y' + κ' →
      xs' c - ws' c ≤ p.1 ∧ p.1 ≤ xs' c + ws' c)
    (hord : ∀ c c', core c → core c' → c < c' → xs' c + ws' c < xs' c' - ws' c')
    (hXs : ∀ c, core c → XL ≤ xs' c - ws' c ∧ xs' c + ws' c ≤ XR)
    (hgood : ∀ c, core c → ∀ p ∈ P' c, Gd U' Y Y' ρ' P xs ws c p)
    (hsplit : ∀ c, core c → c ≠ c0 → ∀ p ∈ P' c,
      p ∈ P c ∨ (p.2 < Y ∧ xs c - ws c ≤ p.1 ∧ p.1 ≤ xs c + ws c)) :
    St U' Y' κ' ρ' P' xs' ws' where
  hU := fun j hj => st.hU j (hU' hj)
  hρ := hρ'
  hρ0 := hρρ.trans st.hρ0
  hκ := hκ'
  hY := hY'.trans st.hY
  hYb := hYb
  hru := hru
  hfat := hfat
  hws := hws
  hstub := hstub
  hbase := fun c hc p hp => ⟨(hgood c hc p hp).ge, hbase c hc p hp⟩
  hdisj := by
    intro c c' hc hc' hne
    rw [Set.disjoint_left]
    intro p hp hp'
    have hcc : c ≠ c' := fun e => hne (congrArg lab e)
    by_cases e : c = c0
    · have e' : c' ≠ c0 := fun h => hcc (e.trans h.symm)
      have hg := (hgood c hc p hp).other c' hc' hcc.symm
      rcases hsplit c' hc' e' p hp' with h | h
      · exact hg.1 hne.symm h
      · exact hg.2 h
    · have hg := (hgood c' hc' p hp').other c hc hcc
      rcases hsplit c hc e p hp with h | h
      · exact hg.1 hne h
      · exact hg.2 h
  hF := fun c hc => Set.disjoint_left.2 fun p hp => (hgood c hc p hp).notF
  hK := fun j hj c hc p hp => (hgood c hc p hp).far j hj
  hstrip := fun j hj c hc p hp => (hgood c hc p hp).strip j hj
  hord := hord
  hXs := hXs

lemma FState.col_ok (st : St U Y κ ρ P xs ws) {c : Fin n} (hc : core c) {Y' : ℝ}
    (hY' : Y' < Y) :
    IsRectUnion (P c ∪ rect (xs c - ws c) (xs c + ws c) Y' (Y + κ)) ∧
      Fat (P c ∪ rect (xs c - ws c) (xs c + ws c) Y' (Y + κ)) := by
  have hws := st.hws c hc
  have hκ := st.hκ
  refine ⟨(st.hru c hc).union (isRectUnion_rect (by linarith) (by linarith)), ?_⟩
  refine (st.hfat c hc).union (fat_rect (by linarith) (by linarith))
    ⟨(xs c, Y + κ / 2), ?_, ?_⟩
  · refine interior_mono (st.hstub c hc) (mem_interior_rect.2 ?_)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · refine mem_interior_rect.2 ?_
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith

lemma good_col (hS : Sys) (st : St U Y κ ρ P xs ws) {U' : Finset (Fin n)} (hU' : U' ⊆ U)
    {Y' ρ' : ℝ} (hYb : Yb ≤ Y') (hY' : Y' ≤ Y) (hρ' : ρ' < ρ) {c : Fin n} (hc : core c)
    {p : ℝ × ℝ} (hp : p ∈ P c ∪ rect (xs c - ws c) (xs c + ws c) Y' (Y + κ)) :
    Gd U' Y Y' ρ' P xs ws c p := by
  rcases hp with h | h
  · exact good_old st hU' hY' hρ'.le hc h
  · rcases st.col_cases hc h with h | ⟨h1, h2, h3, h4⟩
    · exact good_old st hU' hY' hρ'.le hc h
    · obtain ⟨hx1, hx2⟩ := st.hXs c hc
      refine good_slab hS st hU' hYb hρ' st.hρ0 h2 h1 (by linarith) (by linarith) ?_ ?_
      · intro j hj
        rcases st.slot_out hS (hU' hj) hc with h' | h'
        · left; linarith
        · right; linarith
      · intro c' hc' hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · right
          have := st.hord c' c hc' hc h'
          linarith
        · left
          have := st.hord c c' hc hc' h'
          linarith

/-- Finger move, numeric form: the lead of the boundary terminal `m` is rerouted over the
box `i`.  The lane runs in `[a, b] × [z1, z2]`; the new slot of `m` is the foot of the far
riser. -/
lemma hop_core (hS : Sys) (st : St U Y κ ρ P xs ws) {i m : Fin n} (hi : i ∈ U) (hm : core m)
    {Y' κ' z1 z2 s s' a b b1 b2 xn wn : ℝ}
    (hY' : Yb < Y') (hκ' : 0 < κ') (hz1 : Y' + κ' < z1) (hz : z1 < z2) (hz2 : z2 < Y)
    (hs : ρ / 2 < s) (hss : s < s') (hs' : s' ≤ ρ)
    (ha : a ≤ xs m - ws m) (hb : xs m + ws m ≤ b) (hXa : XL ≤ a) (hXb : b ≤ XR)
    (hcase : (b1 = z1 ∧ b2 = Y' ∧ b = x i - w - s ∧ xn - wn = x i + w + s ∧
        xn + wn = x i + w + s') ∨
      (b1 = Y' ∧ b2 = z1 ∧ a = x i + w + s ∧ xn - wn = x i - w - s' ∧
        xn + wn = x i - w - s))
    (hV : ∀ j ∈ U.erase i, x j + w + ρ ≤ a ∨ b ≤ x j - w - ρ ∨
      (a ≤ x j - w - ρ ∧ x j + w + ρ ≤ b))
    (hsl : ∀ c, core c → c ≠ m → xs c + ws c < a ∨ b < xs c - ws c)
    (hordn : ∀ c, core c → c ≠ m →
      (c < m → xs c + ws c < xn - wn) ∧ (m < c → xn + wn < xs c - ws c)) :
    ∃ (P' : Fin n → Set (ℝ × ℝ)) (xs' ws' : Fin n → ℝ),
      St U Y' κ' (ρ / 2) P' xs' ws' ∧ (∀ c, core c → P c ⊆ P' c ∧ P' c ⊆ P c ∪ Wr) ∧
      xs' m = xn ∧ ∀ c, c ≠ m → xs' c = xs c := by
  have hw := hS.hw
  have hκ0 := hS.hκ0
  have hρ := st.hρ
  have hρ0 := st.hρ0
  have hκ := st.hκ
  have hY := st.hY
  have hic := st.hU i hi
  have hwsm := st.hws m hm
  have hs0 : 0 < s := by linarith
  have hs'0 : s' ≤ ρ0 := hs'.trans hρ0
  obtain ⟨hXi1, hXi2⟩ := hS.hXB i hic
  have hab : a < b := by linarith
  have hYY : Y' ≤ Y := by linarith
  have hb1 : Y' ≤ b1 ∧ b1 ≤ z1 := by
    rcases hcase with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> constructor <;> linarith
  have hb2 : Y' ≤ b2 ∧ b2 ≤ z1 := by
    rcases hcase with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> constructor <;> linarith
  have hwn : 0 < wn := by
    rcases hcase with ⟨-, -, -, e4, e5⟩ | ⟨-, -, -, e4, e5⟩ <;> linarith
  have havi : ∀ t : ℝ, a ≤ t → t ≤ b → t ≤ x i - w - s ∨ x i + w + s ≤ t := by
    intro t h1 h2
    rcases hcase with ⟨-, -, e3, -⟩ | ⟨-, -, e3, -⟩
    · left; linarith
    · right; linarith
  have hVc : ∀ j ∈ U.erase i, ¬ core j := fun j hj => st.hU j (Finset.mem_of_mem_erase hj)
  obtain ⟨hLru, hLfat⟩ := lane_ok hS hs0 hss hs' hρ0 hz (by linarith) (U.erase i).card
    (U.erase i) a b rfl hab hVc hV
  have hHru := hair_ru hS hic hs0 hss hs'0 (b1 := b1) (b2 := b2) (by linarith [hb1.2])
    (by linarith [hb2.2])
  have hHfat := hair_fat hS hic hs0 hss hs'0 (b1 := b1) (b2 := b2) (by linarith [hb1.2])
    (by linarith [hb2.2])
  have hslotL : rect (xs m - ws m) (xs m + ws m) z1 z2 ⊆
      lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 := by
    intro p hp
    rw [mem_rect] at hp
    refine mem_lane.2 (Or.inl ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2.1,
      hp.2.2.2, ?_⟩)
    intro j hj
    rcases st.slot_out hS (Finset.mem_of_mem_erase hj) hm with h | h
    · left; linarith [hp.2.1]
    · right; linarith [hp.1]
  have hcont : (interior (lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2) ∩
      interior (hair x w Y0 κ0 Arch i s s' b1 b2)).Nonempty := by
    have hslot := st.slot_out hS hi hm
    rcases hcase with ⟨e1, e2, e3, -, -⟩ | ⟨e1, e2, e3, -, -⟩
    · have hR : rect (x i - w - s') (x i - w - s) z1 z2 ⊆
          lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 := by
        intro p hp
        rw [mem_rect] at hp
        refine mem_lane.2 (Or.inl ⟨?_, by linarith [hp.2.1], hp.2.2.1, hp.2.2.2, ?_⟩)
        · rcases hslot with h | h <;> linarith [hp.1]
        · intro j hj
          obtain ⟨hne, hjU⟩ := Finset.mem_erase.1 hj
          rcases hS.hxB i j hic (st.hU j hjU) (Ne.symm hne) with h | h
          · left; linarith [hp.2.1]
          · right; linarith [hp.1]
      have hR' : rect (x i - w - s') (x i - w - s) b1 (Y0 + κ0) ⊆
          hair x w Y0 κ0 Arch i s s' b1 b2 := fun p hp => Or.inl (Or.inr hp)
      refine ⟨(x i - w - (s + s') / 2, (z1 + z2) / 2),
        interior_mono hR (mem_interior_rect.2 ?_), interior_mono hR' (mem_interior_rect.2 ?_)⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · have hR : rect (x i + w + s) (x i + w + s') z1 z2 ⊆
          lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 := by
        intro p hp
        rw [mem_rect] at hp
        refine mem_lane.2 (Or.inl ⟨by linarith [hp.1], ?_, hp.2.2.1, hp.2.2.2, ?_⟩)
        · rcases hslot with h | h <;> linarith [hp.2.1]
        · intro j hj
          obtain ⟨hne, hjU⟩ := Finset.mem_erase.1 hj
          rcases hS.hxB i j hic (st.hU j hjU) (Ne.symm hne) with h | h
          · left; linarith [hp.2.1]
          · right; linarith [hp.1]
      have hR' : rect (x i + w + s) (x i + w + s') b2 (Y0 + κ0) ⊆
          hair x w Y0 κ0 Arch i s s' b1 b2 := fun p hp => Or.inr hp
      refine ⟨(x i + w + (s + s') / 2, (z1 + z2) / 2),
        interior_mono hR (mem_interior_rect.2 ?_), interior_mono hR' (mem_interior_rect.2 ?_)⟩
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  have hstubn : rect (xn - wn) (xn + wn) Y' (Y' + κ') ⊆ hair x w Y0 κ0 Arch i s s' b1 b2 := by
    intro p hp
    rw [mem_rect] at hp
    rcases hcase with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩
    · exact Or.inr (mem_rect.2 ⟨by linarith [hp.1], by linarith [hp.2.1],
        by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩)
    · exact Or.inl (Or.inr (mem_rect.2 ⟨by linarith [hp.1], by linarith [hp.2.1],
        by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩))
  have hbasen : ∀ p ∈ hair x w Y0 κ0 Arch i s s' b1 b2, p.2 ≤ Y' + κ' →
      xn - wn ≤ p.1 ∧ p.1 ≤ xn + wn := by
    intro p hp hp2
    rcases hair_cases hS hic hs0 hss hs'0 hp with hA | ⟨-, hx⟩
    · have := (hS.hAbase i hic s s' hs0 hss hs'0 p hA).1
      exfalso; linarith
    · rcases hcase with ⟨e1, e2, e3, e4, e5⟩ | ⟨e1, e2, e3, e4, e5⟩
      · rcases hx with hx | hx
        · exfalso; linarith [hx.2.2]
        · exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
      · rcases hx with hx | hx
        · exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩
        · exfalso; linarith [hx.2.2]
  obtain ⟨P', hPm, hPc⟩ : ∃ P' : Fin n → Set (ℝ × ℝ),
      P' m = P m ∪ rect (xs m - ws m) (xs m + ws m) z1 (Y + κ) ∪
        lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 ∪ hair x w Y0 κ0 Arch i s s' b1 b2 ∧
      ∀ c, c ≠ m → P' c = P c ∪ rect (xs c - ws c) (xs c + ws c) Y' (Y + κ) :=
    ⟨fun c => if c = m then P m ∪ rect (xs m - ws m) (xs m + ws m) z1 (Y + κ) ∪
        lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 ∪ hair x w Y0 κ0 Arch i s s' b1 b2
      else P c ∪ rect (xs c - ws c) (xs c + ws c) Y' (Y + κ), if_pos rfl,
      fun c hc => if_neg hc⟩
  obtain ⟨xs', hxm, hxc⟩ : ∃ xs' : Fin n → ℝ, xs' m = xn ∧ ∀ c, c ≠ m → xs' c = xs c :=
    ⟨fun c => if c = m then xn else xs c, if_pos rfl, fun c hc => if_neg hc⟩
  obtain ⟨ws', hwm, hwc⟩ : ∃ ws' : Fin n → ℝ, ws' m = wn ∧ ∀ c, c ≠ m → ws' c = ws c :=
    ⟨fun c => if c = m then wn else ws c, if_pos rfl, fun c hc => if_neg hc⟩
  have hgm : ∀ p ∈ P' m, Gd U Y Y' (ρ / 2) P xs ws m p := by
    intro p hp
    rw [hPm] at hp
    rcases hp with ((hp | hp) | hp) | hp
    · exact good_old st (Finset.Subset.refl U) hYY (by linarith) hm hp
    · have hp' : p ∈ P m ∪ rect (xs m - ws m) (xs m + ws m) Y' (Y + κ) := by
        refine Or.inr ?_
        rw [mem_rect] at hp ⊢
        exact ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2⟩
      exact good_col hS st (Finset.Subset.refl U) hY'.le hYY (by linarith) hm hp'
    · rcases mem_lane.1 hp with ⟨h1, h2, h3, h4, h5⟩ | ⟨j, ⟨hj, -, -⟩, hpj⟩
      · refine good_slab hS st (Finset.Subset.refl U) hY'.le hs (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) ?_ ?_
        · intro j hj
          by_cases e : j = i
          · rw [e]
            exact havi p.1 h1 h2
          · exact h5 j (Finset.mem_erase.2 ⟨e, hj⟩)
        · intro c' hc' hne
          rcases hsl c' hc' hne with h | h
          · right; linarith
          · left; linarith
      · exact good_hair hS st (Finset.Subset.refl U) hY'.le hYY (by linarith) hs hss hs'
          (by linarith) (by linarith) (Finset.mem_of_mem_erase hj) hpj
    · exact good_hair hS st (Finset.Subset.refl U) hY'.le hYY (by linarith) hs hss hs'
        hb1.1 hb2.1 hi hp
  have hgc : ∀ c, core c → c ≠ m → ∀ p ∈ P' c, Gd U Y Y' (ρ / 2) P xs ws c p := by
    intro c hc hne p hp
    rw [hPc c hne] at hp
    exact good_col hS st (Finset.Subset.refl U) hY'.le hYY (by linarith) hc hp
  refine ⟨P', xs', ws', ?_, ?_, hxm, hxc⟩
  · refine st.of_good m (Finset.Subset.refl U) (by linarith) (by linarith) hκ' hYY hY'
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro c hc
      by_cases e : c = m
      · rw [e, hPm]
        exact (((st.hru m hm).union (isRectUnion_rect (by linarith) (by linarith))).union
          hLru).union hHru
      · rw [hPc c e]
        exact (st.col_ok hc (by linarith)).1
    · intro c hc
      by_cases e : c = m
      · rw [e, hPm]
        have A1 : Fat (P m ∪ rect (xs m - ws m) (xs m + ws m) z1 (Y + κ)) := by
          refine (st.hfat m hm).union (fat_rect (by linarith) (by linarith))
            ⟨(xs m, Y + κ / 2), ?_, ?_⟩
          · refine interior_mono (st.hstub m hm) (mem_interior_rect.2 ?_)
            refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
          · refine mem_interior_rect.2 ?_
            refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
        have A2 := A1.union hLfat ⟨(xs m, (z1 + z2) / 2), by
          refine interior_mono (Set.subset_union_right
            (s := P m) (t := rect (xs m - ws m) (xs m + ws m) z1 (Y + κ)))
            (mem_interior_rect.2 ?_)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith, by
          refine interior_mono hslotL (mem_interior_rect.2 ?_)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith⟩
        obtain ⟨pt, hpt1, hpt2⟩ := hcont
        exact A2.union hHfat ⟨pt, interior_mono Set.subset_union_right hpt1, hpt2⟩
      · rw [hPc c e]
        exact (st.col_ok hc (by linarith)).2
    · intro c hc
      by_cases e : c = m
      · rw [e, hwm]
        exact hwn
      · rw [hwc c e]
        exact st.hws c hc
    · intro c hc
      by_cases e : c = m
      · rw [e, hxm, hwm, hPm]
        exact hstubn.trans Set.subset_union_right
      · rw [hxc c e, hwc c e, hPc c e]
        intro p hp
        rw [mem_rect] at hp
        exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
    · intro c hc p hp hp2
      by_cases e : c = m
      · rw [e] at hp
        rw [e, hxm, hwm]
        rw [hPm] at hp
        rcases hp with ((hp | hp) | hp) | hp
        · exfalso
          have := (st.hbase m hm p hp).1
          linarith
        · rw [mem_rect] at hp
          exfalso
          linarith [hp.2.2.1]
        · rcases mem_lane.1 hp with ⟨-, -, h3, -, -⟩ | ⟨j, ⟨hj, -, -⟩, hpj⟩
          · exfalso; linarith
          · have := hair_ge hS (hVc j hj) hs0 hss hs'0 (c := z1) (by linarith) le_rfl le_rfl hpj
            exfalso; linarith
        · exact hbasen p hp hp2
      · rw [hPc c e] at hp
        rw [hxc c e, hwc c e]
        rcases hp with hp | hp
        · exfalso
          have := (st.hbase c hc p hp).1
          linarith
        · rw [mem_rect] at hp
          exact ⟨hp.1, hp.2.1⟩
    · intro c c' hc hc' hlt
      by_cases e : c = m
      · have e' : c' ≠ m := fun h => by
          rw [e, h] at hlt
          exact lt_irrefl _ hlt
        rw [e] at hlt
        rw [e, hxm, hwm, hxc c' e', hwc c' e']
        exact (hordn c' hc' e').2 hlt
      · by_cases e' : c' = m
        · rw [e'] at hlt
          rw [hxc c e, hwc c e, e', hxm, hwm]
          exact (hordn c hc e).1 hlt
        · rw [hxc c e, hwc c e, hxc c' e', hwc c' e']
          exact st.hord c c' hc hc' hlt
    · intro c hc
      by_cases e : c = m
      · rw [e, hxm, hwm]
        rcases hcase with ⟨-, -, -, e4, e5⟩ | ⟨-, -, -, e4, e5⟩ <;> constructor <;> linarith
      · rw [hxc c e, hwc c e]
        exact st.hXs c hc
    · intro c hc
      by_cases e : c = m
      · rw [e]
        exact hgm
      · exact hgc c hc e
    · intro c hc hne p hp
      rw [hPc c hne] at hp
      rcases hp with hp | hp
      · exact Or.inl hp
      · rcases st.col_cases hc hp with h | ⟨h1, -, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h3, h4⟩
  · intro c hc
    by_cases e : c = m
    · constructor
      · rw [e, hPm]
        intro p hp
        exact Or.inl (Or.inl (Or.inl hp))
      · rw [e]
        intro p hp
        exact (hgm p hp).reg
    · constructor
      · rw [hPc c e]
        exact Set.subset_union_left
      · intro p hp
        exact (hgc c hc e p hp).reg

/-- Attaching the box `i` to the boundary terminal `t`, numeric form. -/
lemma merge_core (hS : Sys) (st : St U Y κ ρ P xs ws) {i t : Fin n} (hi : i ∈ U) (ht : core t)
    {Y' κ' z1 z2 s s' a b : ℝ}
    (hY' : Yb < Y') (hκ' : 0 < κ') (hz1 : Y' + κ' < z1) (hz : z1 < z2) (hz2 : z2 < Y)
    (hs : ρ / 2 < s) (hss : s < s') (hs' : s' ≤ ρ)
    (ha : a ≤ xs t - ws t) (hb : xs t + ws t ≤ b) (hai : a ≤ x i - w) (hbi : x i + w ≤ b)
    (hXa : XL ≤ a) (hXb : b ≤ XR)
    (hV : ∀ j ∈ U.erase i, x j + w + ρ ≤ a ∨ b ≤ x j - w - ρ ∨
      (a ≤ x j - w - ρ ∧ x j + w + ρ ≤ b))
    (hsl : ∀ c, core c → c ≠ t → xs c + ws c < a ∨ b < xs c - ws c) :
    ∃ P' : Fin n → Set (ℝ × ℝ),
      St (U.erase i) Y' κ' (ρ / 2) P' xs ws ∧
      (∀ c, core c → P c ⊆ P' c ∧ P' c ⊆ P c ∪ Wr) ∧ Lam i ⊆ P' t := by
  have hw := hS.hw
  have hκ0 := hS.hκ0
  have hρ := st.hρ
  have hρ0 := st.hρ0
  have hκ := st.hκ
  have hY := st.hY
  have hic := st.hU i hi
  have hwst := st.hws t ht
  have hs0 : 0 < s := by linarith
  have hs'0 : s' ≤ ρ0 := hs'.trans hρ0
  have hab : a < b := by linarith
  have hYY : Y' ≤ Y := by linarith
  have hsub : U.erase i ⊆ U := Finset.erase_subset i U
  have hVc : ∀ j ∈ U.erase i, ¬ core j := fun j hj => st.hU j (Finset.mem_of_mem_erase hj)
  obtain ⟨hLru, hLfat⟩ := lane_ok hS hs0 hss hs' hρ0 hz (by linarith) (U.erase i).card
    (U.erase i) a b rfl hab hVc hV
  have hslotL : rect (xs t - ws t) (xs t + ws t) z1 z2 ⊆
      lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 := by
    intro p hp
    rw [mem_rect] at hp
    refine mem_lane.2 (Or.inl ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2.1,
      hp.2.2.2, ?_⟩)
    intro j hj
    rcases st.slot_out hS (Finset.mem_of_mem_erase hj) ht with h | h
    · left; linarith [hp.2.1]
    · right; linarith [hp.1]
  have hiL : rect (x i - w) (x i + w) z1 z2 ⊆
      lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 := by
    intro p hp
    rw [mem_rect] at hp
    refine mem_lane.2 (Or.inl ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2.1,
      hp.2.2.2, ?_⟩)
    intro j hj
    obtain ⟨hne, hjU⟩ := Finset.mem_erase.1 hj
    rcases hS.hxB i j hic (st.hU j hjU) (Ne.symm hne) with h | h
    · left; linarith [hp.2.1]
    · right; linarith [hp.1]
  obtain ⟨P', hPt, hPc⟩ : ∃ P' : Fin n → Set (ℝ × ℝ),
      P' t = P t ∪ rect (xs t - ws t) (xs t + ws t) Y' (Y + κ) ∪
        lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 ∪
        rect (x i - w) (x i + w) z1 (Y0 + κ0) ∪ Lam i ∧
      ∀ c, c ≠ t → P' c = P c ∪ rect (xs c - ws c) (xs c + ws c) Y' (Y + κ) :=
    ⟨fun c => if c = t then P t ∪ rect (xs t - ws t) (xs t + ws t) Y' (Y + κ) ∪
        lane x w Y0 κ0 Arch (U.erase i) s s' a b z1 z2 ∪
        rect (x i - w) (x i + w) z1 (Y0 + κ0) ∪ Lam i
      else P c ∪ rect (xs c - ws c) (xs c + ws c) Y' (Y + κ), if_pos rfl,
      fun c hc => if_neg hc⟩
  have hgt : ∀ p ∈ P' t, Gd (U.erase i) Y Y' (ρ / 2) P xs ws t p := by
    intro p hp
    rw [hPt] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · exact good_old st hsub hYY (by linarith) ht hp
    · exact good_col hS st hsub hY'.le hYY (by linarith) ht (Or.inr hp)
    · rcases mem_lane.1 hp with ⟨h1, h2, h3, h4, h5⟩ | ⟨j, ⟨hj, -, -⟩, hpj⟩
      · refine good_slab hS st hsub hY'.le hs (by linarith) (by linarith)
          (by linarith) (by linarith) (by linarith) h5 ?_
        intro c' hc' hne
        rcases hsl c' hc' hne with h | h
        · right; linarith
        · left; linarith
      · exact good_hair hS st hsub hY'.le hYY (by linarith) hs hss hs'
          (by linarith) (by linarith) (Finset.mem_of_mem_erase hj) hpj
    · rw [mem_rect] at hp
      by_cases h : p.2 ≤ Y0
      · exact good_coli hS st hsub hY'.le (by linarith) hi (Finset.notMem_erase i U)
          hp.1 hp.2.1 (by linarith [hp.2.2.1]) h
      · exact good_lam hS st hsub hYY (by linarith) hi (Finset.notMem_erase i U)
          (hS.hLamstub i hic (mem_rect.2 ⟨hp.1, hp.2.1, (not_le.1 h).le, hp.2.2.2⟩))
    · exact good_lam hS st hsub hYY (by linarith) hi (Finset.notMem_erase i U) hp
  have hgc : ∀ c, core c → c ≠ t → ∀ p ∈ P' c, Gd (U.erase i) Y Y' (ρ / 2) P xs ws c p := by
    intro c hc hne p hp
    rw [hPc c hne] at hp
    exact good_col hS st hsub hY'.le hYY (by linarith) hc hp
  refine ⟨P', ?_, ?_, ?_⟩
  · refine st.of_good t hsub (by linarith) (by linarith) hκ' hYY hY'
      ?_ ?_ st.hws ?_ ?_ st.hord st.hXs ?_ ?_
    · intro c hc
      by_cases e : c = t
      · rw [e, hPt]
        exact ((((st.col_ok ht (by linarith)).1.union hLru).union
          (isRectUnion_rect (by linarith) (by linarith))).union (hS.hLamru i hic))
      · rw [hPc c e]
        exact (st.col_ok hc (by linarith)).1
    · intro c hc
      by_cases e : c = t
      · rw [e, hPt]
        have A1 := (st.col_ok ht (Y' := Y') (by linarith)).2
        have A2 := A1.union hLfat ⟨(xs t, (z1 + z2) / 2), by
          refine interior_mono (Set.subset_union_right
            (s := P t) (t := rect (xs t - ws t) (xs t + ws t) Y' (Y + κ)))
            (mem_interior_rect.2 ?_)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith, by
          refine interior_mono hslotL (mem_interior_rect.2 ?_)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith⟩
        have A3 := A2.union (fat_rect (a := x i - w) (b := x i + w) (c := z1) (d := Y0 + κ0)
          (by linarith) (by linarith)) ⟨(x i, (z1 + z2) / 2), by
          refine interior_mono Set.subset_union_right (interior_mono hiL
            (mem_interior_rect.2 ?_))
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith, by
          refine mem_interior_rect.2 ?_
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith⟩
        exact A3.union (hS.hLamfat i hic) ⟨(x i, Y0 + κ0 / 2), by
          refine interior_mono Set.subset_union_right (mem_interior_rect.2 ?_)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith, by
          refine interior_mono (hS.hLamstub i hic) (mem_interior_rect.2 ?_)
          refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith⟩
      · rw [hPc c e]
        exact (st.col_ok hc (by linarith)).2
    · intro c hc
      have hsubc : rect (xs c - ws c) (xs c + ws c) Y' (Y' + κ') ⊆
          rect (xs c - ws c) (xs c + ws c) Y' (Y + κ) := by
        intro p hp
        rw [mem_rect] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩
      by_cases e : c = t
      · rw [e, hPt]
        rw [e] at hsubc
        intro p hp
        exact Or.inl (Or.inl (Or.inl (Or.inr (hsubc hp))))
      · rw [hPc c e]
        exact hsubc.trans Set.subset_union_right
    · intro c hc p hp hp2
      by_cases e : c = t
      · rw [e] at hp
        rw [e]
        rw [hPt] at hp
        rcases hp with (((hp | hp) | hp) | hp) | hp
        · exfalso
          have := (st.hbase t ht p hp).1
          linarith
        · rw [mem_rect] at hp
          exact ⟨hp.1, hp.2.1⟩
        · rcases mem_lane.1 hp with ⟨-, -, h3, -, -⟩ | ⟨j, ⟨hj, -, -⟩, hpj⟩
          · exfalso; linarith
          · have := hair_ge hS (hVc j hj) hs0 hss hs'0 (c := z1) (by linarith) le_rfl le_rfl hpj
            exfalso; linarith
        · rw [mem_rect] at hp
          exfalso; linarith [hp.2.2.1]
        · have := (hS.hKbase i hic p (hS.hLamK i hic hp)).1
          exfalso; linarith
      · rw [hPc c e] at hp
        rcases hp with hp | hp
        · exfalso
          have := (st.hbase c hc p hp).1
          linarith
        · rw [mem_rect] at hp
          exact ⟨hp.1, hp.2.1⟩
    · intro c hc
      by_cases e : c = t
      · rw [e]
        exact hgt
      · exact hgc c hc e
    · intro c hc hne p hp
      rw [hPc c hne] at hp
      rcases hp with hp | hp
      · exact Or.inl hp
      · rcases st.col_cases hc hp with h | ⟨h1, -, h3, h4⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h3, h4⟩
  · intro c hc
    by_cases e : c = t
    · constructor
      · rw [e, hPt]
        intro p hp
        exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
      · rw [e]
        intro p hp
        exact (hgt p hp).reg
    · constructor
      · rw [hPc c e]
        exact Set.subset_union_left
      · intro p hp
        exact (hgc c hc e p hp).reg
  · rw [hPt]
    exact Set.subset_union_right

/-- **Finger move.**  If no other boundary slot lies between the box `i` and the slot of the
boundary terminal `m`, the lead of `m` can be rerouted over the box; its new slot is on the
other side of the box. -/
lemma hop_step (hS : Sys) (st : St U Y κ ρ P xs ws) {i m : Fin n} (hi : i ∈ U) (hm : core m)
    (hadj : ∀ c, core c → c ≠ m →
      ¬ ((x i < xs c ∧ xs c < xs m) ∨ (xs m < xs c ∧ xs c < x i))) :
    ∃ (Y' κ' : ℝ) (P' : Fin n → Set (ℝ × ℝ)) (xs' ws' : Fin n → ℝ),
      St U Y' κ' (ρ / 2) P' xs' ws' ∧ (∀ c, core c → P c ⊆ P' c ∧ P' c ⊆ P c ∪ Wr) ∧
      (∀ c, c ≠ m → xs' c = xs c) ∧
      (xs m < x i → x i < xs' m) ∧ (x i < xs m → xs' m < x i) := by
  have hw := hS.hw
  have hρ := st.hρ
  have hρ0 := st.hρ0
  have hYb := st.hYb
  have hic := st.hU i hi
  have hwsm := st.hws m hm
  obtain ⟨hXm1, hXm2⟩ := st.hXs m hm
  obtain ⟨hXi1, hXi2⟩ := hS.hXB i hic
  have hoth : ∀ c, core c → xs c + ws c < x i - w - ρ ∨ x i + w + ρ < xs c - ws c :=
    fun c hc => st.slot_out hS hi hc
  rcases st.slot_out hS hi hm with hL | hR
  · have hV : ∀ j ∈ U.erase i, x j + w + ρ ≤ xs m - ws m ∨
        x i - w - 3 * ρ / 5 ≤ x j - w - ρ ∨
        (xs m - ws m ≤ x j - w - ρ ∧ x j + w + ρ ≤ x i - w - 3 * ρ / 5) := by
      intro j hj
      obtain ⟨hne, hjU⟩ := Finset.mem_erase.1 hj
      rcases hS.hxB i j hic (st.hU j hjU) (Ne.symm hne) with h | h
      · right; left; linarith
      · rcases st.slot_out hS hjU hm with h' | h'
        · right; right; exact ⟨by linarith, by linarith⟩
        · left; linarith
    have hsl : ∀ c, core c → c ≠ m →
        xs c + ws c < xs m - ws m ∨ x i - w - 3 * ρ / 5 < xs c - ws c := by
      intro c hc hne
      rcases lt_or_gt_of_ne hne with h | h
      · left; exact st.hord c m hc hm h
      · have ho := st.hord m c hm hc h
        have hwc := st.hws c hc
        rcases hoth c hc with h' | h'
        · exfalso
          exact hadj c hc hne (Or.inr ⟨by linarith, by linarith⟩)
        · right; linarith
    have hordn : ∀ c, core c → c ≠ m →
        (c < m → xs c + ws c < x i + w + 3 * ρ / 4 - 3 * ρ / 20) ∧
        (m < c → x i + w + 3 * ρ / 4 + 3 * ρ / 20 < xs c - ws c) := by
      intro c hc hne
      constructor
      · intro h
        have := st.hord c m hc hm h
        linarith
      · intro h
        have ho := st.hord m c hm hc h
        have hwc := st.hws c hc
        rcases hoth c hc with h' | h'
        · exfalso
          exact hadj c hc hne (Or.inr ⟨by linarith, by linarith⟩)
        · linarith
    obtain ⟨P', xs', ws', h1, h2, h3, h4⟩ := hop_core hS st hi hm
      (Y' := (Y + Yb) / 2) (κ' := (Y - Yb) / 12) (z1 := (Y + Yb) / 2 + (Y - Yb) / 6)
      (z2 := (Y + Yb) / 2 + (Y - Yb) / 3) (s := 3 * ρ / 5) (s' := 9 * ρ / 10)
      (a := xs m - ws m) (b := x i - w - 3 * ρ / 5)
      (b1 := (Y + Yb) / 2 + (Y - Yb) / 6) (b2 := (Y + Yb) / 2)
      (xn := x i + w + 3 * ρ / 4) (wn := 3 * ρ / 20)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) le_rfl (by linarith) hXm1 (by linarith)
      (Or.inl ⟨rfl, rfl, rfl, by ring, by ring⟩) hV hsl hordn
    exact ⟨_, _, P', xs', ws', h1, h2, h4, fun _ => by rw [h3]; linarith,
      fun h => by exfalso; linarith⟩
  · have hV : ∀ j ∈ U.erase i, x j + w + ρ ≤ x i + w + 3 * ρ / 5 ∨
        xs m + ws m ≤ x j - w - ρ ∨
        (x i + w + 3 * ρ / 5 ≤ x j - w - ρ ∧ x j + w + ρ ≤ xs m + ws m) := by
      intro j hj
      obtain ⟨hne, hjU⟩ := Finset.mem_erase.1 hj
      rcases hS.hxB i j hic (st.hU j hjU) (Ne.symm hne) with h | h
      · rcases st.slot_out hS hjU hm with h' | h'
        · right; left; linarith
        · right; right; exact ⟨by linarith, by linarith⟩
      · left; linarith
    have hsl : ∀ c, core c → c ≠ m →
        xs c + ws c < x i + w + 3 * ρ / 5 ∨ xs m + ws m < xs c - ws c := by
      intro c hc hne
      rcases lt_or_gt_of_ne hne with h | h
      · have ho := st.hord c m hc hm h
        have hwc := st.hws c hc
        rcases hoth c hc with h' | h'
        · left; linarith
        · exfalso
          exact hadj c hc hne (Or.inl ⟨by linarith, by linarith⟩)
      · right; exact st.hord m c hm hc h
    have hordn : ∀ c, core c → c ≠ m →
        (c < m → xs c + ws c < x i - w - 3 * ρ / 4 - 3 * ρ / 20) ∧
        (m < c → x i - w - 3 * ρ / 4 + 3 * ρ / 20 < xs c - ws c) := by
      intro c hc hne
      constructor
      · intro h
        have ho := st.hord c m hc hm h
        have hwc := st.hws c hc
        rcases hoth c hc with h' | h'
        · linarith
        · exfalso
          exact hadj c hc hne (Or.inl ⟨by linarith, by linarith⟩)
      · intro h
        have := st.hord m c hm hc h
        linarith
    obtain ⟨P', xs', ws', h1, h2, h3, h4⟩ := hop_core hS st hi hm
      (Y' := (Y + Yb) / 2) (κ' := (Y - Yb) / 12) (z1 := (Y + Yb) / 2 + (Y - Yb) / 6)
      (z2 := (Y + Yb) / 2 + (Y - Yb) / 3) (s := 3 * ρ / 5) (s' := 9 * ρ / 10)
      (a := x i + w + 3 * ρ / 5) (b := xs m + ws m)
      (b1 := (Y + Yb) / 2) (b2 := (Y + Yb) / 2 + (Y - Yb) / 6)
      (xn := x i - w - 3 * ρ / 4) (wn := 3 * ρ / 20)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) le_rfl (by linarith) hXm2
      (Or.inr ⟨rfl, rfl, rfl, by ring, by ring⟩) hV hsl hordn
    exact ⟨_, _, P', xs', ws', h1, h2, h4, fun h => by exfalso; linarith,
      fun _ => by rw [h3]; linarith⟩

/-- **Attaching a box.**  If no other boundary slot lies between the box `i` and the slot of
the boundary terminal `t`, the box is joined to the lead of `t`. -/
lemma merge_step (hS : Sys) (st : St U Y κ ρ P xs ws) {i t : Fin n} (hi : i ∈ U) (ht : core t)
    (hadj : ∀ c, core c → c ≠ t →
      ¬ ((x i < xs c ∧ xs c < xs t) ∨ (xs t < xs c ∧ xs c < x i))) :
    ∃ (Y' κ' : ℝ) (P' : Fin n → Set (ℝ × ℝ)),
      St (U.erase i) Y' κ' (ρ / 2) P' xs ws ∧
      (∀ c, core c → P c ⊆ P' c ∧ P' c ⊆ P c ∪ Wr) ∧ Lam i ⊆ P' t := by
  have hw := hS.hw
  have hρ := st.hρ
  have hρ0 := st.hρ0
  have hYb := st.hYb
  have hic := st.hU i hi
  have hwst := st.hws t ht
  obtain ⟨hXt1, hXt2⟩ := st.hXs t ht
  obtain ⟨hXi1, hXi2⟩ := hS.hXB i hic
  have hoth : ∀ c, core c → xs c + ws c < x i - w - ρ ∨ x i + w + ρ < xs c - ws c :=
    fun c hc => st.slot_out hS hi hc
  rcases st.slot_out hS hi ht with hL | hR
  · have hV : ∀ j ∈ U.erase i, x j + w + ρ ≤ xs t - ws t ∨ x i + w ≤ x j - w - ρ ∨
        (xs t - ws t ≤ x j - w - ρ ∧ x j + w + ρ ≤ x i + w) := by
      intro j hj
      obtain ⟨hne, hjU⟩ := Finset.mem_erase.1 hj
      rcases hS.hxB i j hic (st.hU j hjU) (Ne.symm hne) with h | h
      · right; left; linarith
      · rcases st.slot_out hS hjU ht with h' | h'
        · right; right; exact ⟨by linarith, by linarith⟩
        · left; linarith
    have hsl : ∀ c, core c → c ≠ t →
        xs c + ws c < xs t - ws t ∨ x i + w < xs c - ws c := by
      intro c hc hne
      rcases lt_or_gt_of_ne hne with h | h
      · left; exact st.hord c t hc ht h
      · have ho := st.hord t c ht hc h
        have hwc := st.hws c hc
        rcases hoth c hc with h' | h'
        · exfalso
          exact hadj c hc hne (Or.inr ⟨by linarith, by linarith⟩)
        · right; linarith
    obtain ⟨P', h1, h2, h3⟩ := merge_core hS st hi ht
      (Y' := (Y + Yb) / 2) (κ' := (Y - Yb) / 12) (z1 := (Y + Yb) / 2 + (Y - Yb) / 6)
      (z2 := (Y + Yb) / 2 + (Y - Yb) / 3) (s := 3 * ρ / 5) (s' := 9 * ρ / 10)
      (a := xs t - ws t) (b := x i + w)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith) le_rfl
      hXt1 (by linarith) hV hsl
    exact ⟨_, _, P', h1, h2, h3⟩
  · have hV : ∀ j ∈ U.erase i, x j + w + ρ ≤ x i - w ∨ xs t + ws t ≤ x j - w - ρ ∨
        (x i - w ≤ x j - w - ρ ∧ x j + w + ρ ≤ xs t + ws t) := by
      intro j hj
      obtain ⟨hne, hjU⟩ := Finset.mem_erase.1 hj
      rcases hS.hxB i j hic (st.hU j hjU) (Ne.symm hne) with h | h
      · rcases st.slot_out hS hjU ht with h' | h'
        · right; left; linarith
        · right; right; exact ⟨by linarith, by linarith⟩
      · left; linarith
    have hsl : ∀ c, core c → c ≠ t →
        xs c + ws c < x i - w ∨ xs t + ws t < xs c - ws c := by
      intro c hc hne
      rcases lt_or_gt_of_ne hne with h | h
      · have ho := st.hord c t hc ht h
        have hwc := st.hws c hc
        rcases hoth c hc with h' | h'
        · left; linarith
        · exfalso
          exact hadj c hc hne (Or.inl ⟨by linarith, by linarith⟩)
      · right; exact st.hord t c ht hc h
    obtain ⟨P', h1, h2, h3⟩ := merge_core hS st hi ht
      (Y' := (Y + Yb) / 2) (κ' := (Y - Yb) / 12) (z1 := (Y + Yb) / 2 + (Y - Yb) / 6)
      (z2 := (Y + Yb) / 2 + (Y - Yb) / 3) (s := 3 * ρ / 5) (s' := 9 * ρ / 10)
      (a := x i - w) (b := xs t + ws t)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) le_rfl le_rfl (by linarith)
      (by linarith) hXt2 hV hsl
    exact ⟨_, _, P', h1, h2, h3⟩

open Classical in
/-- The box `i` can be attached to any boundary terminal `t`: the boundary leads between them
are moved over the box one by one (nearest first), then the box is joined to `t`. -/
lemma attach_box (hS : Sys) : ∀ (N : ℕ) {U : Finset (Fin n)} {Y κ ρ : ℝ}
    {P : Fin n → Set (ℝ × ℝ)} {xs ws : Fin n → ℝ} (_ : St U Y κ ρ P xs ws) {i t : Fin n},
    i ∈ U → core t →
    (Finset.univ.filter (fun c => core c ∧ c ≠ t ∧
      ((x i < xs c ∧ xs c < xs t) ∨ (xs t < xs c ∧ xs c < x i)))).card = N →
    ∃ (Y' κ' ρ' : ℝ) (P' : Fin n → Set (ℝ × ℝ)) (xs' ws' : Fin n → ℝ),
      St (U.erase i) Y' κ' ρ' P' xs' ws' ∧
      (∀ c, core c → P c ⊆ P' c ∧ P' c ⊆ P c ∪ Wr) ∧ Lam i ⊆ P' t := by
  intro N
  induction N with
  | zero =>
    intro U Y κ ρ P xs ws st i t hi ht hcard
    rw [Finset.card_eq_zero] at hcard
    have hadj : ∀ c, core c → c ≠ t →
        ¬ ((x i < xs c ∧ xs c < xs t) ∨ (xs t < xs c ∧ xs c < x i)) := by
      intro c hc hne hbt
      have hmem : c ∈ Finset.univ.filter (fun c => core c ∧ c ≠ t ∧
          ((x i < xs c ∧ xs c < xs t) ∨ (xs t < xs c ∧ xs c < x i))) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ c, hc, hne, hbt⟩
      rw [hcard] at hmem
      exact Finset.notMem_empty c hmem
    obtain ⟨Y', κ', P', h1, h2, h3⟩ := merge_step hS st hi ht hadj
    exact ⟨Y', κ', ρ / 2, P', xs, ws, h1, h2, h3⟩
  | succ N ih =>
    intro U Y κ ρ P xs ws st i t hi ht hcard
    have hne : (Finset.univ.filter (fun c => core c ∧ c ≠ t ∧
        ((x i < xs c ∧ xs c < xs t) ∨ (xs t < xs c ∧ xs c < x i)))).Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact Nat.succ_pos N
    obtain ⟨m, hmB, hmin⟩ := Finset.exists_min_image _ (fun c => |xs c - x i|) hne
    have hmB' := hmB
    rw [Finset.mem_filter] at hmB'
    obtain ⟨-, hm, hmt, hmb⟩ := hmB'
    have hadj : ∀ c, core c → c ≠ m →
        ¬ ((x i < xs c ∧ xs c < xs m) ∨ (xs m < xs c ∧ xs c < x i)) := by
      intro c hc hcm hbt
      have hcB : c ∈ Finset.univ.filter (fun c => core c ∧ c ≠ t ∧
          ((x i < xs c ∧ xs c < xs t) ∨ (xs t < xs c ∧ xs c < x i))) := by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ c, hc, ?_, ?_⟩
        · intro e
          rw [e] at hbt
          rcases hmb with h | h <;> rcases hbt with h' | h' <;>
            linarith [h.1, h.2, h'.1, h'.2]
        · rcases hmb with h | h <;> rcases hbt with h' | h'
          · left; exact ⟨h'.1, by linarith [h.2, h'.2]⟩
          · exfalso; linarith [h.1, h'.1, h'.2]
          · exfalso; linarith [h.2, h'.1, h'.2]
          · right; exact ⟨by linarith [h.1, h'.1], h'.2⟩
      have h1 := hmin c hcB
      rcases hbt with h' | h'
      · rw [abs_of_pos (by linarith [h'.1, h'.2]), abs_of_pos (by linarith [h'.1])] at h1
        linarith [h'.2]
      · rw [abs_of_neg (by linarith [h'.1, h'.2]), abs_of_neg (by linarith [h'.2])] at h1
        linarith [h'.1]
    obtain ⟨Y1, κ1, P1, xs1, ws1, st1, hext1, hx1, hside1, hside2⟩ :=
      hop_step hS st hi hm hadj
    have heq : Finset.univ.filter (fun c => core c ∧ c ≠ t ∧
        ((x i < xs1 c ∧ xs1 c < xs1 t) ∨ (xs1 t < xs1 c ∧ xs1 c < x i))) =
        (Finset.univ.filter (fun c => core c ∧ c ≠ t ∧
          ((x i < xs c ∧ xs c < xs t) ∨ (xs t < xs c ∧ xs c < x i)))).erase m := by
      ext c
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter, hx1 t (Ne.symm hmt)]
      by_cases e : c = m
      · rw [e]
        constructor
        · rintro ⟨-, -, -, h⟩
          exfalso
          rcases hmb with hb' | hb'
          · have h5 := hside2 hb'.1
            rcases h with h | h <;> linarith [h.1, h.2, hb'.1, hb'.2]
          · have h5 := hside1 hb'.2
            rcases h with h | h <;> linarith [h.1, h.2, hb'.1, hb'.2]
        · rintro ⟨h, -⟩
          exact absurd rfl h
      · rw [hx1 c e]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨e, h1, h2⟩
        · rintro ⟨-, h1, h2⟩
          exact ⟨h1, h2⟩
    have hcard1 : (Finset.univ.filter (fun c => core c ∧ c ≠ t ∧
        ((x i < xs1 c ∧ xs1 c < xs1 t) ∨ (xs1 t < xs1 c ∧ xs1 c < x i)))).card = N := by
      rw [heq, Finset.card_erase_of_mem hmB, hcard]
      simp
    obtain ⟨Y2, κ2, ρ2, P2, xs2, ws2, st2, hext2, hlam⟩ := ih st1 hi ht hcard1
    refine ⟨Y2, κ2, ρ2, P2, xs2, ws2, st2, ?_, hlam⟩
    intro c hc
    refine ⟨(hext1 c hc).1.trans (hext2 c hc).1, ?_⟩
    intro p hp
    rcases (hext2 c hc).2 hp with h | h
    · exact (hext1 c hc).2 h
    · exact Or.inr h

/-- All boxes can be attached, each to a prescribed boundary terminal. -/
lemma attach_all (hS : Sys) (anc : Fin n → Fin n) : ∀ (N : ℕ) {U : Finset (Fin n)}
    {Y κ ρ : ℝ} {P : Fin n → Set (ℝ × ℝ)} {xs ws : Fin n → ℝ} (_ : St U Y κ ρ P xs ws),
    U.card = N → (∀ j ∈ U, core (anc j)) →
    ∃ (Y' κ' ρ' : ℝ) (P' : Fin n → Set (ℝ × ℝ)) (xs' ws' : Fin n → ℝ),
      St (∅ : Finset (Fin n)) Y' κ' ρ' P' xs' ws' ∧
      (∀ c, core c → P c ⊆ P' c ∧ P' c ⊆ P c ∪ Wr) ∧ ∀ j ∈ U, Lam j ⊆ P' (anc j) := by
  intro N
  induction N with
  | zero =>
    intro U Y κ ρ P xs ws st hcard hanc
    rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact ⟨Y, κ, ρ, P, xs, ws, st, fun c _ => ⟨subset_rfl, Set.subset_union_left⟩,
      fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | succ N ih =>
    intro U Y κ ρ P xs ws st hcard hanc
    have hne : U.Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact Nat.succ_pos N
    obtain ⟨i, hi⟩ := hne
    obtain ⟨Y1, κ1, ρ1, P1, xs1, ws1, st1, hext1, hlam1⟩ :=
      attach_box hS _ st hi (hanc i hi) rfl
    obtain ⟨Y2, κ2, ρ2, P2, xs2, ws2, st2, hext2, hlam2⟩ := ih st1
      (by rw [Finset.card_erase_of_mem hi, hcard]; simp)
      (fun j hj => hanc j (Finset.mem_of_mem_erase hj))
    refine ⟨Y2, κ2, ρ2, P2, xs2, ws2, st2, ?_, ?_⟩
    · intro c hc
      refine ⟨(hext1 c hc).1.trans (hext2 c hc).1, ?_⟩
      intro p hp
      rcases (hext2 c hc).2 hp with h | h
      · exact (hext1 c hc).2 h
      · exact Or.inr h
    · intro j hj
      by_cases e : j = i
      · rw [e]
        exact hlam1.trans (hext2 (anc i) (hanc i hi)).1
      · exact hlam2 j (Finset.mem_erase.2 ⟨e, hj⟩)

/-- **Routing with poles.**  Boundary terminals (`core`) have leads `P c` reaching the bus
line in slot order, with a non-alternating label word; interior boxes are poles (`PoleSys`)
in arbitrary position, each with a boundary terminal of its own label somewhere.  Then the
corridors exist.  Besides the given leads they only use the region `fingerRegion`: the tubes
of radius `ρ0` around the boxes and the band below the bus line. -/
theorem pole_routing (hS : Sys) (st : St U Y κ ρ P xs ws) (hUall : ∀ j, ¬ core j → j ∈ U)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hanc : ∀ j, ¬ core j → ∃ t, core t ∧ lab t = lab j) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ c, core c → P c ⊆ C (lab c)) ∧
      (∀ j, ¬ core j → Lam j ⊆ C (lab j)) ∧
      (∀ a, Disjoint (C a) F) ∧
      (∀ a p, p ∈ C a → (∃ c, core c ∧ lab c = a ∧ p ∈ P c) ∨ p ∈ Wr) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) := by
  have hancE : ∀ j, ∃ t, ¬ core j → core t ∧ lab t = lab j := by
    intro j
    by_cases h : core j
    · exact ⟨j, fun h' => absurd h h'⟩
    · obtain ⟨t, ht⟩ := hanc j h
      exact ⟨t, fun _ => ht⟩
  choose anc hanc' using hancE
  obtain ⟨Y1, κ1, ρ1, P1, xs1, ws1, st1, hext, hlam⟩ :=
    attach_all hS anc U.card st rfl (fun j hj => (hanc' j (st.hU j hj)).1)
  have hκ1 := st1.hκ
  have hYb1 := st1.hYb
  have hY1 := st1.hY
  have hκ0 := hS.hκ0
  obtain ⟨m, e, hecore, hesurj, hemono⟩ : ∃ (m : ℕ) (e : Fin m → Fin n),
      (∀ k, core (e k)) ∧ (∀ c, core c → ∃ k, e k = c) ∧ (∀ i j, i < j → e i < e j) := by
    classical
    refine ⟨(Finset.univ.filter (fun c => core c)).card,
      fun k => (Finset.univ.filter (fun c => core c)).orderEmbOfFin rfl k, ?_, ?_, ?_⟩
    · intro k
      exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl k)).2
    · intro c hc
      have hmem : c ∈ Set.range ((Finset.univ.filter (fun c => core c)).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩)
      obtain ⟨k, hk⟩ := hmem
      exact ⟨k, hk⟩
    · intro i j h
      exact ((Finset.univ.filter (fun c => core c)).orderEmbOfFin rfl).strictMono h
  obtain ⟨wf, hwf, hwfle⟩ := exists_pos_lb (fun k : Fin m => ws1 (e k))
    (fun k => st1.hws (e k) (hecore k))
  have hwfle' : ∀ k, wf ≤ ws1 (e k) := hwfle
  have hthin : ∀ k, ∀ p ∈ rect (xs1 (e k) - wf) (xs1 (e k) + wf) ((Y1 + Yb) / 2) (Y1 + κ1),
      p ∈ P1 (e k) ∨ (p.2 < Y1 ∧ (Y1 + Yb) / 2 ≤ p.2 ∧
        xs1 (e k) - wf ≤ p.1 ∧ p.1 ≤ xs1 (e k) + wf) := by
    intro k p hp
    rw [mem_rect] at hp
    have := hwfle' k
    by_cases h : Y1 ≤ p.2
    · exact Or.inl (st1.hstub (e k) (hecore k)
        (mem_rect.2 ⟨by linarith [hp.1], by linarith [hp.2.1], h, hp.2.2.2⟩))
    · exact Or.inr ⟨not_le.1 h, hp.2.2.1, hp.1, hp.2.1⟩
  have hsepx : ∀ i j : Fin m, i < j → xs1 (e i) + 2 * wf < xs1 (e j) := by
    intro i j h
    have := st1.hord (e i) (e j) (hecore i) (hecore j) (hemono i j h)
    have := hwfle' i
    have := hwfle' j
    linarith
  have hna : NonAlternating (fun k => lab (e k)) := by
    intro i j k l hij hjk hkl e1 e2
    exact hcore (e i) (e j) (e k) (e l) (hecore i) (hecore j) (hecore k) (hecore l)
      (hemono _ _ hij) (hemono _ _ hjk) (hemono _ _ hkl) e1 e2
  have hPru : ∀ k, IsRectUnion (P1 (e k) ∪
      rect (xs1 (e k) - wf) (xs1 (e k) + wf) ((Y1 + Yb) / 2) (Y1 + κ1)) := fun k =>
    (st1.hru _ (hecore k)).union (isRectUnion_rect (by linarith) (by linarith))
  have hPfat : ∀ k, Fat (P1 (e k) ∪
      rect (xs1 (e k) - wf) (xs1 (e k) + wf) ((Y1 + Yb) / 2) (Y1 + κ1)) := by
    intro k
    have h1 := hwfle' k
    refine (st1.hfat _ (hecore k)).union (fat_rect (by linarith) (by linarith))
      ⟨(xs1 (e k), Y1 + κ1 / 2), ?_, ?_⟩
    · refine interior_mono (st1.hstub _ (hecore k)) (mem_interior_rect.2 ?_)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
    · refine mem_interior_rect.2 ?_
      refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  have hPstub : ∀ k, rect (xs1 (e k) - wf) (xs1 (e k) + wf) ((Y1 + Yb) / 2)
      ((Y1 + Yb) / 2 + (Y1 - Yb) / 4) ⊆ P1 (e k) ∪
        rect (xs1 (e k) - wf) (xs1 (e k) + wf) ((Y1 + Yb) / 2) (Y1 + κ1) := by
    intro k p hp
    rw [mem_rect] at hp
    exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
  have hPbus : ∀ k p, p ∈ P1 (e k) ∪
      rect (xs1 (e k) - wf) (xs1 (e k) + wf) ((Y1 + Yb) / 2) (Y1 + κ1) →
      p ∈ busRegion (fun k => xs1 (e k)) wf ((Y1 - Yb) / 2) ((Y1 + Yb) / 2) →
      p.2 = (Y1 + Yb) / 2 ∧ xs1 (e k) - wf ≤ p.1 ∧ p.1 ≤ xs1 (e k) + wf := by
    rintro k p (hp | hp) ⟨hb1, hb2, -⟩
    · have := (st1.hbase _ (hecore k) p hp).1
      exfalso; linarith
    · rw [mem_rect] at hp
      exact ⟨le_antisymm hb2 hp.2.2.1, hp.1, hp.2.1⟩
  have hPdisj : ∀ i j, lab (e i) ≠ lab (e j) → Disjoint
      (P1 (e i) ∪ rect (xs1 (e i) - wf) (xs1 (e i) + wf) ((Y1 + Yb) / 2) (Y1 + κ1))
      (P1 (e j) ∪ rect (xs1 (e j) - wf) (xs1 (e j) + wf) ((Y1 + Yb) / 2) (Y1 + κ1)) := by
    intro i j hne
    have hij : i ≠ j := fun h => hne (by rw [h])
    rw [Set.disjoint_left]
    rintro p (hp | hp) (hq | hq)
    · exact Set.disjoint_left.1 (st1.hdisj _ _ (hecore i) (hecore j) hne) hp hq
    · rcases hthin j p hq with h | h
      · exact Set.disjoint_left.1 (st1.hdisj _ _ (hecore i) (hecore j) hne) hp h
      · have := (st1.hbase _ (hecore i) p hp).1
        linarith [h.1]
    · rcases hthin i p hp with h | h
      · exact Set.disjoint_left.1 (st1.hdisj _ _ (hecore i) (hecore j) hne) h hq
      · have := (st1.hbase _ (hecore j) p hq).1
        linarith [h.1]
    · rw [mem_rect] at hp hq
      rcases lt_or_gt_of_ne hij with h | h
      · have := hsepx i j h
        linarith [hp.2.1, hq.1]
      · have := hsepx j i h
        linarith [hq.2.1, hp.1]
  have hPF : ∀ k, Disjoint (P1 (e k) ∪
      rect (xs1 (e k) - wf) (xs1 (e k) + wf) ((Y1 + Yb) / 2) (Y1 + κ1)) F := by
    intro k
    rw [Set.disjoint_left]
    rintro p (hp | hp) hF
    · exact Set.disjoint_left.1 (st1.hF _ (hecore k)) hp hF
    · rcases hthin k p hp with h | h
      · exact Set.disjoint_left.1 (st1.hF _ (hecore k)) h hF
      · have := hS.hFY p hF
        linarith [h.1]
  have hbusF : Disjoint (busRegion (fun k => xs1 (e k)) wf ((Y1 - Yb) / 2) ((Y1 + Yb) / 2))
      F := by
    rw [Set.disjoint_left]
    rintro p ⟨-, hb2, -⟩ hF
    have := hS.hFY p hF
    linarith
  obtain ⟨C, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := bus_routing (fun k => lab (e k))
    (fun k => xs1 (e k)) wf ((Y1 - Yb) / 2) ((Y1 + Yb) / 2) ((Y1 - Yb) / 4) hwf
    (by linarith) (by linarith) hsepx hna F
    (fun k => P1 (e k) ∪ rect (xs1 (e k) - wf) (xs1 (e k) + wf) ((Y1 + Yb) / 2) (Y1 + κ1))
    hPru hPfat hPstub hPbus hPdisj hPF hbusF
  have hlabcore : ∀ i : Fin n, ∃ k, lab (e k) = lab i := by
    intro i
    by_cases h : core i
    · obtain ⟨k, hk⟩ := hesurj i h
      exact ⟨k, by rw [hk]⟩
    · obtain ⟨k, hk⟩ := hesurj (anc i) (hanc' i h).1
      exact ⟨k, by rw [hk]; exact (hanc' i h).2⟩
  have c6' : ∀ k, P1 (e k) ⊆ C (lab (e k)) := fun k =>
    Set.subset_union_left.trans (c6 k)
  refine ⟨C, c1, c2, ?_, ?_, c5, ?_, ?_, c7, ?_, c9⟩
  · rintro a ⟨i, hi⟩
    obtain ⟨k, hk⟩ := hlabcore i
    exact c3 a ⟨k, hk.trans hi⟩
  · intro a ha
    exact c4 a (fun ⟨k, hk⟩ => ha ⟨e k, hk⟩)
  · intro c hc
    obtain ⟨k, hk⟩ := hesurj c hc
    have h6 := c6' k
    rw [hk] at h6
    exact (hext c hc).1.trans h6
  · intro j hj
    obtain ⟨k, hk⟩ := hesurj (anc j) (hanc' j hj).1
    have h6 := c6' k
    rw [hk, (hanc' j hj).2] at h6
    exact (hlam j (hUall j hj)).trans h6
  · intro a p hp
    rcases c8 a p hp with ⟨k, hk, hpk⟩ | ⟨hb1, hb2, j, k, hb3, hb4⟩
    · rcases hpk with hpk | hpk
      · rcases (hext _ (hecore k)).2 hpk with h | h
        · exact Or.inl ⟨e k, hecore k, hk, h⟩
        · exact Or.inr h
      · rcases hthin k p hpk with h | h
        · rcases (hext _ (hecore k)).2 h with h' | h'
          · exact Or.inl ⟨e k, hecore k, hk, h'⟩
          · exact Or.inr h'
        · obtain ⟨hx1, hx2⟩ := st1.hXs _ (hecore k)
          have h1 := hwfle' k
          exact Or.inr (Or.inr ⟨by linarith [h.2.1], by linarith [h.1],
            by linarith [h.2.2.1], by linarith [h.2.2.2]⟩)
    · obtain ⟨hx1, -⟩ := st1.hXs _ (hecore j)
      obtain ⟨-, hx2⟩ := st1.hXs _ (hecore k)
      have h1 := hwfle' j
      have h2 := hwfle' k
      have hb3' : xs1 (e j) - wf ≤ p.1 := hb3
      have hb4' : p.1 ≤ xs1 (e k) + wf := hb4
      exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)

end Finger

/-! ### Explicit arches around the two box shapes -/

local macro "rect_int" : tactic =>
  `(tactic| (refine mem_interior_rect.2 ⟨?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> linarith))

lemma near1 {a b t s : ℝ} (h1 : a - s ≤ t) (h2 : t ≤ b + s) (h3 : a ≤ b) (hs : 0 ≤ s) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ |t - u| ≤ s := by
  rcases le_total t a with h | h
  · exact ⟨a, le_rfl, h3, by rw [abs_le]; constructor <;> linarith⟩
  · rcases le_total t b with h' | h'
    · exact ⟨t, h, h', by rw [sub_self, abs_zero]; exact hs⟩
    · exact ⟨b, h3, le_rfl, by rw [abs_le]; constructor <;> linarith⟩

/-- A rectangle inside the `s`-neighbourhood of another one. -/
lemma rect_near {a b c d a' b' c' d' s : ℝ} (hs : 0 ≤ s) (h1 : a' - s ≤ a) (h2 : b ≤ b' + s)
    (h3 : c' - s ≤ c) (h4 : d ≤ d' + s) (h5 : a' ≤ b') (h6 : c' ≤ d') :
    ∀ p ∈ rect a b c d, ∃ q ∈ rect a' b' c' d', dist p q ≤ s := by
  intro p hp
  rw [mem_rect] at hp
  obtain ⟨t1, ht1, ht2, ht3⟩ := near1 (t := p.1) (by linarith [hp.1]) (by linarith [hp.2.1])
    h5 hs
  obtain ⟨t2, hu1, hu2, hu3⟩ := near1 (t := p.2) (by linarith [hp.2.2.1])
    (by linarith [hp.2.2.2]) h6 hs
  exact ⟨(t1, t2), mem_rect.2 ⟨ht1, ht2, hu1, hu2⟩, dist_le_of_coords ht3 hu3⟩

/-- Two rectangles separated by `s` in one coordinate direction. -/
lemma rect_far {a b c d a' b' c' d' s : ℝ}
    (h : b + s ≤ a' ∨ b' + s ≤ a ∨ d + s ≤ c' ∨ d' + s ≤ c) :
    ∀ p ∈ rect a b c d, ∀ q ∈ rect a' b' c' d', s ≤ dist p q := by
  intro p hp q hq
  rw [mem_rect] at hp hq
  rcases h with h | h | h | h
  · exact le_trans (le_abs.2 (Or.inr (by linarith [hp.2.1, hq.1]))) (abs_fst_le_dist p q)
  · exact le_trans (le_abs.2 (Or.inl (by linarith [hq.2.1, hp.1]))) (abs_fst_le_dist p q)
  · exact le_trans (le_abs.2 (Or.inr (by linarith [hp.2.2.2, hq.2.2.1])))
      (abs_snd_le_dist p q)
  · exact le_trans (le_abs.2 (Or.inl (by linarith [hq.2.2.2, hp.2.2.1])))
      (abs_snd_le_dist p q)

/-- Arch of radius `[s, s']` around a box with its gate looking down: the column
`[x - w, x + w] × [Y, v + w]` and the box `[x - r, x + r] × [v + w, v + w + l]`. -/
def archB (x w r v l Y s s' : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w - s') (x - w - s) Y (v + w - s) ∪
    rect (x - r - s') (x - w - s) (v + w - s') (v + w - s) ∪
    rect (x - r - s') (x - r - s) (v + w - s') (v + w + l + s') ∪
    rect (x - r - s') (x + r + s') (v + w + l + s) (v + w + l + s') ∪
    rect (x + r + s) (x + r + s') (v + w - s') (v + w + l + s') ∪
    rect (x + w + s) (x + r + s') (v + w - s') (v + w - s) ∪
    rect (x + w + s) (x + w + s') Y (v + w - s)

/-- Arch of radius `[s, s']` around a box with its gate looking left: the column
`[x - w, x + w] × [Y, v + w]`, the arm `[x - w, u] × [v - w, v + w]` and the box
`[u, u + l] × [v - r, v + r]`. -/
def archA (x w u v r l Y s s' : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w - s') (x - w - s) Y (v + w + s') ∪
    rect (x - w - s') (u - s) (v + w + s) (v + w + s') ∪
    rect (u - s') (u - s) (v + w + s) (v + r + s') ∪
    rect (u - s') (u + l + s') (v + r + s) (v + r + s') ∪
    rect (u + l + s) (u + l + s') (v - r - s') (v + r + s') ∪
    rect (u - s') (u + l + s') (v - r - s') (v - r - s) ∪
    rect (u - s') (u - s) (v - r - s') (v - w - s) ∪
    rect (x + w + s) (u - s) (v - w - s') (v - w - s) ∪
    rect (x + w + s) (x + w + s') Y (v - w - s)

section Arches

variable {x w u r v l Y s s' κ : ℝ}

lemma archB_ru (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hY : Y < v + w - s') :
    IsRectUnion (archB x w r v l Y s s') := by
  unfold archB
  repeat' (first | (apply isRectUnion_rect <;> linarith) | apply IsRectUnion.union)

lemma archB_fat (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hY : Y < v + w - s') : Fat (archB x w r v l Y s s') := by
  unfold archB
  have f1 : Fat (rect (x - w - s') (x - w - s) Y (v + w - s) ∪
      rect (x - r - s') (x - w - s) (v + w - s') (v + w - s)) :=
    (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, v + w - (s + s') / 2), by rect_int, by rect_int⟩
  have f2 := f1.union (fat_rect (a := x - r - s') (b := x - r - s) (c := v + w - s')
    (d := v + w + l + s') (by linarith) (by linarith))
    ⟨(x - r - (s + s') / 2, v + w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f3 := f2.union (fat_rect (a := x - r - s') (b := x + r + s') (c := v + w + l + s)
    (d := v + w + l + s') (by linarith) (by linarith))
    ⟨(x - r - (s + s') / 2, v + w + l + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f4 := f3.union (fat_rect (a := x + r + s) (b := x + r + s') (c := v + w - s')
    (d := v + w + l + s') (by linarith) (by linarith))
    ⟨(x + r + (s + s') / 2, v + w + l + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f5 := f4.union (fat_rect (a := x + w + s) (b := x + r + s') (c := v + w - s')
    (d := v + w - s) (by linarith) (by linarith))
    ⟨(x + r + (s + s') / 2, v + w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  exact f5.union (fat_rect (a := x + w + s) (b := x + w + s') (c := Y) (d := v + w - s)
    (by linarith) (by linarith))
    ⟨(x + w + (s + s') / 2, v + w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩

lemma archB_near (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hY : Y < v + w - s') :
    ∀ p ∈ archB x w r v l Y s s', ∃ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect (x - r) (x + r) (v + w) (v + w + l), dist p q ≤ s' := by
  intro p hp
  unfold archB at hp
  have hs' : 0 ≤ s' := by linarith
  rcases hp with ((((((h | h) | h) | h) | h) | h) | h)
  all_goals first
    | exact Exists.imp (fun q hq => ⟨Or.inl hq.1, hq.2⟩)
        (rect_near (a' := x - w) (b' := x + w) (c' := Y) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inr hq.1, hq.2⟩)
        (rect_near (a' := x - r) (b' := x + r) (c' := v + w) (d' := v + w + l)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)

lemma archB_far (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l) :
    ∀ p ∈ archB x w r v l Y s s', ∀ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect (x - r) (x + r) (v + w) (v + w + l), s ≤ dist p q := by
  intro p hp q hq
  unfold archB at hp
  rcases hq with hq | hq <;> rcases hp with ((((((h | h) | h) | h) | h) | h) | h) <;>
    first
    | exact rect_far (Or.inl (by linarith)) p h q hq
    | exact rect_far (Or.inr (Or.inl (by linarith))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p h q hq

lemma archB_base (hs : 0 < s) (hss : s < s') (hl : 0 ≤ l) (hκ : Y + κ < v + w - s')
    (hκ0 : 0 ≤ κ) :
    ∀ p ∈ archB x w r v l Y s s', Y ≤ p.2 ∧ (p.2 ≤ Y + κ →
      (x - w - s' ≤ p.1 ∧ p.1 ≤ x - w - s) ∨ (x + w + s ≤ p.1 ∧ p.1 ≤ x + w + s')) := by
  intro p hp
  unfold archB at hp
  rcases hp with ((((((h | h) | h) | h) | h) | h) | h) <;> rw [mem_rect] at h
  · exact ⟨h.2.2.1, fun _ => Or.inl ⟨h.1, h.2.1⟩⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨h.2.2.1, fun _ => Or.inr ⟨h.1, h.2.1⟩⟩

lemma archB_footL (hss : s < s') (hκ : Y + κ < v + w - s') :
    rect (x - w - s') (x - w - s) Y (Y + κ) ⊆ archB x w r v l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archB
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩))))))

lemma archB_footR (hss : s < s') (hκ : Y + κ < v + w - s') :
    rect (x + w + s) (x + w + s') Y (Y + κ) ⊆ archB x w r v l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archB
  exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)

lemma archA_ru (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u) (hY : Y < v - r - s') :
    IsRectUnion (archA x w u v r l Y s s') := by
  unfold archA
  repeat' (first | (apply isRectUnion_rect <;> linarith) | apply IsRectUnion.union)

lemma archA_fat (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u) (hY : Y < v - r - s') :
    Fat (archA x w u v r l Y s s') := by
  unfold archA
  have f1 : Fat (rect (x - w - s') (x - w - s) Y (v + w + s') ∪
      rect (x - w - s') (u - s) (v + w + s) (v + w + s')) :=
    (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, v + w + (s + s') / 2), by rect_int, by rect_int⟩
  have f2 := f1.union (fat_rect (a := u - s') (b := u - s) (c := v + w + s)
    (d := v + r + s') (by linarith) (by linarith))
    ⟨(u - (s + s') / 2, v + w + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f3 := f2.union (fat_rect (a := u - s') (b := u + l + s') (c := v + r + s)
    (d := v + r + s') (by linarith) (by linarith))
    ⟨(u - (s + s') / 2, v + r + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f4 := f3.union (fat_rect (a := u + l + s) (b := u + l + s') (c := v - r - s')
    (d := v + r + s') (by linarith) (by linarith))
    ⟨(u + l + (s + s') / 2, v + r + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f5 := f4.union (fat_rect (a := u - s') (b := u + l + s') (c := v - r - s')
    (d := v - r - s) (by linarith) (by linarith))
    ⟨(u + l + (s + s') / 2, v - r - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f6 := f5.union (fat_rect (a := u - s') (b := u - s) (c := v - r - s')
    (d := v - w - s) (by linarith) (by linarith))
    ⟨(u - (s + s') / 2, v - r - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f7 := f6.union (fat_rect (a := x + w + s) (b := u - s) (c := v - w - s')
    (d := v - w - s) (by linarith) (by linarith))
    ⟨(u - (s + s') / 2, v - w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  exact f7.union (fat_rect (a := x + w + s) (b := x + w + s') (c := Y) (d := v - w - s)
    (by linarith) (by linarith))
    ⟨(x + w + (s + s') / 2, v - w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩

lemma archA_near (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u) (hY : Y < v - r - s') :
    ∀ p ∈ archA x w u v r l Y s s', ∃ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect (x - w) u (v - w) (v + w) ∪ rect u (u + l) (v - r) (v + r), dist p q ≤ s' := by
  intro p hp
  unfold archA at hp
  have hs' : 0 ≤ s' := by linarith
  rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals first
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inl hq.1), hq.2⟩)
        (rect_near (a' := x - w) (b' := x + w) (c' := Y) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inr hq.1), hq.2⟩)
        (rect_near (a' := x - w) (b' := u) (c' := v - w) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inr hq.1, hq.2⟩)
        (rect_near (a' := u) (b' := u + l) (c' := v - r) (d' := v + r)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)

lemma archA_far (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u) :
    ∀ p ∈ archA x w u v r l Y s s', ∀ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect (x - w) u (v - w) (v + w) ∪ rect u (u + l) (v - r) (v + r), s ≤ dist p q := by
  intro p hp q hq
  unfold archA at hp
  rcases hq with (hq | hq) | hq <;>
    rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
    | exact rect_far (Or.inl (by linarith)) p h q hq
    | exact rect_far (Or.inr (Or.inl (by linarith))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p h q hq

lemma archA_base (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r)
    (hκ : Y + κ < v - r - s') (hκ0 : 0 ≤ κ) :
    ∀ p ∈ archA x w u v r l Y s s', Y ≤ p.2 ∧ (p.2 ≤ Y + κ →
      (x - w - s' ≤ p.1 ∧ p.1 ≤ x - w - s) ∨ (x + w + s ≤ p.1 ∧ p.1 ≤ x + w + s')) := by
  intro p hp
  unfold archA at hp
  rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> rw [mem_rect] at h
  · exact ⟨h.2.2.1, fun _ => Or.inl ⟨h.1, h.2.1⟩⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨h.2.2.1, fun _ => Or.inr ⟨h.1, h.2.1⟩⟩

lemma archA_footL (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r)
    (hκ : Y + κ < v - r - s') :
    rect (x - w - s') (x - w - s) Y (Y + κ) ⊆ archA x w u v r l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archA
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩))))))))

lemma archA_footR (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r)
    (hκ : Y + κ < v - r - s') :
    rect (x + w + s) (x + w + s') Y (Y + κ) ⊆ archA x w u v r l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archA
  exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)

end Arches

/-- **Routing for the glue construction, interior boxes in arbitrary position.**

Same setting as `routing_for_glue`, without the hypothesis `hanch`.  `core i` marks the
terminals whose slot word has to be non-alternating (the boundary gates, and one chosen box
for a label without boundary gate).  Every other terminal `e` is an interior box
(`fin e`, `w ≤ r e`, `0 ≤ len e`) whose label has a core terminal; it may sit anywhere in the
slot order.  The price is a separation hypothesis with a uniform margin `δ > 0`: the box
together with its L-channel is at distance `≥ δ` from the channel and obstacle of every other
terminal (`hsepB`), from the forbidden rectangles (`hsepR`), and from the left, right and top
sides of `D` (`hsepD`).  No lead or path is assumed, and no relation between the slot of a box
and the slots of its own label.

Conclusion: as in `routing_for_glue`.  The corridors lie in the L-channels, in the
`δ`-neighbourhoods of the boxes with their channels, and in the band
`[X0, X1] × [Y - D, Y + δ]`. -/
theorem routing_for_glue_general {L : Type*} {n k : ℕ} (lab : Fin n → L)
    (isB fin core : Fin n → Prop)
    (x u v r len : Fin n → ℝ) (fa fb fc fd : Fin k → ℝ) (w D Y X0 X1 Y0 Y1 δ : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hδ : 0 < δ)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hbox : ∀ e, ¬ core e → fin e ∧ w ≤ r e ∧ 0 ≤ len e ∧ ∃ g, core g ∧ lab g = lab e)
    (hv : ∀ i, Y < v i - w) (hvr : ∀ i, ¬ isB i → Y < v i - r i) (hu : ∀ i, x i + w ≤ u i)
    (hBu : ∀ i, isB i → u i = x i + w) (hAu : ∀ i, ¬ isB i → x i + w < u i)
    (hcross : ∀ i j : Fin n, i < j → lab i ≠ lab j → u i < x j - w ∨ v j + 2 * w < v i)
    (hOb : ∀ i j : Fin n, i ≠ j →
      (isB j → u i < x j - r j ∨ x j + r j < x i - w ∨ v i < v j ∨
        (fin j ∧ v j + w + len j < v i - w ∧ x i + w < x j - r j)) ∧
      (¬ isB j → (x i + w < u j ∨ v i + w < v j - r j ∨ (fin j ∧ u j + len j < x i - w)) ∧
        (u i < u j ∨ v i + w < v j - r j ∨ v j + r j < v i - w ∨
          (fin j ∧ u j + len j < x i - w))))
    (hRect : ∀ (i : Fin n) (j : Fin k),
      (fb j < x i - w ∨ x i + w < fa j ∨ v i + w < fc j) ∧
      (fb j < x i - w ∨ u i < fa j ∨ fd j < v i - w ∨ v i + w < fc j))
    (hrectY : ∀ j, Y < fc j)
    (hsepB : ∀ e, ¬ core e → ∀ i, i ≠ e →
      ∀ p ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
      ∀ q ∈ lLead x u v w Y i ∪ tOb isB fin x u v r len w i, δ ≤ dist p q)
    (hsepR : ∀ e, ¬ core e → ∀ j,
      ∀ p ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
      ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j), δ ≤ dist p q)
    (hsepD : ∀ e, ¬ core e → ∀ p ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
      X0 + δ ≤ p.1 ∧ p.1 + δ ≤ X1 ∧ p.2 + δ ≤ Y1)
    (hX0 : ∀ i, X0 ≤ x i - w) (hX1 : ∀ i, u i ≤ X1) (hY0 : Y0 ≤ Y - D)
    (hY1 : ∀ i, v i + w ≤ Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lLead x u v w Y i ⊆ C (lab i)) ∧
      (∀ i, tGate isB x u v w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ tOb isB fin x u v r len w j ⊆ tGate isB x u v w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (tOb isB fin x u v r len w j)) ∧
      (∀ a, Disjoint (C a) (glueForbidden isB fin x u v r len w fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lLead x u v w Y i) ∨
        (∃ e, ¬ core e ∧ ∃ q ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
          dist p q ≤ δ) ∨
        (Y - D ≤ p.2 ∧ p.2 ≤ Y + δ ∧ X0 ≤ p.1 ∧ p.1 ≤ X1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  classical
  have hfree : ∀ i j, i ≠ j →
      Disjoint (lLead x u v w Y i) (tOb isB fin x u v r len w j) :=
    fun i j hij => lLead_disjoint_tOb (hu i) (hOb i j hij).1 (hOb i j hij).2
  have hrectd : ∀ i j, Disjoint (lLead x u v w Y i) (rect (fa j) (fb j) (fc j) (fd j)) :=
    fun i j => lLead_disjoint_rect
      ((hRect i j).1.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h))
        (fun h => Or.inr (Or.inr (Or.inl h)))))
      (hRect i j).2
  -- a channel meets its own obstacle only in its gate
  have own : ∀ i p, p ∈ lLead x u v w Y i → p ∈ tOb isB fin x u v r len w i →
      p ∈ tGate isB x u v w i := by
    intro i p hp hs
    unfold lLead at hp
    rw [Set.mem_union, mem_rect, mem_rect] at hp
    rcases hs with ⟨hB, c1, c2, c3, -⟩ | ⟨hA, c1, -, c3, c4⟩
    · have := hBu i hB
      refine Or.inl ⟨hB, ?_, ?_, ?_⟩
      · rcases hp with hp | hp <;> exact hp.1
      · rcases hp with hp | hp <;> linarith [hp.2.1]
      · rcases hp with hp | hp <;> exact le_antisymm hp.2.2.2 c3
    · have := hAu i hA
      rcases hp with hp | hp
      · exfalso
        linarith [hp.2.1]
      · exact Or.inr ⟨hA, le_antisymm hp.2.1 c1, hp.2.2.1, hp.2.2.2⟩
  have key : ∀ i j p, p ∈ lLead x u v w Y i → p ∈ tOb isB fin x u v r len w j →
      i = j ∧ p ∈ tGate isB x u v w j := by
    intro i j p hp hs
    by_cases e : i = j
    · subst e
      exact ⟨rfl, own i p hp hs⟩
    · exact absurd hs (Set.disjoint_left.1 (hfree i j e) hp)
  have hgate : ∀ i, tGate isB x u v w i ⊆ lLead x u v w Y i := by
    intro i p hp
    have := hv i
    have := hu i
    unfold lLead
    rw [Set.mem_union, mem_rect, mem_rect]
    rcases hp with ⟨-, c1, c2, c3⟩ | ⟨-, c1, c2, c3⟩
    · exact Or.inl ⟨c1, c2, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, c2, c3⟩
  have hLF : ∀ i, Disjoint (lLead x u v w Y i)
      (glueForbidden isB fin x u v r len w fa fb fc fd) := by
    intro i
    rw [Set.disjoint_left]
    intro p hp hF
    unfold glueForbidden at hF
    rcases hF with ⟨hs, hg⟩ | hr
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
      exact hg (Set.mem_iUnion.2 ⟨j, (key i j p hp hj).2⟩)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hr
      exact Set.disjoint_left.1 (hrectd i j) hp hj
  -- margins
  obtain ⟨ε, hε, hεle⟩ := exists_pos_lb
    (fun i : Fin n => min (v i - w - Y) (min (if isB i then 1 else v i - r i - Y)
      (if isB i then 1 else u i - x i - w)))
    (by
      intro i
      refine lt_min (by linarith [hv i]) (lt_min ?_ ?_)
      · by_cases h : isB i
        · rw [if_pos h]; exact one_pos
        · rw [if_neg h]; linarith [hvr i h]
      · by_cases h : isB i
        · rw [if_pos h]; exact one_pos
        · rw [if_neg h]; linarith [hAu i h])
  have e1 : ∀ i, ε ≤ v i - w - Y := fun i => (hεle i).trans (min_le_left _ _)
  have e2 : ∀ i, ¬ isB i → ε ≤ v i - r i - Y := by
    intro i h
    have := ((hεle i).trans (min_le_right _ _)).trans (min_le_left _ _)
    rwa [if_neg h] at this
  have e3 : ∀ i, ¬ isB i → ε ≤ u i - x i - w := by
    intro i h
    have := ((hεle i).trans (min_le_right _ _)).trans (min_le_right _ _)
    rwa [if_neg h] at this
  obtain ⟨μ, hμ, hμε, hμδ, hμD⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ ε ∧ μ ≤ δ ∧ μ ≤ D :=
    ⟨min ε (min δ D), lt_min hε (lt_min hδ hD), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the leads
  have hLru : ∀ i, IsRectUnion (lLead x u v w Y i) := by
    intro i
    have := hv i
    have := hu i
    unfold lLead
    exact (isRectUnion_rect (by linarith) (by linarith)).union
      (isRectUnion_rect (by linarith) (by linarith))
  have hLfat : ∀ i, Fat (lLead x u v w Y i) := by
    intro i
    have := hv i
    have := hu i
    unfold lLead
    exact (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x i, v i), by rect_int, by rect_int⟩
  have hLstub : ∀ i, rect (x i - w) (x i + w) Y (Y + μ / 2) ⊆ lLead x u v w Y i := by
    intro i p hp
    rw [mem_rect] at hp
    unfold lLead
    exact Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [e1 i, hp.2.2.2]⟩)
  have hLbase : ∀ i, ∀ p ∈ lLead x u v w Y i,
      Y ≤ p.2 ∧ (p.2 ≤ Y + μ / 2 → x i - w ≤ p.1 ∧ p.1 ≤ x i + w) := by
    intro i p hp
    unfold lLead at hp
    rcases hp with hp | hp <;> rw [mem_rect] at hp
    · exact ⟨hp.2.2.1, fun _ => ⟨hp.1, hp.2.1⟩⟩
    · exact ⟨by linarith [hv i, hp.2.2.1], fun h => by exfalso; linarith [e1 i, hp.2.2.1]⟩
  have hcolmem : ∀ i (t : ℝ), x i - w ≤ t → t ≤ x i + w → (t, Y) ∈ lLead x u v w Y i := by
    intro i t h1 h2
    have := hv i
    unfold lLead
    exact Or.inl (mem_rect.2 ⟨h1, h2, le_rfl, by dsimp only; linarith⟩)
  have sepx : ∀ e, ¬ core e → ∀ i, i ≠ e →
      x e + 2 * w + δ ≤ x i ∨ x i + 2 * w + δ ≤ x e := by
    intro e he i hie
    rcases lt_or_gt_of_ne hie with h | h
    · right
      have h1 := hx i e h
      have hd := hsepB e he i hie (x e - w, Y) (Or.inl (hcolmem e _ le_rfl (by linarith)))
        (x i + w, Y) (Or.inl (hcolmem i _ (by linarith) le_rfl))
      have hd2 : dist ((x e - w, Y) : ℝ × ℝ) (x i + w, Y) ≤ x e - w - (x i + w) := by
        refine dist_le_of_coords (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> dsimp only <;>
          linarith
      linarith
    · left
      have h1 := hx e i h
      have hd := hsepB e he i hie (x e + w, Y) (Or.inl (hcolmem e _ (by linarith) le_rfl))
        (x i - w, Y) (Or.inl (hcolmem i _ le_rfl (by linarith)))
      have hd2 : dist ((x e + w, Y) : ℝ × ℝ) (x i - w, Y) ≤ x i - w - (x e + w) := by
        refine dist_le_of_coords (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> dsimp only <;>
          linarith
      linarith
  -- the boxes as rectangles
  have htB : ∀ j, isB j → fin j → ∀ q, q ∈ tOb isB fin x u v r len w j ↔
      q ∈ rect (x j - r j) (x j + r j) (v j + w) (v j + w + len j) := by
    intro j hB hf q
    rw [mem_rect]
    constructor
    · rintro (⟨-, a, b, c, d⟩ | ⟨h, -⟩)
      · exact ⟨a, b, c, d hf⟩
      · exact absurd hB h
    · rintro ⟨a, b, c, d⟩
      exact Or.inl ⟨hB, a, b, c, fun _ => d⟩
  have htA : ∀ j, ¬ isB j → fin j → ∀ q, q ∈ tOb isB fin x u v r len w j ↔
      q ∈ rect (u j) (u j + len j) (v j - r j) (v j + r j) := by
    intro j hA hf q
    rw [mem_rect]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, a, b, c, d⟩)
      · exact absurd h hA
      · exact ⟨a, b hf, c, d⟩
    · rintro ⟨a, b, c, d⟩
      exact Or.inr ⟨hA, a, fun _ => b, c, d⟩
  -- the arches
  obtain ⟨Af, hAfB, hAfA⟩ : ∃ Af : Fin n → ℝ → ℝ → Set (ℝ × ℝ),
      (∀ j, isB j → ∀ s s', Af j s s' = archB (x j) w (r j) (v j) (len j) Y s s') ∧
      (∀ j, ¬ isB j → ∀ s s', Af j s s' = archA (x j) w (u j) (v j) (r j) (len j) Y s s') :=
    ⟨fun j s s' => if isB j then archB (x j) w (r j) (v j) (len j) Y s s'
      else archA (x j) w (u j) (v j) (r j) (len j) Y s s',
      fun j h s s' => if_pos h, fun j h s s' => if_neg h⟩
  have hnear : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ μ / 4 → ∀ p ∈ Af j s s',
      ∃ q ∈ lLead x u v w Y j ∪ tOb isB fin x u v r len w j, dist p q ≤ s' := by
    intro j hj s s' hs hss hs' p hp
    obtain ⟨hfin, hwr, hlen, -⟩ := hbox j hj
    by_cases hB : isB j
    · rw [hAfB j hB] at hp
      obtain ⟨q, hq, hd⟩ := archB_near hw hs hss hwr hlen (by linarith [e1 j]) p hp
      refine ⟨q, ?_, hd⟩
      rcases hq with hq | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inr ((htB j hB hfin q).2 hq)
    · rw [hAfA j hB] at hp
      obtain ⟨q, hq, hd⟩ := archA_near hw hs hss hwr hlen (by linarith [e3 j hB])
        (by linarith [e2 j hB]) p hp
      refine ⟨q, ?_, hd⟩
      rcases hq with (hq | hq) | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inl (Or.inr hq)
      · exact Or.inr ((htA j hB hfin q).2 hq)
  have hfar : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ μ / 4 → ∀ p ∈ Af j s s',
      ∀ q ∈ lLead x u v w Y j ∪ tOb isB fin x u v r len w j, s ≤ dist p q := by
    intro j hj s s' hs hss hs' p hp q hq
    obtain ⟨hfin, hwr, hlen, -⟩ := hbox j hj
    by_cases hB : isB j
    · rw [hAfB j hB] at hp
      refine archB_far hs hss hwr hlen p hp q ?_
      rcases hq with (hq | hq) | hq
      · exact Or.inl hq
      · rw [mem_rect] at hq
        have := hBu j hB
        exact Or.inl (mem_rect.2 ⟨hq.1, by linarith [hq.2.1], by linarith [hv j, hq.2.2.1],
          hq.2.2.2⟩)
      · exact Or.inr ((htB j hB hfin q).1 hq)
    · rw [hAfA j hB] at hp
      refine archA_far hw hs hss hwr hlen (by linarith [e3 j hB]) p hp q ?_
      rcases hq with (hq | hq) | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inl (Or.inr hq)
      · exact Or.inr ((htA j hB hfin q).1 hq)
  have hS : PoleSys core x w Y (μ / 2) (μ / 4) X0 X1
      (fun j => lLead x u v w Y j ∪ tOb isB fin x u v r len w j) (lLead x u v w Y) Af
      (glueForbidden isB fin x u v r len w fa fb fc fd) :=
    { hw := hw
      hκ0 := by linarith
      hρ0 := by linarith
      hρκ := by linarith
      hxB := by
        intro j j' hj hj' hne
        rcases sepx j hj j' (Ne.symm hne) with h | h
        · left; linarith
        · right; linarith
      hXB := by
        intro j hj
        have h1 := (hsepD j hj (x j - w, Y) (Or.inl (hcolmem j _ le_rfl (by linarith)))).1
        have h2 := (hsepD j hj (x j + w, Y) (Or.inl (hcolmem j _ (by linarith) le_rfl))).2.1
        have h1' : X0 + δ ≤ x j - w := h1
        have h2' : x j + w + δ ≤ X1 := h2
        constructor <;> linarith
      hLamK := fun j _ => Set.subset_union_left
      hLamru := fun j _ => hLru j
      hLamfat := fun j _ => hLfat j
      hLamstub := fun j _ => hLstub j
      hLamF := fun j _ => hLF j
      hKbase := by
        intro j hj p hp
        rcases hp with hp | hp
        · exact hLbase j p hp
        · rcases hp with ⟨hB, -, -, c3, -⟩ | ⟨hA, -, -, c3, -⟩
          · exact ⟨by linarith [hv j], fun h => by exfalso; linarith [e1 j]⟩
          · exact ⟨by linarith [hvr j hA], fun h => by exfalso; linarith [e2 j hA]⟩
      hKK := by
        intro j j' hj hj' hne p hp q hq
        have := hsepB j hj j' (Ne.symm hne) p hp q hq
        linarith
      hAru := by
        intro j hj s s' hs hss hs'
        obtain ⟨hfin, hwr, hlen, -⟩ := hbox j hj
        by_cases hB : isB j
        · rw [hAfB j hB]
          exact archB_ru hw hs hss hwr hlen (by linarith [e1 j])
        · rw [hAfA j hB]
          exact archA_ru hw hs hss hwr hlen (by linarith [e3 j hB]) (by linarith [e2 j hB])
      hAfat := by
        intro j hj s s' hs hss hs'
        obtain ⟨hfin, hwr, hlen, -⟩ := hbox j hj
        by_cases hB : isB j
        · rw [hAfB j hB]
          exact archB_fat hw hs hss hwr hlen (by linarith [e1 j])
        · rw [hAfA j hB]
          exact archA_fat hw hs hss hwr hlen (by linarith [e3 j hB]) (by linarith [e2 j hB])
      hAfootL := by
        intro j hj s s' hs hss hs'
        obtain ⟨hfin, hwr, hlen, -⟩ := hbox j hj
        by_cases hB : isB j
        · rw [hAfB j hB]
          exact archB_footL hss (by linarith [e1 j])
        · rw [hAfA j hB]
          exact archA_footL hw hs hss hwr (by linarith [e2 j hB])
      hAfootR := by
        intro j hj s s' hs hss hs'
        obtain ⟨hfin, hwr, hlen, -⟩ := hbox j hj
        by_cases hB : isB j
        · rw [hAfB j hB]
          exact archB_footR hss (by linarith [e1 j])
        · rw [hAfA j hB]
          exact archA_footR hw hs hss hwr (by linarith [e2 j hB])
      hAbase := by
        intro j hj s s' hs hss hs'
        obtain ⟨hfin, hwr, hlen, -⟩ := hbox j hj
        by_cases hB : isB j
        · rw [hAfB j hB]
          exact archB_base hs hss hlen (by linarith [e1 j]) (by linarith)
        · rw [hAfA j hB]
          exact archA_base hw hs hss hwr (by linarith [e2 j hB]) (by linarith)
      hAnear := hnear
      hAfar := hfar
      hAF := by
        intro j hj s s' hs hss hs'
        rw [Set.disjoint_left]
        intro p hp hF
        obtain ⟨q, hq, hd⟩ := hnear j hj s s' hs hss hs' p hp
        unfold glueForbidden at hF
        rcases hF with ⟨hs1, -⟩ | hr
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs1
          by_cases e : i = j
          · rw [e] at hi
            have := hfar j hj s s' hs hss hs' p hp p (Or.inr hi)
            rw [dist_self] at this
            linarith
          · have := hsepB j hj i e q hq p (Or.inr hi)
            rw [dist_comm] at this
            linarith
        · obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hr
          have := hsepR j hj j' q hq p hj'
          rw [dist_comm] at this
          linarith
      hFY := by
        intro p hF
        unfold glueForbidden at hF
        rcases hF with ⟨hs1, -⟩ | hr
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs1
          rcases hj with ⟨-, -, -, c3, -⟩ | ⟨hA, -, -, c3, -⟩
          · linarith [hv j]
          · linarith [hvr j hA]
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hr
          rw [mem_rect] at hj
          linarith [hrectY j, hj.2.2.1] }
  have st : FState core x w Y (μ / 2) (μ / 4) X0 X1 (Y - D)
      (fun j => lLead x u v w Y j ∪ tOb isB fin x u v r len w j)
      (glueForbidden isB fin x u v r len w fa fb fc fd) lab
      (Finset.univ.filter (fun j => ¬ core j)) Y (μ / 2) (μ / 4) (lLead x u v w Y) x
      (fun _ => w) :=
    { hU := fun j hj => (Finset.mem_filter.1 hj).2
      hρ := by linarith
      hρ0 := le_rfl
      hκ := by linarith
      hY := le_rfl
      hYb := by linarith
      hru := fun c _ => hLru c
      hfat := fun c _ => hLfat c
      hws := fun _ _ => hw
      hstub := fun c _ => hLstub c
      hbase := fun c _ => hLbase c
      hdisj := by
        intro c c' _ _ hne
        rw [Set.disjoint_left]
        intro p hp hp'
        rcases lt_or_gt_of_ne (fun e => hne (congrArg lab e)) with h | h
        · exact lLead_false (hx c c' h) (hcross c c' h hne) hp hp'
        · exact lLead_false (hx c' c h) (hcross c' c h (Ne.symm hne)) hp' hp
      hF := fun c _ => hLF c
      hK := by
        intro j hj c hc p hp q hq
        have hjc := (Finset.mem_filter.1 hj).2
        have hne : c ≠ j := fun e => hjc (e ▸ hc)
        have := hsepB j hjc c hne q hq p (Or.inl hp)
        rw [dist_comm] at this
        linarith
      hstrip := by
        intro j hj c hc p hp hp2
        have hjc := (Finset.mem_filter.1 hj).2
        have hne : c ≠ j := fun e => hjc (e ▸ hc)
        obtain ⟨hx1, hx2⟩ := (hLbase c p hp).2 hp2
        rcases sepx j hjc c hne with h | h
        · right; linarith
        · left; linarith
      hord := by
        intro c c' _ _ h
        have := hx c c' h
        linarith
      hXs := by
        intro c _
        exact ⟨hX0 c, by linarith [hu c, hX1 c]⟩ }
  obtain ⟨C, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := pole_routing hS st
    (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hcore
    (fun j hj => (hbox j hj).2.2.2)
  have hlead : ∀ i, lLead x u v w Y i ⊆ C (lab i) := by
    intro i
    by_cases h : core i
    · exact q6 i h
    · exact q7 i h
  have hin : ∀ a j, C a ∩ tOb isB fin x u v r len w j ⊆ tGate isB x u v w j := by
    rintro a j p ⟨hpC, hps⟩
    by_contra hng
    refine Set.disjoint_left.1 (q8 a) hpC (Or.inl ⟨Set.mem_iUnion.2 ⟨j, hps⟩, ?_⟩)
    intro hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hg
    obtain ⟨e, -⟩ := key i j p (hgate i hi) hps
    subst e
    exact hng hi
  have hCrect : ∀ a j, Disjoint (C a) (rect (fa j) (fb j) (fc j) (fd j)) := by
    intro a j
    rw [Set.disjoint_left]
    intro p hp hr
    exact Set.disjoint_left.1 (q8 a) hp (Or.inr (Set.mem_iUnion.2 ⟨j, hr⟩))
  have hDbox : ∀ a, C a ⊆ rect X0 X1 Y0 Y1 := by
    intro a p hp
    have hex : ∃ i, lab i = a := by
      by_contra hc
      rw [q4 a hc] at hp
      exact hp
    obtain ⟨i0, -⟩ := hex
    rw [mem_rect]
    rcases q9 a p hp with ⟨i, -, -, hpi⟩ | h
    · have := hv i
      have := hu i
      have := hX0 i
      have := hX1 i
      have := hY1 i
      unfold lLead at hpi
      rw [Set.mem_union, mem_rect, mem_rect] at hpi
      rcases hpi with q | q
      · exact ⟨by linarith [q.1], by linarith [q.2.1], by linarith [q.2.2.1],
          by linarith [q.2.2.2]⟩
      · exact ⟨by linarith [q.1], by linarith [q.2.1], by linarith [q.2.2.1],
          by linarith [q.2.2.2]⟩
    · rcases h with ⟨j, hj, q, hq, hd⟩ | ⟨b1, b2, b3, b4⟩
      · obtain ⟨d1, d2, d3⟩ := hsepD j hj q hq
        have a1 := abs_le.1 ((abs_fst_le_dist p q).trans hd)
        have a2 := abs_le.1 ((abs_snd_le_dist p q).trans hd)
        have hb := (hS.hKbase j hj q hq).1
        exact ⟨by linarith [a1.1], by linarith [a1.2], by linarith [a2.1], by linarith [a2.2]⟩
      · exact ⟨b3, b4, by linarith, by linarith [e1 i0, hY1 i0]⟩
  refine ⟨C, q1, q2, q3, q4, q5, hlead, fun i => (hgate i).trans (hlead i), hin, ?_, q8,
    hDbox, ?_, q10,
    exists_uniform_sep_closed lab C _ q1 (fun j => isClosed_rect _ _ _ _) hCrect q4⟩
  · intro a j hne
    rw [Set.disjoint_left]
    intro p hpC hps
    exact Set.disjoint_left.1 (q5 a (lab j) hne) hpC (hlead j (hgate j (hin a j ⟨hpC, hps⟩)))
  · intro a p hp
    rcases q9 a p hp with ⟨c, -, hc, hpc⟩ | h
    · exact Or.inl ⟨c, hc, hpc⟩
    · rcases h with ⟨j, hj, q, hq, hd⟩ | ⟨b1, b2, b3, b4⟩
      · exact Or.inr (Or.inl ⟨j, hj, q, hq, by linarith⟩)
      · exact Or.inr (Or.inr ⟨b1, by linarith, b3, b4⟩)

/-- The hypotheses of `routing_for_glue_general` are consistent in a case where the slot word
alternates: two upward strips with labels `0`, `1` over the slots `0`, `30`, and two interior
boxes with labels `1`, `0` over the slots `10`, `20`.  The slot word is `0, 1, 0, 1`, so
`routing_for_glue` does not apply (`hanch` fails for both boxes). -/
example : ∃ C : ℕ → Set (ℝ × ℝ), (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
    IsConnected (C 0) ∧ IsConnected (C 1) := by
  have hcast : ∀ i : Fin 4, (0 : ℝ) ≤ ((i : ℕ) : ℝ) ∧ ((i : ℕ) : ℝ) ≤ 3 := by
    intro i
    have h := i.isLt
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : (i : ℕ) ≤ 3)⟩
  have hstep : ∀ i j : Fin 4, i < j → ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by
    intro i j h
    exact_mod_cast (Fin.lt_def.1 h)
  have hKx : ∀ (i : Fin 4), ∀ p ∈ lLead (fun i : Fin 4 => 10 * ((i : ℕ) : ℝ))
      (fun i => 10 * ((i : ℕ) : ℝ) + 1 / 2) (fun _ => 5) (1 / 2) 0 i ∪
      tOb (fun _ => True) (fun i => (i : ℕ) = 1 ∨ (i : ℕ) = 2)
        (fun i : Fin 4 => 10 * ((i : ℕ) : ℝ)) (fun i => 10 * ((i : ℕ) : ℝ) + 1 / 2)
        (fun _ => 5) (fun _ => 1) (fun _ => 2) (1 / 2) i,
      10 * ((i : ℕ) : ℝ) - 1 ≤ p.1 ∧ p.1 ≤ 10 * ((i : ℕ) : ℝ) + 1 ∧
        (((i : ℕ) = 1 ∨ (i : ℕ) = 2) → p.2 ≤ 8) := by
    intro i p hp
    rcases hp with (hp | hp) | hp
    · rw [mem_rect] at hp
      dsimp only at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], fun _ => by linarith [hp.2.2.2]⟩
    · rw [mem_rect] at hp
      dsimp only at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], fun _ => by linarith [hp.2.2.2]⟩
    · rcases hp with ⟨-, a, b, c, d⟩ | ⟨h, -⟩
      · dsimp only at a b d
        exact ⟨by linarith, by linarith, fun h => by have := d h; linarith⟩
      · exact absurd trivial h
  obtain ⟨C, -, -, h3, -, h5, -⟩ := routing_for_glue_general (k := 0)
    (fun i : Fin 4 => (i : ℕ) % 2) (fun _ => True) (fun i => (i : ℕ) = 1 ∨ (i : ℕ) = 2)
    (fun i => (i : ℕ) = 0 ∨ (i : ℕ) = 3)
    (fun i : Fin 4 => 10 * ((i : ℕ) : ℝ)) (fun i => 10 * ((i : ℕ) : ℝ) + 1 / 2)
    (fun _ => 5) (fun _ => 1) (fun _ => 2)
    (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
    (1 / 2) 1 0 (-5) 40 (-1) 20 1 (by norm_num) one_pos one_pos
    (by
      intro i j h
      have := hstep i j h
      linarith)
    (by
      intro i j k l hi hj hk hl hij hjk hkl _ _
      exfalso
      have h1 := Fin.lt_def.1 hij
      have h2 := Fin.lt_def.1 hjk
      have h3 := Fin.lt_def.1 hkl
      have h4 := l.isLt
      omega)
    (by
      intro e he
      have h4 := e.isLt
      have hfin : (e : ℕ) = 1 ∨ (e : ℕ) = 2 := by omega
      refine ⟨hfin, by norm_num, by norm_num, ?_⟩
      rcases hfin with h | h
      · exact ⟨⟨3, by norm_num⟩, Or.inr rfl, by show 3 % 2 = (e : ℕ) % 2; omega⟩
      · exact ⟨⟨0, by norm_num⟩, Or.inl rfl, by show 0 % 2 = (e : ℕ) % 2; omega⟩)
    (by intro i; norm_num)
    (by intro i h; exact absurd trivial h)
    (fun i => le_rfl)
    (fun i _ => rfl)
    (by intro i h; exact absurd trivial h)
    (by
      intro i j h _
      left
      have := hstep i j h
      linarith)
    (by
      intro i j hij
      refine ⟨fun _ => ?_, fun h => absurd trivial h⟩
      have hval : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval with h | h
      · left
        have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
        linarith
      · right; left
        have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        linarith)
    (fun i j => j.elim0) (fun j => j.elim0)
    (by
      intro e _ i hie p hp q hq
      obtain ⟨p1, p2, -⟩ := hKx e p hp
      obtain ⟨q1, q2, -⟩ := hKx i q hq
      have hval : (i : ℕ) ≠ e := fun h => hie (Fin.ext h)
      rcases Nat.lt_or_gt_of_ne hval with h | h
      · have : ((i : ℕ) : ℝ) + 1 ≤ ((e : ℕ) : ℝ) := by exact_mod_cast h
        exact (lt_dist_of_fst (Or.inr (by linarith))).le
      · have : ((e : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
        exact (lt_dist_of_fst (Or.inl (by linarith))).le)
    (fun e _ j => j.elim0)
    (by
      intro e he p hp
      have h4 := e.isLt
      have hfin : (e : ℕ) = 1 ∨ (e : ℕ) = 2 := by omega
      obtain ⟨p1, p2, p3⟩ := hKx e p hp
      have hc := hcast e
      have := p3 hfin
      exact ⟨by linarith, by linarith, by linarith⟩)
    (by
      intro i
      have := hcast i
      linarith)
    (by
      intro i
      have := hcast i
      linarith)
    (by norm_num)
    (by intro i; norm_num)
  exact ⟨C, h5, h3 0 ⟨0, rfl⟩, h3 1 ⟨1, rfl⟩⟩

/-! ### The margin `δ` from plain disjointness -/

lemma isCompact_rect (a b c d : ℝ) : IsCompact (rect a b c d) := by
  unfold rect
  exact isCompact_Icc.prod isCompact_Icc

/-- A compact set and a disjoint closed set are a positive distance apart. -/
lemma exists_pos_dist {S G : Set (ℝ × ℝ)} (hS : IsCompact S) (hG : IsClosed G)
    (hd : Disjoint S G) : ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S, ∀ q ∈ G, r ≤ dist p q := by
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hS hG hd
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro p hp q hq
  have h1 := h p hp q hq
  rw [edist_nndist, ENNReal.coe_lt_coe] at h1
  have h2 : (r : ℝ) < dist p q := by
    rw [← coe_nndist]
    exact_mod_cast h1
  exact h2.le

lemma tOb_eq_rect_B {n : ℕ} {isB fin : Fin n → Prop} {x u v r len : Fin n → ℝ} {w : ℝ}
    {i : Fin n} (hB : isB i) (hf : fin i) : tOb isB fin x u v r len w i =
      rect (x i - r i) (x i + r i) (v i + w) (v i + w + len i) := by
  ext p
  rw [mem_rect]
  constructor
  · rintro (⟨-, a, b, c, d⟩ | ⟨h, -⟩)
    · exact ⟨a, b, c, d hf⟩
    · exact absurd hB h
  · rintro ⟨a, b, c, d⟩
    exact Or.inl ⟨hB, a, b, c, fun _ => d⟩

lemma tOb_eq_rect_A {n : ℕ} {isB fin : Fin n → Prop} {x u v r len : Fin n → ℝ} {w : ℝ}
    {i : Fin n} (hA : ¬ isB i) (hf : fin i) : tOb isB fin x u v r len w i =
      rect (u i) (u i + len i) (v i - r i) (v i + r i) := by
  ext p
  rw [mem_rect]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, a, b, c, d⟩)
    · exact absurd h hA
    · exact ⟨a, b hf, c, d⟩
  · rintro ⟨a, b, c, d⟩
    exact Or.inr ⟨hA, a, fun _ => b, c, d⟩

lemma isCompact_tOb {n : ℕ} {isB fin : Fin n → Prop} {x u v r len : Fin n → ℝ} {w : ℝ}
    {i : Fin n} (hf : fin i) : IsCompact (tOb isB fin x u v r len w i) := by
  by_cases hB : isB i
  · rw [tOb_eq_rect_B hB hf]
    exact isCompact_rect _ _ _ _
  · rw [tOb_eq_rect_A hB hf]
    exact isCompact_rect _ _ _ _

lemma isClosed_tOb {n : ℕ} (isB fin : Fin n → Prop) (x u v r len : Fin n → ℝ) (w : ℝ)
    (i : Fin n) : IsClosed (tOb isB fin x u v r len w i) := by
  by_cases hf : fin i
  · exact (isCompact_tOb hf).isClosed
  · by_cases hB : isB i
    · have e : tOb isB fin x u v r len w i =
          Set.Icc (x i - r i) (x i + r i) ×ˢ Set.Ici (v i + w) := by
        ext p
        rw [Set.mem_prod, Set.mem_Icc, Set.mem_Ici]
        constructor
        · rintro (⟨-, a, b, c, -⟩ | ⟨h, -⟩)
          · exact ⟨⟨a, b⟩, c⟩
          · exact absurd hB h
        · rintro ⟨⟨a, b⟩, c⟩
          exact Or.inl ⟨hB, a, b, c, fun h => absurd h hf⟩
      rw [e]
      exact isClosed_Icc.prod isClosed_Ici
    · have e : tOb isB fin x u v r len w i =
          Set.Ici (u i) ×ˢ Set.Icc (v i - r i) (v i + r i) := by
        ext p
        rw [Set.mem_prod, Set.mem_Icc, Set.mem_Ici]
        constructor
        · rintro (⟨h, -⟩ | ⟨-, a, -, c, d⟩)
          · exact absurd h hB
          · exact ⟨a, c, d⟩
        · rintro ⟨a, c, d⟩
          exact Or.inr ⟨hB, a, fun h => absurd h hf, c, d⟩
      rw [e]
      exact isClosed_Ici.prod isClosed_Icc

/-- **`routing_for_glue_general` with disjointness hypotheses.**  The margin `δ` is obtained
by compactness: it is enough that every interior box together with its L-channel is disjoint
from the channel and the obstacle of every other terminal (`hdisjB`), that the box is disjoint
from the forbidden rectangles (`hdisjR`), and that box and channel lie strictly inside the
left, right and top sides of `D` (`hinD`). -/
theorem routing_for_glue_general_of_disjoint {L : Type*} {n k : ℕ} (lab : Fin n → L)
    (isB fin core : Fin n → Prop)
    (x u v r len : Fin n → ℝ) (fa fb fc fd : Fin k → ℝ) (w D Y X0 X1 Y0 Y1 : ℝ)
    (hw : 0 < w) (hD : 0 < D)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hbox : ∀ e, ¬ core e → fin e ∧ w ≤ r e ∧ 0 ≤ len e ∧ ∃ g, core g ∧ lab g = lab e)
    (hv : ∀ i, Y < v i - w) (hvr : ∀ i, ¬ isB i → Y < v i - r i) (hu : ∀ i, x i + w ≤ u i)
    (hBu : ∀ i, isB i → u i = x i + w) (hAu : ∀ i, ¬ isB i → x i + w < u i)
    (hcross : ∀ i j : Fin n, i < j → lab i ≠ lab j → u i < x j - w ∨ v j + 2 * w < v i)
    (hOb : ∀ i j : Fin n, i ≠ j →
      (isB j → u i < x j - r j ∨ x j + r j < x i - w ∨ v i < v j ∨
        (fin j ∧ v j + w + len j < v i - w ∧ x i + w < x j - r j)) ∧
      (¬ isB j → (x i + w < u j ∨ v i + w < v j - r j ∨ (fin j ∧ u j + len j < x i - w)) ∧
        (u i < u j ∨ v i + w < v j - r j ∨ v j + r j < v i - w ∨
          (fin j ∧ u j + len j < x i - w))))
    (hRect : ∀ (i : Fin n) (j : Fin k),
      (fb j < x i - w ∨ x i + w < fa j ∨ v i + w < fc j) ∧
      (fb j < x i - w ∨ u i < fa j ∨ fd j < v i - w ∨ v i + w < fc j))
    (hrectY : ∀ j, Y < fc j)
    (hdisjB : ∀ e, ¬ core e → ∀ i, i ≠ e →
      Disjoint (lLead x u v w Y e ∪ tOb isB fin x u v r len w e)
        (lLead x u v w Y i ∪ tOb isB fin x u v r len w i))
    (hdisjR : ∀ e, ¬ core e → ∀ j,
      Disjoint (tOb isB fin x u v r len w e) (rect (fa j) (fb j) (fc j) (fd j)))
    (hinD : ∀ e, ¬ core e → ∀ p ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
      X0 < p.1 ∧ p.1 < X1 ∧ p.2 < Y1)
    (hX0 : ∀ i, X0 ≤ x i - w) (hX1 : ∀ i, u i ≤ X1) (hY0 : Y0 ≤ Y - D)
    (hY1 : ∀ i, v i + w ≤ Y1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lLead x u v w Y i ⊆ C (lab i)) ∧
      (∀ i, tGate isB x u v w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ tOb isB fin x u v r len w j ⊆ tGate isB x u v w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (tOb isB fin x u v r len w j)) ∧
      (∀ a, Disjoint (C a) (glueForbidden isB fin x u v r len w fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lLead x u v w Y i) ∨
        (∃ e, ¬ core e ∧ ∃ q ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
          dist p q ≤ δ) ∨
        (Y - D ≤ p.2 ∧ p.2 ≤ Y + δ ∧ X0 ≤ p.1 ∧ p.1 ≤ X1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  classical
  have hrectd : ∀ i j, Disjoint (lLead x u v w Y i) (rect (fa j) (fb j) (fc j) (fd j)) :=
    fun i j => lLead_disjoint_rect
      ((hRect i j).1.elim Or.inl (fun h => h.elim (fun h => Or.inr (Or.inl h))
        (fun h => Or.inr (Or.inr (Or.inl h)))))
      (hRect i j).2
  have hKclosed : ∀ i, IsClosed (lLead x u v w Y i ∪ tOb isB fin x u v r len w i) := by
    intro i
    refine IsClosed.union ?_ (isClosed_tOb isB fin x u v r len w i)
    unfold lLead
    exact (isClosed_rect _ _ _ _).union (isClosed_rect _ _ _ _)
  have hKcompact : ∀ e, ¬ core e →
      IsCompact (lLead x u v w Y e ∪ tOb isB fin x u v r len w e) := by
    intro e he
    refine IsCompact.union ?_ (isCompact_tOb (hbox e he).1)
    unfold lLead
    exact (isCompact_rect _ _ _ _).union (isCompact_rect _ _ _ _)
  have key1 : ∀ ei : Fin n × Fin n, ∃ ρ : ℝ, 0 < ρ ∧ (¬ core ei.1 → ei.2 ≠ ei.1 →
      ∀ p ∈ lLead x u v w Y ei.1 ∪ tOb isB fin x u v r len w ei.1,
      ∀ q ∈ lLead x u v w Y ei.2 ∪ tOb isB fin x u v r len w ei.2, ρ ≤ dist p q) := by
    intro ei
    by_cases h : ¬ core ei.1 ∧ ei.2 ≠ ei.1
    · obtain ⟨ρ, hρ, hd⟩ := exists_pos_dist (hKcompact ei.1 h.1) (hKclosed ei.2)
        (hdisjB ei.1 h.1 ei.2 h.2)
      exact ⟨ρ, hρ, fun _ _ => hd⟩
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ρ1 hρ1 hd1 using key1
  obtain ⟨δ1, hδ1, hδ1le⟩ := exists_pos_lb ρ1 hρ1
  have key2 : ∀ ej : Fin n × Fin k, ∃ ρ : ℝ, 0 < ρ ∧ (¬ core ej.1 →
      ∀ p ∈ lLead x u v w Y ej.1 ∪ tOb isB fin x u v r len w ej.1,
      ∀ q ∈ rect (fa ej.2) (fb ej.2) (fc ej.2) (fd ej.2), ρ ≤ dist p q) := by
    intro ej
    by_cases h : core ej.1
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · obtain ⟨ρ, hρ, hd⟩ := exists_pos_dist (hKcompact ej.1 h) (isClosed_rect _ _ _ _)
        (Set.disjoint_union_left.2 ⟨hrectd ej.1 ej.2, hdisjR ej.1 h ej.2⟩)
      exact ⟨ρ, hρ, fun _ => hd⟩
  choose ρ2 hρ2 hd2 using key2
  obtain ⟨δ2, hδ2, hδ2le⟩ := exists_pos_lb ρ2 hρ2
  have key3 : ∀ e : Fin n, ∃ ρ : ℝ, 0 < ρ ∧ (¬ core e →
      ∀ p ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
      X0 + ρ ≤ p.1 ∧ p.1 + ρ ≤ X1 ∧ p.2 + ρ ≤ Y1) := by
    intro e
    by_cases h : core e
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · have hc := hKcompact e h
      obtain ⟨a1, ha1, hd1'⟩ := exists_pos_dist hc
        (isClosed_le continuous_fst continuous_const : IsClosed {q : ℝ × ℝ | q.1 ≤ X0})
        (by
          rw [Set.disjoint_left]
          intro p hp hq
          exact absurd (hinD e h p hp).1 (not_lt.2 hq))
      obtain ⟨a2, ha2, hd2'⟩ := exists_pos_dist hc
        (isClosed_le continuous_const continuous_fst : IsClosed {q : ℝ × ℝ | X1 ≤ q.1})
        (by
          rw [Set.disjoint_left]
          intro p hp hq
          exact absurd (hinD e h p hp).2.1 (not_lt.2 hq))
      obtain ⟨a3, ha3, hd3'⟩ := exists_pos_dist hc
        (isClosed_le continuous_const continuous_snd : IsClosed {q : ℝ × ℝ | Y1 ≤ q.2})
        (by
          rw [Set.disjoint_left]
          intro p hp hq
          exact absurd (hinD e h p hp).2.2 (not_lt.2 hq))
      refine ⟨min a1 (min a2 a3), lt_min ha1 (lt_min ha2 ha3), fun _ p hp => ?_⟩
      obtain ⟨i1, i2, i3⟩ := hinD e h p hp
      have m1 : min a1 (min a2 a3) ≤ a1 := min_le_left _ _
      have m2 : min a1 (min a2 a3) ≤ a2 := (min_le_right _ _).trans (min_le_left _ _)
      have m3 : min a1 (min a2 a3) ≤ a3 := (min_le_right _ _).trans (min_le_right _ _)
      have t1 := hd1' p hp (X0, p.2) (by show X0 ≤ X0; exact le_rfl)
      have t1' : dist p (X0, p.2) ≤ p.1 - X0 := by
        refine dist_le_of_coords (abs_le.2 ⟨?_, ?_⟩) ?_
        · dsimp only; linarith
        · dsimp only; linarith
        · dsimp only; rw [sub_self, abs_zero]; linarith
      have t2 := hd2' p hp (X1, p.2) (by show X1 ≤ X1; exact le_rfl)
      have t2' : dist p (X1, p.2) ≤ X1 - p.1 := by
        refine dist_le_of_coords (abs_le.2 ⟨?_, ?_⟩) ?_
        · dsimp only; linarith
        · dsimp only; linarith
        · dsimp only; rw [sub_self, abs_zero]; linarith
      have t3 := hd3' p hp (p.1, Y1) (by show Y1 ≤ Y1; exact le_rfl)
      have t3' : dist p (p.1, Y1) ≤ Y1 - p.2 := by
        refine dist_le_of_coords ?_ (abs_le.2 ⟨?_, ?_⟩)
        · dsimp only; rw [sub_self, abs_zero]; linarith
        · dsimp only; linarith
        · dsimp only; linarith
      exact ⟨by linarith, by linarith, by linarith⟩
  choose ρ3 hρ3 hd3 using key3
  obtain ⟨δ3, hδ3, hδ3le⟩ := exists_pos_lb ρ3 hρ3
  obtain ⟨δ, hδ, hδ1', hδ2', hδ3'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ1 ∧ δ ≤ δ2 ∧ δ ≤ δ3 :=
    ⟨min δ1 (min δ2 δ3), lt_min hδ1 (lt_min hδ2 hδ3), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hC⟩ := routing_for_glue_general lab isB fin core x u v r len fa fb fc fd
    w D Y X0 X1 Y0 Y1 δ hw hD hδ hx hcore hbox hv hvr hu hBu hAu hcross hOb hRect hrectY
    (fun e he i hie p hp q hq =>
      hδ1'.trans ((hδ1le (e, i)).trans (hd1 (e, i) he hie p hp q hq)))
    (fun e he j p hp q hq => hδ2'.trans ((hδ2le (e, j)).trans (hd2 (e, j) he p hp q hq)))
    (fun e he p hp => by
      obtain ⟨t1, t2, t3⟩ := hd3 e he p hp
      have := hδ3le e
      exact ⟨by linarith, by linarith, by linarith⟩)
    hX0 hX1 hY0 hY1
  exact ⟨δ, hδ, C, hC⟩

/- -/

section Bridge

variable {L : Type*}

/-- List form and index form of non-alternation agree (word given as a list). -/
lemma list_nonAlternating_iff_get (w : List L) :
    Conj1.NonAlternating w ↔ Routing.NonAlternating (fun i : Fin w.length => w.get i) := by
  constructor
  · intro h i j k l hij hjk hkl hik hjl
    exact h.indices hij hjk hkl hik hjl
  · intro h a b hab hs
    obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hs
    have h01 : f ⟨0, by simp⟩ < f ⟨1, by simp⟩ := f.strictMono (Fin.mk_lt_mk.2 (by norm_num))
    have h12 : f ⟨1, by simp⟩ < f ⟨2, by simp⟩ := f.strictMono (Fin.mk_lt_mk.2 (by norm_num))
    have h23 : f ⟨2, by simp⟩ < f ⟨3, by simp⟩ := f.strictMono (Fin.mk_lt_mk.2 (by norm_num))
    have e0 : a = w.get (f ⟨0, by simp⟩) := hf ⟨0, by simp⟩
    have e1 : b = w.get (f ⟨1, by simp⟩) := hf ⟨1, by simp⟩
    have e2 : a = w.get (f ⟨2, by simp⟩) := hf ⟨2, by simp⟩
    have e3 : b = w.get (f ⟨3, by simp⟩) := hf ⟨3, by simp⟩
    have key := h _ _ _ _ h01 h12 h23 (e0.symm.trans e2) (e1.symm.trans e3)
    exact hab (e0.trans (key.trans e1.symm))

/-- **Bridge.**  A word `lab : Fin n → L` is non-alternating in the sense of this file iff the
list `List.ofFn lab` is non-alternating in the sense of `Conj1.GateWord`. -/
theorem nonAlternating_iff_list {n : ℕ} (lab : Fin n → L) :
    Routing.NonAlternating lab ↔ Conj1.NonAlternating (List.ofFn lab) := by
  rw [list_nonAlternating_iff_get]
  have hlen : (List.ofFn lab).length = n := List.length_ofFn
  constructor
  · intro h i j k l hij hjk hkl hik hjl
    simp only [List.get_ofFn] at hik hjl ⊢
    exact h _ _ _ _ hij hjk hkl hik hjl
  · intro h i j k l hij hjk hkl hik hjl
    have key := h (Fin.cast hlen.symm i) (Fin.cast hlen.symm j) (Fin.cast hlen.symm k)
      (Fin.cast hlen.symm l) hij hjk hkl (by simpa [List.get_ofFn] using hik)
      (by simpa [List.get_ofFn] using hjl)
    simpa [List.get_ofFn] using key

/-- A list word is non-alternating iff the word `i ↦ w[i]` is. -/
theorem list_nonAlternating_iff (w : List L) :
    Conj1.NonAlternating w ↔ Routing.NonAlternating (fun i : Fin w.length => w.get i) :=
  list_nonAlternating_iff_get w

/-- Linear and cyclic non-alternation agree for a word `Fin n → L`. -/
theorem nonAlternating_iff_cyclic {n : ℕ} (lab : Fin n → L) :
    Routing.NonAlternating lab ↔ Conj1.CyclicNonAlternating (List.ofFn lab) :=
  (nonAlternating_iff_list lab).trans Conj1.cyclicNonAlternating_iff.symm

/-- Rotating a list word (cutting the cyclic word at another place) does not change
non-alternation. -/
theorem list_nonAlternating_rotate (w : List L) (c : ℕ) :
    Conj1.NonAlternating (w.rotate c) ↔ Conj1.NonAlternating w := by
  rw [List.rotate_eq_drop_append_take_mod]
  constructor
  · intro h
    have h' := h.swap_append
    rwa [List.take_append_drop] at h'
  · intro h
    have h' : Conj1.NonAlternating (w.take (c % w.length) ++ w.drop (c % w.length)) := by
      rwa [List.take_append_drop]
    exact h'.swap_append

/-- Cyclic shift of a word `Fin n → L`: if `σ i = (i + c) mod n`, then `lab ∘ σ` is
non-alternating iff `lab` is.  So the boundary word may be read from any starting gate. -/
theorem nonAlternating_shift {n : ℕ} (lab : Fin n → L) (σ : Fin n → Fin n) (c : ℕ)
    (hσ : ∀ i : Fin n, (σ i : ℕ) = ((i : ℕ) + c) % n) :
    Routing.NonAlternating (lab ∘ σ) ↔ Routing.NonAlternating lab := by
  have e : List.ofFn (lab ∘ σ) = (List.ofFn lab).rotate c := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_rotate, List.getElem_ofFn, Function.comp_apply]
      congr 1
      apply Fin.ext
      simp [hσ]
  rw [nonAlternating_iff_list, e, list_nonAlternating_rotate, ← nonAlternating_iff_list]

/-- Reversing the word does not change non-alternation (list form). -/
theorem nonAlternating_reverse_list {n : ℕ} (lab : Fin n → L) (h : Routing.NonAlternating lab) :
    Conj1.NonAlternating (List.ofFn lab).reverse :=
  ((nonAlternating_iff_list lab).1 h).reverse

/-- The hypothesis `hcore` of the routing theorems is the non-alternation of the word of the
core terminals, enumerated increasingly by `e`. -/
theorem core_word_iff_comp {n m : ℕ} (lab : Fin n → L) (core : Fin n → Prop)
    (e : Fin m → Fin n) (he : StrictMono e) (hc : ∀ k, core (e k))
    (hs : ∀ c, core c → ∃ k, e k = c) :
    (∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j) ↔ Routing.NonAlternating (lab ∘ e) := by
  constructor
  · intro h i j k l hij hjk hkl hik hjl
    exact h (e i) (e j) (e k) (e l) (hc i) (hc j) (hc k) (hc l) (he hij) (he hjk) (he hkl)
      hik hjl
  · intro h i j k l hi hj hk hl hij hjk hkl hik hjl
    obtain ⟨i', rfl⟩ := hs i hi
    obtain ⟨j', rfl⟩ := hs j hj
    obtain ⟨k', rfl⟩ := hs k hk
    obtain ⟨l', rfl⟩ := hs l hl
    exact h i' j' k' l' (he.lt_iff_lt.1 hij) (he.lt_iff_lt.1 hjk) (he.lt_iff_lt.1 hkl) hik hjl

/-- The hypothesis `hcore` in `GateWord` form, for a strictly increasing list `t` of the core
terminals: the list of their labels is non-alternating. -/
theorem core_word_iff_list_of_sorted {n : ℕ} (lab : Fin n → L) (core : Fin n → Prop)
    (t : List (Fin n)) (ht : t.Pairwise (· < ·)) (hmem : ∀ c, c ∈ t ↔ core c) :
    (∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j) ↔ Conj1.NonAlternating (t.map lab) := by
  have e : t.map lab = List.ofFn (lab ∘ t.get) := by
    rw [← List.map_ofFn, List.ofFn_get]
  rw [e, ← nonAlternating_iff_list]
  refine core_word_iff_comp lab core t.get ?_ ?_ ?_
  · intro i j hij
    exact List.pairwise_iff_get.1 ht i j hij
  · intro k
    exact (hmem _).1 (List.get_mem t k)
  · intro c hc
    exact List.mem_iff_get.1 ((hmem c).2 hc)

/-- The hypothesis `hcore` in `GateWord` form: the labels of the core terminals, read in slot
order, form a non-alternating list. -/
theorem core_word_iff_list {n : ℕ} (lab : Fin n → L) (core : Fin n → Prop)
    [DecidablePred core] :
    (∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j) ↔
      Conj1.NonAlternating (((List.finRange n).filter (fun i => decide (core i))).map lab) := by
  refine core_word_iff_list_of_sorted lab core _ ?_ ?_
  · exact (List.pairwise_lt_finRange n).filter _
  · intro c
    simp [List.mem_filter, List.mem_finRange]

/-- If all terminals are core, `hcore` is `NonAlternating lab`. -/
theorem core_word_of_nonAlternating {n : ℕ} (lab : Fin n → L) (core : Fin n → Prop)
    (h : Routing.NonAlternating lab) :
    ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j :=
  fun i j k l _ _ _ _ hij hjk hkl hik hjl => h i j k l hij hjk hkl hik hjl

end Bridge

/- -/

section AutoCore

variable {L : Type*} {n : ℕ} (lab : Fin n → L) (core : Fin n → Prop)

/-- The enlarged core: the given core terminals, and for every label without core terminal its
first terminal. -/
def autoCore (i : Fin n) : Prop :=
  core i ∨ ((¬ ∃ g, core g ∧ lab g = lab i) ∧ fst lab i = i)

variable {lab core}

lemma autoCore_of_core {i : Fin n} (h : core i) : autoCore lab core i := Or.inl h

lemma not_core_of_not_autoCore {i : Fin n} (h : ¬ autoCore lab core i) : ¬ core i :=
  fun h' => h (Or.inl h')

lemma autoCore_pair {i k : Fin n} (hi : autoCore lab core i) (hk : autoCore lab core k)
    (e : lab i = lab k) (hne : i ≠ k) : core i ∧ core k := by
  rcases hi with hi | ⟨hni, hfi⟩
  · rcases hk with hk | ⟨hnk, hfk⟩
    · exact ⟨hi, hk⟩
    · exact absurd ⟨i, hi, e⟩ hnk
  · rcases hk with hk | ⟨hnk, hfk⟩
    · exact absurd ⟨k, hk, e.symm⟩ hni
    · exact absurd (hfi.symm.trans ((fst_congr lab e).trans hfk)) hne

variable (lab core)

/-- The enlarged core word is still non-alternating. -/
theorem autoCore_word
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j) :
    ∀ i j k l : Fin n, autoCore lab core i → autoCore lab core j → autoCore lab core k →
      autoCore lab core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j := by
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  obtain ⟨ci, ck⟩ := autoCore_pair hi hk hik (ne_of_lt (hij.trans hjk))
  obtain ⟨cj, cl⟩ := autoCore_pair hj hl hjl (ne_of_lt (hjk.trans hkl))
  exact hcore i j k l ci cj ck cl hij hjk hkl hik hjl

/-- Every label has a terminal in the enlarged core. -/
theorem autoCore_anc (e : Fin n) : ∃ g, autoCore lab core g ∧ lab g = lab e := by
  by_cases hx : ∃ g, core g ∧ lab g = lab e
  · obtain ⟨g, hg, hl⟩ := hx
    exact ⟨g, Or.inl hg, hl⟩
  · refine ⟨fst lab e, Or.inr ⟨?_, fst_congr lab (lab_fst lab e)⟩, lab_fst lab e⟩
    rintro ⟨g, hg, hl⟩
    exact hx ⟨g, hg, hl.trans (lab_fst lab e)⟩

end AutoCore

/-- **`routing_for_glue_general` with automatic core choice.**  Same statement, but a non-core
terminal (interior box) need not have a core terminal of its label: `hbox` only asks
`fin e ∧ w ≤ r e ∧ 0 ≤ len e`.  For a label without core terminal the first box of that label
is used as its core (`autoCore`). -/
theorem routing_for_glue_general_auto {L : Type*} {n k : ℕ} (lab : Fin n → L)
    (isB fin core : Fin n → Prop)
    (x u v r len : Fin n → ℝ) (fa fb fc fd : Fin k → ℝ) (w D Y X0 X1 Y0 Y1 δ : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hδ : 0 < δ)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hbox : ∀ e, ¬ core e → fin e ∧ w ≤ r e ∧ 0 ≤ len e)
    (hv : ∀ i, Y < v i - w) (hvr : ∀ i, ¬ isB i → Y < v i - r i) (hu : ∀ i, x i + w ≤ u i)
    (hBu : ∀ i, isB i → u i = x i + w) (hAu : ∀ i, ¬ isB i → x i + w < u i)
    (hcross : ∀ i j : Fin n, i < j → lab i ≠ lab j → u i < x j - w ∨ v j + 2 * w < v i)
    (hOb : ∀ i j : Fin n, i ≠ j →
      (isB j → u i < x j - r j ∨ x j + r j < x i - w ∨ v i < v j ∨
        (fin j ∧ v j + w + len j < v i - w ∧ x i + w < x j - r j)) ∧
      (¬ isB j → (x i + w < u j ∨ v i + w < v j - r j ∨ (fin j ∧ u j + len j < x i - w)) ∧
        (u i < u j ∨ v i + w < v j - r j ∨ v j + r j < v i - w ∨
          (fin j ∧ u j + len j < x i - w))))
    (hRect : ∀ (i : Fin n) (j : Fin k),
      (fb j < x i - w ∨ x i + w < fa j ∨ v i + w < fc j) ∧
      (fb j < x i - w ∨ u i < fa j ∨ fd j < v i - w ∨ v i + w < fc j))
    (hrectY : ∀ j, Y < fc j)
    (hsepB : ∀ e, ¬ core e → ∀ i, i ≠ e →
      ∀ p ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
      ∀ q ∈ lLead x u v w Y i ∪ tOb isB fin x u v r len w i, δ ≤ dist p q)
    (hsepR : ∀ e, ¬ core e → ∀ j,
      ∀ p ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
      ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j), δ ≤ dist p q)
    (hsepD : ∀ e, ¬ core e → ∀ p ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
      X0 + δ ≤ p.1 ∧ p.1 + δ ≤ X1 ∧ p.2 + δ ≤ Y1)
    (hX0 : ∀ i, X0 ≤ x i - w) (hX1 : ∀ i, u i ≤ X1) (hY0 : Y0 ≤ Y - D)
    (hY1 : ∀ i, v i + w ≤ Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lLead x u v w Y i ⊆ C (lab i)) ∧
      (∀ i, tGate isB x u v w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ tOb isB fin x u v r len w j ⊆ tGate isB x u v w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (tOb isB fin x u v r len w j)) ∧
      (∀ a, Disjoint (C a) (glueForbidden isB fin x u v r len w fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lLead x u v w Y i) ∨
        (∃ e, ¬ core e ∧ ∃ q ∈ lLead x u v w Y e ∪ tOb isB fin x u v r len w e,
          dist p q ≤ δ) ∨
        (Y - D ≤ p.2 ∧ p.2 ≤ Y + δ ∧ X0 ≤ p.1 ∧ p.1 ≤ X1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  have hn : ∀ e, ¬ autoCore lab core e → ¬ core e := fun e he => not_core_of_not_autoCore he
  obtain ⟨C, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
    routing_for_glue_general lab isB fin (autoCore lab core) x u v r len fa fb fc fd
      w D Y X0 X1 Y0 Y1 δ hw hD hδ hx (autoCore_word lab core hcore)
      (fun e he => ⟨(hbox e (hn e he)).1, (hbox e (hn e he)).2.1, (hbox e (hn e he)).2.2,
        autoCore_anc lab core e⟩)
      hv hvr hu hBu hAu hcross hOb hRect hrectY
      (fun e he => hsepB e (hn e he)) (fun e he => hsepR e (hn e he))
      (fun e he => hsepD e (hn e he)) hX0 hX1 hY0 hY1
  refine ⟨C, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_, c13, c14⟩
  intro a p hp
  rcases c12 a p hp with h | ⟨e, he, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, hn e he, h⟩)
  · exact Or.inr (Or.inr h)

/- -/

/-- Forbidden set for abstract terminals: the obstacles minus the gates, and finitely many
closed rectangles. -/
def boxForbidden {n k : ℕ} (Ob G : Fin n → Set (ℝ × ℝ)) (fa fb fc fd : Fin k → ℝ) :
    Set (ℝ × ℝ) :=
  ((⋃ i, Ob i) \ ⋃ i, G i) ∪ ⋃ j, rect (fa j) (fb j) (fc j) (fd j)

/-- **Routing with abstract terminals.**  Terminals `i` in slot order with leads `Ld i`,
obstacles `Ob i` and gates `G i`; leads of different labels are disjoint, a lead misses the
other obstacles and the forbidden rectangles and meets its own obstacle only in its gate.  The
core word is non-alternating; every other terminal is an interior box with a core terminal of
its label, a family of arches `Arch e s s'` around `Ld e ∪ Ob e` (`0 < s < s' ≤ ρ`), and a
margin `δ` to everything else.  Conclusion as in `routing_for_glue_general`. -/
theorem box_routing {L : Type*} {n k : ℕ} (lab : Fin n → L) (core : Fin n → Prop)
    (x : Fin n → ℝ) (Ld Ob G : Fin n → Set (ℝ × ℝ)) (Arch : Fin n → ℝ → ℝ → Set (ℝ × ℝ))
    (fa fb fc fd : Fin k → ℝ) (w κ ρ D Y Y0 Y1 X0 X1 δ : ℝ)
    (hw : 0 < w) (hκ : 0 < κ) (hρ : 0 < ρ) (hD : 0 < D) (hδ : 0 < δ)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hanc : ∀ e, ¬ core e → ∃ g, core g ∧ lab g = lab e)
    (hLru : ∀ i, IsRectUnion (Ld i)) (hLfat : ∀ i, Fat (Ld i))
    (hLstub : ∀ i, rect (x i - w) (x i + w) Y (Y + κ) ⊆ Ld i)
    (hLbase : ∀ i, ∀ p ∈ Ld i, Y ≤ p.2 ∧ (p.2 ≤ Y + κ → x i - w ≤ p.1 ∧ p.1 ≤ x i + w))
    (hLL : ∀ i j, lab i ≠ lab j → Disjoint (Ld i) (Ld j))
    (hLOb : ∀ i j, i ≠ j → Disjoint (Ld i) (Ob j))
    (hLR : ∀ i j, Disjoint (Ld i) (rect (fa j) (fb j) (fc j) (fd j)))
    (hown : ∀ i, Ld i ∩ Ob i ⊆ G i) (hG : ∀ i, G i ⊆ Ld i)
    (hObY : ∀ i, ∀ p ∈ Ob i, Y + κ < p.2) (hrectY : ∀ j, Y < fc j)
    (hAru : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ → IsRectUnion (Arch j s s'))
    (hAfat : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ → Fat (Arch j s s'))
    (hAfootL : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ →
      rect (x j - w - s') (x j - w - s) Y (Y + κ) ⊆ Arch j s s')
    (hAfootR : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ →
      rect (x j + w + s) (x j + w + s') Y (Y + κ) ⊆ Arch j s s')
    (hAbase : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ → ∀ p ∈ Arch j s s',
      Y ≤ p.2 ∧ (p.2 ≤ Y + κ →
        (x j - w - s' ≤ p.1 ∧ p.1 ≤ x j - w - s) ∨ (x j + w + s ≤ p.1 ∧ p.1 ≤ x j + w + s')))
    (hAnear : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ → ∀ p ∈ Arch j s s',
      ∃ q ∈ Ld j ∪ Ob j, dist p q ≤ s')
    (hAfar : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ρ → ∀ p ∈ Arch j s s',
      ∀ q ∈ Ld j ∪ Ob j, s ≤ dist p q)
    (hsepB : ∀ e, ¬ core e → ∀ i, i ≠ e → ∀ p ∈ Ld e ∪ Ob e, ∀ q ∈ Ld i ∪ Ob i,
      δ ≤ dist p q)
    (hsepR : ∀ e, ¬ core e → ∀ j, ∀ p ∈ Ld e ∪ Ob e,
      ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j), δ ≤ dist p q)
    (hsepD : ∀ e, ¬ core e → ∀ p ∈ Ld e ∪ Ob e, X0 + δ ≤ p.1 ∧ p.1 + δ ≤ X1 ∧ p.2 + δ ≤ Y1)
    (hY0 : Y0 ≤ Y - D) (hLD : ∀ i, Ld i ⊆ rect X0 X1 Y0 Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, Ld i ⊆ C (lab i)) ∧
      (∀ i, G i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ Ob j ⊆ G j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (Ob j)) ∧
      (∀ a, Disjoint (C a) (boxForbidden Ob G fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ Ld i) ∨
        (∃ e, ¬ core e ∧ ∃ q ∈ Ld e ∪ Ob e, dist p q ≤ δ) ∨
        (Y - D ≤ p.2 ∧ p.2 ≤ Y + δ ∧ X0 ≤ p.1 ∧ p.1 ≤ X1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  classical
  have key : ∀ i j p, p ∈ Ld i → p ∈ Ob j → i = j ∧ p ∈ G j := by
    intro i j p hp hs
    by_cases e : i = j
    · subst e
      exact ⟨rfl, hown i ⟨hp, hs⟩⟩
    · exact absurd hs (Set.disjoint_left.1 (hLOb i j e) hp)
  have hLF : ∀ i, Disjoint (Ld i) (boxForbidden Ob G fa fb fc fd) := by
    intro i
    rw [Set.disjoint_left]
    intro p hp hF
    unfold boxForbidden at hF
    rcases hF with ⟨hs, hg⟩ | hr
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs
      exact hg (Set.mem_iUnion.2 ⟨j, (key i j p hp hj).2⟩)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hr
      exact Set.disjoint_left.1 (hLR i j) hp hj
  obtain ⟨μ, hμ, hμκ, hμρ, hμδ, hμD⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ κ ∧ μ ≤ ρ ∧ μ ≤ δ ∧ μ ≤ D :=
    ⟨min (min κ ρ) (min δ D), lt_min (lt_min hκ hρ) (lt_min hδ hD),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hcolmem : ∀ i (t : ℝ), x i - w ≤ t → t ≤ x i + w → (t, Y) ∈ Ld i := fun i t h1 h2 =>
    hLstub i (mem_rect.2 ⟨h1, h2, le_rfl, by dsimp only; linarith⟩)
  have hXi : ∀ i, X0 ≤ x i - w ∧ x i + w ≤ X1 := by
    intro i
    have h1 := mem_rect.1 (hLD i (hcolmem i (x i - w) le_rfl (by linarith)))
    have h2 := mem_rect.1 (hLD i (hcolmem i (x i + w) (by linarith) le_rfl))
    exact ⟨h1.1, h2.2.1⟩
  have hYκ : ∀ i : Fin n, Y + κ ≤ Y1 := by
    intro i
    have h := mem_rect.1 (hLD i (hLstub i (mem_rect.2 ⟨le_rfl, by linarith, by linarith,
      le_rfl⟩) : ((x i - w, Y + κ) : ℝ × ℝ) ∈ Ld i))
    exact h.2.2.2
  have sepx : ∀ e, ¬ core e → ∀ i, i ≠ e →
      x e + 2 * w + δ ≤ x i ∨ x i + 2 * w + δ ≤ x e := by
    intro e he i hie
    rcases lt_or_gt_of_ne hie with h | h
    · right
      have h1 := hx i e h
      have hd := hsepB e he i hie (x e - w, Y) (Or.inl (hcolmem e _ le_rfl (by linarith)))
        (x i + w, Y) (Or.inl (hcolmem i _ (by linarith) le_rfl))
      have hd2 : dist ((x e - w, Y) : ℝ × ℝ) (x i + w, Y) ≤ x e - w - (x i + w) := by
        refine dist_le_of_coords (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> dsimp only <;>
          linarith
      linarith
    · left
      have h1 := hx e i h
      have hd := hsepB e he i hie (x e + w, Y) (Or.inl (hcolmem e _ (by linarith) le_rfl))
        (x i - w, Y) (Or.inl (hcolmem i _ le_rfl (by linarith)))
      have hd2 : dist ((x e + w, Y) : ℝ × ℝ) (x i - w, Y) ≤ x i - w - (x e + w) := by
        refine dist_le_of_coords (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> dsimp only <;>
          linarith
      linarith
  have hS : PoleSys core x w Y (μ / 2) (μ / 4) X0 X1 (fun j => Ld j ∪ Ob j) Ld Arch
      (boxForbidden Ob G fa fb fc fd) :=
    { hw := hw
      hκ0 := by linarith
      hρ0 := by linarith
      hρκ := by linarith
      hxB := by
        intro j j' hj hj' hne
        rcases sepx j hj j' (Ne.symm hne) with h | h
        · left; linarith
        · right; linarith
      hXB := by
        intro j hj
        have h1 := (hsepD j hj (x j - w, Y) (Or.inl (hcolmem j _ le_rfl (by linarith)))).1
        have h2 := (hsepD j hj (x j + w, Y) (Or.inl (hcolmem j _ (by linarith) le_rfl))).2.1
        have h1' : X0 + δ ≤ x j - w := h1
        have h2' : x j + w + δ ≤ X1 := h2
        constructor <;> linarith
      hLamK := fun j _ => Set.subset_union_left
      hLamru := fun j _ => hLru j
      hLamfat := fun j _ => hLfat j
      hLamstub := fun j _ p hp => hLstub j (by
        rw [mem_rect] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
      hLamF := fun j _ => hLF j
      hKbase := by
        intro j hj p hp
        rcases hp with hp | hp
        · exact ⟨(hLbase j p hp).1, fun h => (hLbase j p hp).2 (by linarith)⟩
        · have := hObY j p hp
          exact ⟨by linarith, fun h => by exfalso; linarith⟩
      hKK := by
        intro j j' hj hj' hne p hp q hq
        have := hsepB j hj j' (Ne.symm hne) p hp q hq
        linarith
      hAru := fun j hj s s' hs hss hs' => hAru j hj s s' hs hss (by linarith)
      hAfat := fun j hj s s' hs hss hs' => hAfat j hj s s' hs hss (by linarith)
      hAfootL := fun j hj s s' hs hss hs' p hp => hAfootL j hj s s' hs hss (by linarith) (by
        rw [mem_rect] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
      hAfootR := fun j hj s s' hs hss hs' p hp => hAfootR j hj s s' hs hss (by linarith) (by
        rw [mem_rect] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
      hAbase := by
        intro j hj s s' hs hss hs' p hp
        have h := hAbase j hj s s' hs hss (by linarith) p hp
        exact ⟨h.1, fun h' => h.2 (by linarith)⟩
      hAnear := fun j hj s s' hs hss hs' => hAnear j hj s s' hs hss (by linarith)
      hAfar := fun j hj s s' hs hss hs' => hAfar j hj s s' hs hss (by linarith)
      hAF := by
        intro j hj s s' hs hss hs'
        rw [Set.disjoint_left]
        intro p hp hF
        obtain ⟨q, hq, hd⟩ := hAnear j hj s s' hs hss (by linarith) p hp
        unfold boxForbidden at hF
        rcases hF with ⟨hs1, -⟩ | hr
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hs1
          by_cases e : i = j
          · rw [e] at hi
            have := hAfar j hj s s' hs hss (by linarith) p hp p (Or.inr hi)
            rw [dist_self] at this
            linarith
          · have := hsepB j hj i e q hq p (Or.inr hi)
            rw [dist_comm] at this
            linarith
        · obtain ⟨j', hj'⟩ := Set.mem_iUnion.1 hr
          have := hsepR j hj j' q hq p hj'
          rw [dist_comm] at this
          linarith
      hFY := by
        intro p hF
        unfold boxForbidden at hF
        rcases hF with ⟨hs1, -⟩ | hr
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hs1
          linarith [hObY j p hj]
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hr
          rw [mem_rect] at hj
          linarith [hrectY j, hj.2.2.1] }
  have st : FState core x w Y (μ / 2) (μ / 4) X0 X1 (Y - D)
      (fun j => Ld j ∪ Ob j) (boxForbidden Ob G fa fb fc fd) lab
      (Finset.univ.filter (fun j => ¬ core j)) Y (μ / 2) (μ / 4) Ld x (fun _ => w) :=
    { hU := fun j hj => (Finset.mem_filter.1 hj).2
      hρ := by linarith
      hρ0 := le_rfl
      hκ := by linarith
      hY := le_rfl
      hYb := by linarith
      hru := fun c _ => hLru c
      hfat := fun c _ => hLfat c
      hws := fun _ _ => hw
      hstub := fun c _ p hp => hLstub c (by
        rw [mem_rect] at hp ⊢
        exact ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
      hbase := fun c _ p hp => ⟨(hLbase c p hp).1, fun h => (hLbase c p hp).2 (by linarith)⟩
      hdisj := fun c c' _ _ hne => hLL c c' hne
      hF := fun c _ => hLF c
      hK := by
        intro j hj c hc p hp q hq
        have hjc := (Finset.mem_filter.1 hj).2
        have hne : c ≠ j := fun e => hjc (e ▸ hc)
        have := hsepB j hjc c hne q hq p (Or.inl hp)
        rw [dist_comm] at this
        linarith
      hstrip := by
        intro j hj c hc p hp hp2
        have hjc := (Finset.mem_filter.1 hj).2
        have hne : c ≠ j := fun e => hjc (e ▸ hc)
        obtain ⟨hx1, hx2⟩ := (hLbase c p hp).2 (by linarith)
        rcases sepx j hjc c hne with h | h
        · right; linarith
        · left; linarith
      hord := by
        intro c c' _ _ h
        have := hx c c' h
        linarith
      hXs := fun c _ => hXi c }
  obtain ⟨C, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := pole_routing hS st
    (fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) hcore hanc
  have hlead : ∀ i, Ld i ⊆ C (lab i) := by
    intro i
    by_cases h : core i
    · exact q6 i h
    · exact q7 i h
  have hin : ∀ a j, C a ∩ Ob j ⊆ G j := by
    rintro a j p ⟨hpC, hps⟩
    by_contra hng
    refine Set.disjoint_left.1 (q8 a) hpC (Or.inl ⟨Set.mem_iUnion.2 ⟨j, hps⟩, ?_⟩)
    intro hg
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hg
    obtain ⟨e, -⟩ := key i j p (hG i hi) hps
    subst e
    exact hng hi
  have hCrect : ∀ a j, Disjoint (C a) (rect (fa j) (fb j) (fc j) (fd j)) := by
    intro a j
    rw [Set.disjoint_left]
    intro p hp hr
    exact Set.disjoint_left.1 (q8 a) hp (Or.inr (Set.mem_iUnion.2 ⟨j, hr⟩))
  have hDbox : ∀ a, C a ⊆ rect X0 X1 Y0 Y1 := by
    intro a p hp
    have hex : ∃ i, lab i = a := by
      by_contra hc
      rw [q4 a hc] at hp
      exact hp
    obtain ⟨i0, -⟩ := hex
    rcases q9 a p hp with ⟨i, -, -, hpi⟩ | h
    · exact hLD i hpi
    · rw [mem_rect]
      rcases h with ⟨j, hj, q, hq, hd⟩ | ⟨b1, b2, b3, b4⟩
      · obtain ⟨d1, d2, d3⟩ := hsepD j hj q hq
        have a1 := abs_le.1 ((abs_fst_le_dist p q).trans hd)
        have a2 := abs_le.1 ((abs_snd_le_dist p q).trans hd)
        have hb := (hS.hKbase j hj q hq).1
        exact ⟨by linarith [a1.1], by linarith [a1.2], by linarith [a2.1], by linarith [a2.2]⟩
      · exact ⟨b3, b4, by linarith, by linarith [hYκ i0]⟩
  refine ⟨C, q1, q2, q3, q4, q5, hlead, fun i => (hG i).trans (hlead i), hin, ?_, q8,
    hDbox, ?_, q10,
    exists_uniform_sep_closed lab C _ q1 (fun j => isClosed_rect _ _ _ _) hCrect q4⟩
  · intro a j hne
    rw [Set.disjoint_left]
    intro p hpC hps
    exact Set.disjoint_left.1 (q5 a (lab j) hne) hpC (hlead j (hG j (hin a j ⟨hpC, hps⟩)))
  · intro a p hp
    rcases q9 a p hp with ⟨c, -, hc, hpc⟩ | h
    · exact Or.inl ⟨c, hc, hpc⟩
    · rcases h with ⟨j, hj, q, hq, hd⟩ | ⟨b1, b2, b3, b4⟩
      · exact Or.inr (Or.inl ⟨j, hj, q, hq, by linarith⟩)
      · exact Or.inr (Or.inr ⟨b1, by linarith, b3, b4⟩)

/-! ### Arches for gates looking right and up -/

/-- Arch of radius `[s, s']` around a box with its gate looking right: the column
`[x - w, x + w] × [Y, v + w]`, the arm `[u, x + w] × [v - w, v + w]` and the box
`[u - l, u] × [v - r, v + r]` (slot to the right of the box). -/
def archR (x w u v r l Y s s' : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w - s') (x - w - s) Y (v - w - s) ∪
    rect (u + s) (x - w - s) (v - w - s') (v - w - s) ∪
    rect (u + s) (u + s') (v - r - s') (v - w - s) ∪
    rect (u - l - s') (u + s') (v - r - s') (v - r - s) ∪
    rect (u - l - s') (u - l - s) (v - r - s') (v + r + s') ∪
    rect (u - l - s') (u + s') (v + r + s) (v + r + s') ∪
    rect (u + s) (u + s') (v + w + s) (v + r + s') ∪
    rect (u + s) (x + w + s') (v + w + s) (v + w + s') ∪
    rect (x + w + s) (x + w + s') Y (v + w + s')

/-- Arch of radius `[s, s']` around a box with its gate looking up, slot to the right: the
column `[x - w, x + w] × [Y, v + w]`, the arm `[u - w, x + w] × [v - w, v + w]`, the riser
`[u - w, u + w] × [c, v + w]` and the box `[u - r, u + r] × [c - l, c]`. -/
def archUR (x w u v c r l Y s s' : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w - s') (x - w - s) Y (v - w - s) ∪
    rect (u + w + s) (x - w - s) (v - w - s') (v - w - s) ∪
    rect (u + w + s) (u + w + s') (c + s) (v - w - s) ∪
    rect (u + w + s) (u + r + s') (c + s) (c + s') ∪
    rect (u + r + s) (u + r + s') (c - l - s') (c + s') ∪
    rect (u - r - s') (u + r + s') (c - l - s') (c - l - s) ∪
    rect (u - r - s') (u - r - s) (c - l - s') (c + s') ∪
    rect (u - r - s') (u - w - s) (c + s) (c + s') ∪
    rect (u - w - s') (u - w - s) (c + s) (v + w + s') ∪
    rect (u - w - s') (x + w + s') (v + w + s) (v + w + s') ∪
    rect (x + w + s) (x + w + s') Y (v + w + s')

/-- Arch of radius `[s, s']` around a box with its gate looking up, slot to the left: the
column `[x - w, x + w] × [Y, v + w]`, the arm `[x - w, u + w] × [v - w, v + w]`, the riser
`[u - w, u + w] × [c, v + w]` and the box `[u - r, u + r] × [c - l, c]`. -/
def archUL (x w u v c r l Y s s' : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w - s') (x - w - s) Y (v + w + s') ∪
    rect (x - w - s') (u + w + s') (v + w + s) (v + w + s') ∪
    rect (u + w + s) (u + w + s') (c + s) (v + w + s') ∪
    rect (u + w + s) (u + r + s') (c + s) (c + s') ∪
    rect (u + r + s) (u + r + s') (c - l - s') (c + s') ∪
    rect (u - r - s') (u + r + s') (c - l - s') (c - l - s) ∪
    rect (u - r - s') (u - r - s) (c - l - s') (c + s') ∪
    rect (u - r - s') (u - w - s) (c + s) (c + s') ∪
    rect (u - w - s') (u - w - s) (c + s) (v - w - s) ∪
    rect (x + w + s) (u - w - s) (v - w - s') (v - w - s) ∪
    rect (x + w + s) (x + w + s') Y (v - w - s)

section Arches2

variable {x w u r v c l Y s s' κ : ℝ}

/-! #### `archR` -/

lemma archR_ru (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + s + s' ≤ x - w) (hY : Y < v - r - s') :
    IsRectUnion (archR x w u v r l Y s s') := by
  unfold archR
  repeat' (first | (apply isRectUnion_rect <;> linarith) | apply IsRectUnion.union)

lemma archR_fat (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + s + s' ≤ x - w) (hY : Y < v - r - s') :
    Fat (archR x w u v r l Y s s') := by
  unfold archR
  have f1 : Fat (rect (x - w - s') (x - w - s) Y (v - w - s) ∪
      rect (u + s) (x - w - s) (v - w - s') (v - w - s)) :=
    (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, v - w - (s + s') / 2), by rect_int, by rect_int⟩
  have f2 := f1.union (fat_rect (a := u + s) (b := u + s') (c := v - r - s')
    (d := v - w - s) (by linarith) (by linarith))
    ⟨(u + (s + s') / 2, v - w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f3 := f2.union (fat_rect (a := u - l - s') (b := u + s') (c := v - r - s')
    (d := v - r - s) (by linarith) (by linarith))
    ⟨(u + (s + s') / 2, v - r - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f4 := f3.union (fat_rect (a := u - l - s') (b := u - l - s) (c := v - r - s')
    (d := v + r + s') (by linarith) (by linarith))
    ⟨(u - l - (s + s') / 2, v - r - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f5 := f4.union (fat_rect (a := u - l - s') (b := u + s') (c := v + r + s)
    (d := v + r + s') (by linarith) (by linarith))
    ⟨(u - l - (s + s') / 2, v + r + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f6 := f5.union (fat_rect (a := u + s) (b := u + s') (c := v + w + s)
    (d := v + r + s') (by linarith) (by linarith))
    ⟨(u + (s + s') / 2, v + r + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f7 := f6.union (fat_rect (a := u + s) (b := x + w + s') (c := v + w + s)
    (d := v + w + s') (by linarith) (by linarith))
    ⟨(u + (s + s') / 2, v + w + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  exact f7.union (fat_rect (a := x + w + s) (b := x + w + s') (c := Y) (d := v + w + s')
    (by linarith) (by linarith))
    ⟨(x + w + (s + s') / 2, v + w + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩

lemma archR_near (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + s + s' ≤ x - w) (hY : Y < v - r - s') :
    ∀ p ∈ archR x w u v r l Y s s', ∃ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect u (x + w) (v - w) (v + w) ∪ rect (u - l) u (v - r) (v + r), dist p q ≤ s' := by
  intro p hp
  unfold archR at hp
  have hs' : 0 ≤ s' := by linarith
  rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals first
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inl hq.1), hq.2⟩)
        (rect_near (a' := x - w) (b' := x + w) (c' := Y) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inr hq.1), hq.2⟩)
        (rect_near (a' := u) (b' := x + w) (c' := v - w) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inr hq.1, hq.2⟩)
        (rect_near (a' := u - l) (b' := u) (c' := v - r) (d' := v + r)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)

lemma archR_far (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + s + s' ≤ x - w) :
    ∀ p ∈ archR x w u v r l Y s s', ∀ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect u (x + w) (v - w) (v + w) ∪ rect (u - l) u (v - r) (v + r), s ≤ dist p q := by
  intro p hp q hq
  unfold archR at hp
  rcases hq with (hq | hq) | hq <;>
    rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
    | exact rect_far (Or.inl (by linarith)) p h q hq
    | exact rect_far (Or.inr (Or.inl (by linarith))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p h q hq

lemma archR_base (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r)
    (hκ : Y + κ < v - r - s') (hκ0 : 0 ≤ κ) :
    ∀ p ∈ archR x w u v r l Y s s', Y ≤ p.2 ∧ (p.2 ≤ Y + κ →
      (x - w - s' ≤ p.1 ∧ p.1 ≤ x - w - s) ∨ (x + w + s ≤ p.1 ∧ p.1 ≤ x + w + s')) := by
  intro p hp
  unfold archR at hp
  rcases hp with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> rw [mem_rect] at h
  · exact ⟨h.2.2.1, fun _ => Or.inl ⟨h.1, h.2.1⟩⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩
  · exact ⟨h.2.2.1, fun _ => Or.inr ⟨h.1, h.2.1⟩⟩

lemma archR_footL (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r)
    (hκ : Y + κ < v - r - s') :
    rect (x - w - s') (x - w - s) Y (Y + κ) ⊆ archR x w u v r l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archR
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩))))))))

lemma archR_footR (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r)
    (hκ : Y + κ < v - r - s') :
    rect (x + w + s) (x + w + s') Y (Y + κ) ⊆ archR x w u v r l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archR
  exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)

/-! #### `archUR` -/

lemma archUR_ru (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + r + s + s' ≤ x - w) (hcv : c + s + s' ≤ v - w) (hY : Y < c - l - s') :
    IsRectUnion (archUR x w u v c r l Y s s') := by
  unfold archUR
  repeat' (first | (apply isRectUnion_rect <;> linarith) | apply IsRectUnion.union)

lemma archUR_fat (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + r + s + s' ≤ x - w) (hcv : c + s + s' ≤ v - w) (hY : Y < c - l - s') :
    Fat (archUR x w u v c r l Y s s') := by
  unfold archUR
  have f1 : Fat (rect (x - w - s') (x - w - s) Y (v - w - s) ∪
      rect (u + w + s) (x - w - s) (v - w - s') (v - w - s)) :=
    (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, v - w - (s + s') / 2), by rect_int, by rect_int⟩
  have f2 := f1.union (fat_rect (a := u + w + s) (b := u + w + s') (c := c + s)
    (d := v - w - s) (by linarith) (by linarith))
    ⟨(u + w + (s + s') / 2, v - w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f3 := f2.union (fat_rect (a := u + w + s) (b := u + r + s') (c := c + s)
    (d := c + s') (by linarith) (by linarith))
    ⟨(u + w + (s + s') / 2, c + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f4 := f3.union (fat_rect (a := u + r + s) (b := u + r + s') (c := c - l - s')
    (d := c + s') (by linarith) (by linarith))
    ⟨(u + r + (s + s') / 2, c + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f5 := f4.union (fat_rect (a := u - r - s') (b := u + r + s') (c := c - l - s')
    (d := c - l - s) (by linarith) (by linarith))
    ⟨(u + r + (s + s') / 2, c - l - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f6 := f5.union (fat_rect (a := u - r - s') (b := u - r - s) (c := c - l - s')
    (d := c + s') (by linarith) (by linarith))
    ⟨(u - r - (s + s') / 2, c - l - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f7 := f6.union (fat_rect (a := u - r - s') (b := u - w - s) (c := c + s)
    (d := c + s') (by linarith) (by linarith))
    ⟨(u - r - (s + s') / 2, c + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f8 := f7.union (fat_rect (a := u - w - s') (b := u - w - s) (c := c + s)
    (d := v + w + s') (by linarith) (by linarith))
    ⟨(u - w - (s + s') / 2, c + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f9 := f8.union (fat_rect (a := u - w - s') (b := x + w + s') (c := v + w + s)
    (d := v + w + s') (by linarith) (by linarith))
    ⟨(u - w - (s + s') / 2, v + w + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  exact f9.union (fat_rect (a := x + w + s) (b := x + w + s') (c := Y) (d := v + w + s')
    (by linarith) (by linarith))
    ⟨(x + w + (s + s') / 2, v + w + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩

lemma archUR_near (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + r + s + s' ≤ x - w) (hcv : c + s + s' ≤ v - w) (hY : Y < c - l - s') :
    ∀ p ∈ archUR x w u v c r l Y s s', ∃ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect (u - w) (x + w) (v - w) (v + w) ∪ rect (u - w) (u + w) c (v + w) ∪
      rect (u - r) (u + r) (c - l) c, dist p q ≤ s' := by
  intro p hp
  unfold archUR at hp
  have hs' : 0 ≤ s' := by linarith
  rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals first
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inl (Or.inl hq.1)), hq.2⟩)
        (rect_near (a' := x - w) (b' := x + w) (c' := Y) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inl (Or.inr hq.1)), hq.2⟩)
        (rect_near (a' := u - w) (b' := x + w) (c' := v - w) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inr hq.1), hq.2⟩)
        (rect_near (a' := u - w) (b' := u + w) (c' := c) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inr hq.1, hq.2⟩)
        (rect_near (a' := u - r) (b' := u + r) (c' := c - l) (d' := c)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)

lemma archUR_far (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + r + s + s' ≤ x - w) (hcv : c + s + s' ≤ v - w) :
    ∀ p ∈ archUR x w u v c r l Y s s', ∀ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect (u - w) (x + w) (v - w) (v + w) ∪ rect (u - w) (u + w) c (v + w) ∪
      rect (u - r) (u + r) (c - l) c, s ≤ dist p q := by
  intro p hp q hq
  unfold archUR at hp
  rcases hq with ((hq | hq) | hq) | hq <;>
    rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
    | exact rect_far (Or.inl (by linarith)) p h q hq
    | exact rect_far (Or.inr (Or.inl (by linarith))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p h q hq

lemma archUR_base (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hl : 0 ≤ l) (hcv : c + s + s' ≤ v - w)
    (hκ : Y + κ < c - l - s') (hκ0 : 0 ≤ κ) :
    ∀ p ∈ archUR x w u v c r l Y s s', Y ≤ p.2 ∧ (p.2 ≤ Y + κ →
      (x - w - s' ≤ p.1 ∧ p.1 ≤ x - w - s) ∨ (x + w + s ≤ p.1 ∧ p.1 ≤ x + w + s')) := by
  intro p hp
  unfold archUR at hp
  rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    rw [mem_rect] at h
  · exact ⟨h.2.2.1, fun _ => Or.inl ⟨h.1, h.2.1⟩⟩
  all_goals first
    | exact ⟨h.2.2.1, fun _ => Or.inr ⟨h.1, h.2.1⟩⟩
    | exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩

lemma archUR_footL (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hl : 0 ≤ l) (hcv : c + s + s' ≤ v - w)
    (hκ : Y + κ < c - l - s') :
    rect (x - w - s') (x - w - s) Y (Y + κ) ⊆ archUR x w u v c r l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archUR
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩))))))))))

lemma archUR_footR (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hl : 0 ≤ l) (hcv : c + s + s' ≤ v - w)
    (hκ : Y + κ < c - l - s') :
    rect (x + w + s) (x + w + s') Y (Y + κ) ⊆ archUR x w u v c r l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archUR
  exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)

/-! #### `archUL` -/

lemma archUL_ru (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u - r) (hcv : c + s + s' ≤ v - w) (hY : Y < c - l - s') :
    IsRectUnion (archUL x w u v c r l Y s s') := by
  unfold archUL
  repeat' (first | (apply isRectUnion_rect <;> linarith) | apply IsRectUnion.union)

lemma archUL_fat (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u - r) (hcv : c + s + s' ≤ v - w) (hY : Y < c - l - s') :
    Fat (archUL x w u v c r l Y s s') := by
  unfold archUL
  have f1 : Fat (rect (x - w - s') (x - w - s) Y (v + w + s') ∪
      rect (x - w - s') (u + w + s') (v + w + s) (v + w + s')) :=
    (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, v + w + (s + s') / 2), by rect_int, by rect_int⟩
  have f2 := f1.union (fat_rect (a := u + w + s) (b := u + w + s') (c := c + s)
    (d := v + w + s') (by linarith) (by linarith))
    ⟨(u + w + (s + s') / 2, v + w + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f3 := f2.union (fat_rect (a := u + w + s) (b := u + r + s') (c := c + s)
    (d := c + s') (by linarith) (by linarith))
    ⟨(u + w + (s + s') / 2, c + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f4 := f3.union (fat_rect (a := u + r + s) (b := u + r + s') (c := c - l - s')
    (d := c + s') (by linarith) (by linarith))
    ⟨(u + r + (s + s') / 2, c + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f5 := f4.union (fat_rect (a := u - r - s') (b := u + r + s') (c := c - l - s')
    (d := c - l - s) (by linarith) (by linarith))
    ⟨(u + r + (s + s') / 2, c - l - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f6 := f5.union (fat_rect (a := u - r - s') (b := u - r - s) (c := c - l - s')
    (d := c + s') (by linarith) (by linarith))
    ⟨(u - r - (s + s') / 2, c - l - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f7 := f6.union (fat_rect (a := u - r - s') (b := u - w - s) (c := c + s)
    (d := c + s') (by linarith) (by linarith))
    ⟨(u - r - (s + s') / 2, c + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f8 := f7.union (fat_rect (a := u - w - s') (b := u - w - s) (c := c + s)
    (d := v - w - s) (by linarith) (by linarith))
    ⟨(u - w - (s + s') / 2, c + (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  have f9 := f8.union (fat_rect (a := x + w + s) (b := u - w - s) (c := v - w - s')
    (d := v - w - s) (by linarith) (by linarith))
    ⟨(u - w - (s + s') / 2, v - w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  exact f9.union (fat_rect (a := x + w + s) (b := x + w + s') (c := Y) (d := v - w - s)
    (by linarith) (by linarith))
    ⟨(x + w + (s + s') / 2, v - w - (s + s') / 2),
      interior_mono Set.subset_union_right (by rect_int), by rect_int⟩

lemma archUL_near (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u - r) (hcv : c + s + s' ≤ v - w) (hY : Y < c - l - s') :
    ∀ p ∈ archUL x w u v c r l Y s s', ∃ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect (x - w) (u + w) (v - w) (v + w) ∪ rect (u - w) (u + w) c (v + w) ∪
      rect (u - r) (u + r) (c - l) c, dist p q ≤ s' := by
  intro p hp
  unfold archUL at hp
  have hs' : 0 ≤ s' := by linarith
  rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals first
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inl (Or.inl hq.1)), hq.2⟩)
        (rect_near (a' := x - w) (b' := x + w) (c' := Y) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inl (Or.inr hq.1)), hq.2⟩)
        (rect_near (a' := x - w) (b' := u + w) (c' := v - w) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inl (Or.inr hq.1), hq.2⟩)
        (rect_near (a' := u - w) (b' := u + w) (c' := c) (d' := v + w)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)
    | exact Exists.imp (fun q hq => ⟨Or.inr hq.1, hq.2⟩)
        (rect_near (a' := u - r) (b' := u + r) (c' := c - l) (d' := c)
          hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) p h)

lemma archUL_far (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u - r) (hcv : c + s + s' ≤ v - w) :
    ∀ p ∈ archUL x w u v c r l Y s s', ∀ q ∈ rect (x - w) (x + w) Y (v + w) ∪
      rect (x - w) (u + w) (v - w) (v + w) ∪ rect (u - w) (u + w) c (v + w) ∪
      rect (u - r) (u + r) (c - l) c, s ≤ dist p q := by
  intro p hp q hq
  unfold archUL at hp
  rcases hq with ((hq | hq) | hq) | hq <;>
    rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    first
    | exact rect_far (Or.inl (by linarith)) p h q hq
    | exact rect_far (Or.inr (Or.inl (by linarith))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p h q hq
    | exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p h q hq

lemma archUL_base (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hl : 0 ≤ l) (hcv : c + s + s' ≤ v - w)
    (hκ : Y + κ < c - l - s') (hκ0 : 0 ≤ κ) :
    ∀ p ∈ archUL x w u v c r l Y s s', Y ≤ p.2 ∧ (p.2 ≤ Y + κ →
      (x - w - s' ≤ p.1 ∧ p.1 ≤ x - w - s) ∨ (x + w + s ≤ p.1 ∧ p.1 ≤ x + w + s')) := by
  intro p hp
  unfold archUL at hp
  rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    rw [mem_rect] at h
  · exact ⟨h.2.2.1, fun _ => Or.inl ⟨h.1, h.2.1⟩⟩
  all_goals first
    | exact ⟨h.2.2.1, fun _ => Or.inr ⟨h.1, h.2.1⟩⟩
    | exact ⟨by linarith [h.2.2.1], fun h' => by exfalso; linarith [h.2.2.1]⟩

lemma archUL_footL (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hl : 0 ≤ l) (hcv : c + s + s' ≤ v - w)
    (hκ : Y + κ < c - l - s') :
    rect (x - w - s') (x - w - s) Y (Y + κ) ⊆ archUL x w u v c r l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archUL
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
    (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩))))))))))

lemma archUL_footR (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hl : 0 ≤ l) (hcv : c + s + s' ≤ v - w)
    (hκ : Y + κ < c - l - s') :
    rect (x + w + s) (x + w + s') Y (Y + κ) ⊆ archUL x w u v c r l Y s s' := by
  intro p hp
  rw [mem_rect] at hp
  unfold archUL
  exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)

end Arches2

/-! ### Terminals with gates in any of the four directions -/

/-- Direction in which the gate of a terminal looks.  For a gate looking up the channel
first rises, then turns left (`upL`) or right (`upR`) to the slot column. -/
inductive GateDir
  | down | left | right | upL | upR
  deriving DecidableEq

/-- L-channel for gates looking down or left (same as `lLead`): column over the slot and the
arm `[x - w, u] × [v - w, v + w]`. -/
def leadA (x w u v Y : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w) (x + w) Y (v + w) ∪ rect (x - w) u (v - w) (v + w)

/-- L-channel for a gate looking right at abscissa `u < x - w`: column over the slot and the
arm `[u, x + w] × [v - w, v + w]`. -/
def leadR (x w u v Y : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w) (x + w) Y (v + w) ∪ rect u (x + w) (v - w) (v + w)

/-- Channel for a gate `[u - w, u + w] × {c}` looking up, slot to the right: column, arm
`[u - w, x + w] × [v - w, v + w]` and riser `[u - w, u + w] × [c, v + w]`. -/
def leadUR (x w u v c Y : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w) (x + w) Y (v + w) ∪ rect (u - w) (x + w) (v - w) (v + w) ∪
    rect (u - w) (u + w) c (v + w)

/-- Channel for a gate `[u - w, u + w] × {c}` looking up, slot to the left: column, arm
`[x - w, u + w] × [v - w, v + w]` and riser `[u - w, u + w] × [c, v + w]`. -/
def leadUL (x w u v c Y : ℝ) : Set (ℝ × ℝ) :=
  rect (x - w) (x + w) Y (v + w) ∪ rect (x - w) (u + w) (v - w) (v + w) ∪
    rect (u - w) (u + w) c (v + w)

/-- Obstacle with gate looking down (strip, or box when `P`). -/
def obB (x w r v l : ℝ) (P : Prop) : Set (ℝ × ℝ) :=
  {p | x - r ≤ p.1 ∧ p.1 ≤ x + r ∧ v + w ≤ p.2 ∧ (P → p.2 ≤ v + w + l)}

/-- Obstacle with gate looking left (strip, or box when `P`). -/
def obA (u v r l : ℝ) (P : Prop) : Set (ℝ × ℝ) :=
  {p | u ≤ p.1 ∧ (P → p.1 ≤ u + l) ∧ v - r ≤ p.2 ∧ p.2 ≤ v + r}

variable {n : ℕ} in
/-- Channel of terminal `i`. -/
def lead4 (d : Fin n → GateDir) (x u v c : Fin n → ℝ) (w Y : ℝ) (i : Fin n) :
    Set (ℝ × ℝ) :=
  match d i with
  | .down => leadA (x i) w (u i) (v i) Y
  | .left => leadA (x i) w (u i) (v i) Y
  | .right => leadR (x i) w (u i) (v i) Y
  | .upL => leadUL (x i) w (u i) (v i) (c i) Y
  | .upR => leadUR (x i) w (u i) (v i) (c i) Y

variable {n : ℕ} in
/-- Obstacle of terminal `i`: for `down` / `left` a strip (or a box when `fin i`) as in `tOb`;
for `right` the box `[u - len, u] × [v - r, v + r]`; for `upL` / `upR` the box
`[u - r, u + r] × [c - len, c]`. -/
def ob4 (d : Fin n → GateDir) (fin : Fin n → Prop) (x u v c r len : Fin n → ℝ) (w : ℝ)
    (i : Fin n) : Set (ℝ × ℝ) :=
  match d i with
  | .down => obB (x i) w (r i) (v i) (len i) (fin i)
  | .left => obA (u i) (v i) (r i) (len i) (fin i)
  | .right => rect (u i - len i) (u i) (v i - r i) (v i + r i)
  | .upL => rect (u i - r i) (u i + r i) (c i - len i) (c i)
  | .upR => rect (u i - r i) (u i + r i) (c i - len i) (c i)

variable {n : ℕ} in
/-- Gate of terminal `i` (a segment of half-width `w`). -/
def gate4 (d : Fin n → GateDir) (x u v c : Fin n → ℝ) (w : ℝ) (i : Fin n) : Set (ℝ × ℝ) :=
  match d i with
  | .down => rect (x i - w) (x i + w) (v i + w) (v i + w)
  | .left => rect (u i) (u i) (v i - w) (v i + w)
  | .right => rect (u i) (u i) (v i - w) (v i + w)
  | .upL => rect (u i - w) (u i + w) (c i) (c i)
  | .upR => rect (u i - w) (u i + w) (c i) (c i)

variable {n : ℕ} in
/-- Arch family of terminal `j`. -/
def arch4 (d : Fin n → GateDir) (x u v c r len : Fin n → ℝ) (w Y : ℝ) (j : Fin n)
    (s s' : ℝ) : Set (ℝ × ℝ) :=
  match d j with
  | .down => archB (x j) w (r j) (v j) (len j) Y s s'
  | .left => archA (x j) w (u j) (v j) (r j) (len j) Y s s'
  | .right => archR (x j) w (u j) (v j) (r j) (len j) Y s s'
  | .upL => archUL (x j) w (u j) (v j) (c j) (r j) (len j) Y s s'
  | .upR => archUR (x j) w (u j) (v j) (c j) (r j) (len j) Y s s'

/-- What `box_routing` needs from one terminal. -/
structure TermKit (Ld Ob G : Set (ℝ × ℝ)) (x w Y κ : ℝ) : Prop where
  ru : IsRectUnion Ld
  fat : Fat Ld
  stub : rect (x - w) (x + w) Y (Y + κ) ⊆ Ld
  base : ∀ p ∈ Ld, Y ≤ p.2 ∧ (p.2 ≤ Y + κ → x - w ≤ p.1 ∧ p.1 ≤ x + w)
  own : Ld ∩ Ob ⊆ G
  gate : G ⊆ Ld
  obY : ∀ p ∈ Ob, Y + κ < p.2

/-- What `box_routing` needs from one arch around `K`. -/
structure ArchKit (A K : Set (ℝ × ℝ)) (x w Y κ s s' : ℝ) : Prop where
  ru : IsRectUnion A
  fat : Fat A
  footL : rect (x - w - s') (x - w - s) Y (Y + κ) ⊆ A
  footR : rect (x + w + s) (x + w + s') Y (Y + κ) ⊆ A
  base : ∀ p ∈ A, Y ≤ p.2 ∧ (p.2 ≤ Y + κ →
    (x - w - s' ≤ p.1 ∧ p.1 ≤ x - w - s) ∨ (x + w + s ≤ p.1 ∧ p.1 ≤ x + w + s'))
  near : ∀ p ∈ A, ∃ q ∈ K, dist p q ≤ s'
  far : ∀ p ∈ A, ∀ q ∈ K, s ≤ dist p q

lemma exists_pos_le4 {a1 a2 a3 a4 : ℝ} (h1 : 0 < a1) (h2 : 0 < a2) (h3 : 0 < a3)
    (h4 : 0 < a4) : ∃ g : ℝ, 0 < g ∧ g ≤ a1 ∧ g ≤ a2 ∧ g ≤ a3 ∧ g ≤ a4 :=
  ⟨min (min a1 a2) (min a3 a4), lt_min (lt_min h1 h2) (lt_min h3 h4),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

section Kits

variable {x w u v c r l Y κ s s' : ℝ} {P : Prop}

lemma leadA_basic (hw : 0 < w) (hu : x + w ≤ u) (hκ : 0 < κ) (hκv : Y + κ < v - w) :
    IsRectUnion (leadA x w u v Y) ∧ Fat (leadA x w u v Y) ∧
    rect (x - w) (x + w) Y (Y + κ) ⊆ leadA x w u v Y ∧
    (∀ p ∈ leadA x w u v Y, Y ≤ p.2 ∧ (p.2 ≤ Y + κ → x - w ≤ p.1 ∧ p.1 ≤ x + w)) := by
  unfold leadA
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isRectUnion_rect (by linarith) (by linarith)).union
      (isRectUnion_rect (by linarith) (by linarith))
  · exact (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x, v), by rect_int, by rect_int⟩
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
  · intro p hp
    rcases hp with hp | hp <;> rw [mem_rect] at hp
    · exact ⟨hp.2.2.1, fun _ => ⟨hp.1, hp.2.1⟩⟩
    · exact ⟨by linarith [hp.2.2.1], fun h => by exfalso; linarith [hp.2.2.1]⟩

lemma leadR_basic (hw : 0 < w) (hu : u < x) (hκ : 0 < κ) (hκv : Y + κ < v - w) :
    IsRectUnion (leadR x w u v Y) ∧ Fat (leadR x w u v Y) ∧
    rect (x - w) (x + w) Y (Y + κ) ⊆ leadR x w u v Y ∧
    (∀ p ∈ leadR x w u v Y, Y ≤ p.2 ∧ (p.2 ≤ Y + κ → x - w ≤ p.1 ∧ p.1 ≤ x + w)) := by
  unfold leadR
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (isRectUnion_rect (by linarith) (by linarith)).union
      (isRectUnion_rect (by linarith) (by linarith))
  · exact (fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x, v), by rect_int, by rect_int⟩
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
  · intro p hp
    rcases hp with hp | hp <;> rw [mem_rect] at hp
    · exact ⟨hp.2.2.1, fun _ => ⟨hp.1, hp.2.1⟩⟩
    · exact ⟨by linarith [hp.2.2.1], fun h => by exfalso; linarith [hp.2.2.1]⟩

lemma leadUR_basic (hw : 0 < w) (hu : u < x) (hκ : 0 < κ) (hc : Y + κ < c)
    (hcv : c < v - w) :
    IsRectUnion (leadUR x w u v c Y) ∧ Fat (leadUR x w u v c Y) ∧
    rect (x - w) (x + w) Y (Y + κ) ⊆ leadUR x w u v c Y ∧
    (∀ p ∈ leadUR x w u v c Y, Y ≤ p.2 ∧ (p.2 ≤ Y + κ → x - w ≤ p.1 ∧ p.1 ≤ x + w)) := by
  unfold leadUR
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((isRectUnion_rect (by linarith) (by linarith)).union
      (isRectUnion_rect (by linarith) (by linarith))).union
      (isRectUnion_rect (by linarith) (by linarith))
  · exact ((fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x, v), by rect_int, by rect_int⟩).union (fat_rect (by linarith) (by linarith))
      ⟨(u, v), interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inl (Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩))
  · intro p hp
    rcases hp with (hp | hp) | hp <;> rw [mem_rect] at hp
    · exact ⟨hp.2.2.1, fun _ => ⟨hp.1, hp.2.1⟩⟩
    · exact ⟨by linarith [hp.2.2.1], fun h => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨by linarith [hp.2.2.1], fun h => by exfalso; linarith [hp.2.2.1]⟩

lemma leadUL_basic (hw : 0 < w) (hu : x < u) (hκ : 0 < κ) (hc : Y + κ < c)
    (hcv : c < v - w) :
    IsRectUnion (leadUL x w u v c Y) ∧ Fat (leadUL x w u v c Y) ∧
    rect (x - w) (x + w) Y (Y + κ) ⊆ leadUL x w u v c Y ∧
    (∀ p ∈ leadUL x w u v c Y, Y ≤ p.2 ∧ (p.2 ≤ Y + κ → x - w ≤ p.1 ∧ p.1 ≤ x + w)) := by
  unfold leadUL
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((isRectUnion_rect (by linarith) (by linarith)).union
      (isRectUnion_rect (by linarith) (by linarith))).union
      (isRectUnion_rect (by linarith) (by linarith))
  · exact ((fat_rect (by linarith) (by linarith)).union (fat_rect (by linarith) (by linarith))
      ⟨(x, v), by rect_int, by rect_int⟩).union (fat_rect (by linarith) (by linarith))
      ⟨(u, v), interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inl (Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩))
  · intro p hp
    rcases hp with (hp | hp) | hp <;> rw [mem_rect] at hp
    · exact ⟨hp.2.2.1, fun _ => ⟨hp.1, hp.2.1⟩⟩
    · exact ⟨by linarith [hp.2.2.1], fun h => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨by linarith [hp.2.2.1], fun h => by exfalso; linarith [hp.2.2.1]⟩

lemma termKit_B (hw : 0 < w) (hu : u = x + w) (hκ : 0 < κ) (hκv : Y + κ < v - w) :
    TermKit (leadA x w u v Y) (obB x w r v l P) (rect (x - w) (x + w) (v + w) (v + w))
      x w Y κ := by
  obtain ⟨h1, h2, h3, h4⟩ := leadA_basic hw (le_of_eq hu.symm) hκ hκv
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · rintro p ⟨hp, o1, o2, o3, -⟩
    unfold leadA at hp
    rw [mem_rect]
    rcases hp with hp | hp <;> rw [mem_rect] at hp
    · exact ⟨hp.1, hp.2.1, o3, hp.2.2.2⟩
    · exact ⟨hp.1, by linarith [hp.2.1], o3, hp.2.2.2⟩
  · intro p hp
    rw [mem_rect] at hp
    unfold leadA
    exact Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], hp.2.2.2⟩)
  · rintro p ⟨-, -, o3, -⟩
    linarith

lemma termKit_A (hw : 0 < w) (hu : x + w < u) (hκ : 0 < κ) (hκv : Y + κ < v - w)
    (hvr : Y + κ < v - r) :
    TermKit (leadA x w u v Y) (obA u v r l P) (rect u u (v - w) (v + w)) x w Y κ := by
  obtain ⟨h1, h2, h3, h4⟩ := leadA_basic hw hu.le hκ hκv
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · rintro p ⟨hp, o1, -, -, -⟩
    unfold leadA at hp
    rcases hp with hp | hp <;> rw [mem_rect] at hp
    · exfalso
      linarith [hp.2.1]
    · exact mem_rect.2 ⟨o1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · intro p hp
    rw [mem_rect] at hp
    unfold leadA
    exact Or.inr (mem_rect.2 ⟨by linarith [hp.1], hp.2.1, hp.2.2.1, hp.2.2.2⟩)
  · rintro p ⟨-, -, o3, -⟩
    linarith

lemma termKit_R (hw : 0 < w) (hu : u < x - w) (hκ : 0 < κ) (hκv : Y + κ < v - w)
    (hvr : Y + κ < v - r) :
    TermKit (leadR x w u v Y) (rect (u - l) u (v - r) (v + r)) (rect u u (v - w) (v + w))
      x w Y κ := by
  obtain ⟨h1, h2, h3, h4⟩ := leadR_basic hw (by linarith : u < x) hκ hκv
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · rintro p ⟨hp, ho⟩
    rw [mem_rect] at ho
    unfold leadR at hp
    rcases hp with hp | hp <;> rw [mem_rect] at hp
    · exfalso
      linarith [hp.1, ho.2.1]
    · exact mem_rect.2 ⟨hp.1, ho.2.1, hp.2.2.1, hp.2.2.2⟩
  · intro p hp
    rw [mem_rect] at hp
    unfold leadR
    exact Or.inr (mem_rect.2 ⟨hp.1, by linarith [hp.2.1], hp.2.2.1, hp.2.2.2⟩)
  · intro p hp
    rw [mem_rect] at hp
    linarith [hp.2.2.1]

lemma termKit_UR (hw : 0 < w) (hwr : w ≤ r) (hl : 0 ≤ l) (hux : u + r < x - w)
    (hcv : c < v - w) (hκ : 0 < κ) (hYc : Y + κ < c - l) :
    TermKit (leadUR x w u v c Y) (rect (u - r) (u + r) (c - l) c)
      (rect (u - w) (u + w) c c) x w Y κ := by
  obtain ⟨h1, h2, h3, h4⟩ := leadUR_basic hw (by linarith : u < x) hκ (by linarith : Y + κ < c) hcv
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · rintro p ⟨hp, ho⟩
    rw [mem_rect] at ho
    unfold leadUR at hp
    rcases hp with (hp | hp) | hp <;> rw [mem_rect] at hp
    · exfalso
      linarith [hp.1, ho.2.1]
    · exfalso
      linarith [hp.2.2.1, ho.2.2.2]
    · exact mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, ho.2.2.2⟩
  · intro p hp
    rw [mem_rect] at hp
    unfold leadUR
    exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
  · intro p hp
    rw [mem_rect] at hp
    linarith [hp.2.2.1]

lemma termKit_UL (hw : 0 < w) (hwr : w ≤ r) (hl : 0 ≤ l) (hux : x + w < u - r)
    (hcv : c < v - w) (hκ : 0 < κ) (hYc : Y + κ < c - l) :
    TermKit (leadUL x w u v c Y) (rect (u - r) (u + r) (c - l) c)
      (rect (u - w) (u + w) c c) x w Y κ := by
  obtain ⟨h1, h2, h3, h4⟩ := leadUL_basic hw (by linarith : x < u) hκ (by linarith : Y + κ < c) hcv
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
  · rintro p ⟨hp, ho⟩
    rw [mem_rect] at ho
    unfold leadUL at hp
    rcases hp with (hp | hp) | hp <;> rw [mem_rect] at hp
    · exfalso
      linarith [hp.2.1, ho.1]
    · exfalso
      linarith [hp.2.2.1, ho.2.2.2]
    · exact mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, ho.2.2.2⟩
  · intro p hp
    rw [mem_rect] at hp
    unfold leadUL
    exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
  · intro p hp
    rw [mem_rect] at hp
    linarith [hp.2.2.1]

lemma archKit_B (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hu : u = x + w) (hv : Y < v - w) (hκ0 : 0 ≤ κ) (hκ : Y + κ < v + w - s') (hP : P) :
    ArchKit (archB x w r v l Y s s') (leadA x w u v Y ∪ obB x w r v l P) x w Y κ s s' := by
  have hY : Y < v + w - s' := by linarith
  refine ⟨archB_ru hw hs hss hwr hl hY, archB_fat hw hs hss hwr hl hY, archB_footL hss hκ,
    archB_footR hss hκ, archB_base hs hss hl hκ hκ0, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hd⟩ := archB_near hw hs hss hwr hl hY p hp
    refine ⟨q, ?_, hd⟩
    rcases hq with hq | hq
    · exact Or.inl (Or.inl hq)
    · rw [mem_rect] at hq
      exact Or.inr ⟨hq.1, hq.2.1, hq.2.2.1, fun _ => hq.2.2.2⟩
  · intro p hp q hq
    refine archB_far hs hss hwr hl p hp q ?_
    rcases hq with (hq | hq) | hq
    · exact Or.inl hq
    · rw [mem_rect] at hq
      exact Or.inl (mem_rect.2 ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2.1],
        hq.2.2.2⟩)
    · obtain ⟨a, b, c', d'⟩ := hq
      exact Or.inr (mem_rect.2 ⟨a, b, c', d' hP⟩)

lemma archKit_A (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u) (hκ0 : 0 ≤ κ) (hκ : Y + κ < v - r - s') (hP : P) :
    ArchKit (archA x w u v r l Y s s') (leadA x w u v Y ∪ obA u v r l P) x w Y κ s s' := by
  have hY : Y < v - r - s' := by linarith
  refine ⟨archA_ru hw hs hss hwr hl hux hY, archA_fat hw hs hss hwr hl hux hY,
    archA_footL hw hs hss hwr hκ, archA_footR hw hs hss hwr hκ,
    archA_base hw hs hss hwr hκ hκ0, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hd⟩ := archA_near hw hs hss hwr hl hux hY p hp
    refine ⟨q, ?_, hd⟩
    rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    · rw [mem_rect] at hq
      exact Or.inr ⟨hq.1, fun _ => hq.2.1, hq.2.2.1, hq.2.2.2⟩
  · intro p hp q hq
    refine archA_far hw hs hss hwr hl hux p hp q ?_
    rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    · obtain ⟨a, b, c', d'⟩ := hq
      exact Or.inr (mem_rect.2 ⟨a, b hP, c', d'⟩)

lemma archKit_R (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + s + s' ≤ x - w) (hκ0 : 0 ≤ κ) (hκ : Y + κ < v - r - s') :
    ArchKit (archR x w u v r l Y s s') (leadR x w u v Y ∪ rect (u - l) u (v - r) (v + r))
      x w Y κ s s' := by
  have hY : Y < v - r - s' := by linarith
  exact ⟨archR_ru hw hs hss hwr hl hux hY, archR_fat hw hs hss hwr hl hux hY,
    archR_footL hw hs hss hwr hκ, archR_footR hw hs hss hwr hκ,
    archR_base hw hs hss hwr hκ hκ0, archR_near hw hs hss hwr hl hux hY,
    archR_far hw hs hss hwr hl hux⟩

lemma archKit_UR (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : u + r + s + s' ≤ x - w) (hcv : c + s + s' ≤ v - w) (hκ0 : 0 ≤ κ)
    (hκ : Y + κ < c - l - s') :
    ArchKit (archUR x w u v c r l Y s s') (leadUR x w u v c Y ∪ rect (u - r) (u + r) (c - l) c)
      x w Y κ s s' := by
  have hY : Y < c - l - s' := by linarith
  exact ⟨archUR_ru hw hs hss hwr hl hux hcv hY, archUR_fat hw hs hss hwr hl hux hcv hY,
    archUR_footL hw hs hss hl hcv hκ, archUR_footR hw hs hss hl hcv hκ,
    archUR_base hw hs hss hl hcv hκ hκ0, archUR_near hw hs hss hwr hl hux hcv hY,
    archUR_far hw hs hss hwr hl hux hcv⟩

lemma archKit_UL (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hwr : w ≤ r) (hl : 0 ≤ l)
    (hux : x + w + s + s' ≤ u - r) (hcv : c + s + s' ≤ v - w) (hκ0 : 0 ≤ κ)
    (hκ : Y + κ < c - l - s') :
    ArchKit (archUL x w u v c r l Y s s') (leadUL x w u v c Y ∪ rect (u - r) (u + r) (c - l) c)
      x w Y κ s s' := by
  have hY : Y < c - l - s' := by linarith
  exact ⟨archUL_ru hw hs hss hwr hl hux hcv hY, archUL_fat hw hs hss hwr hl hux hcv hY,
    archUL_footL hw hs hss hl hcv hκ, archUL_footR hw hs hss hl hcv hκ,
    archUL_base hw hs hss hl hcv hκ hκ0, archUL_near hw hs hss hwr hl hux hcv hY,
    archUL_far hw hs hss hwr hl hux hcv⟩

end Kits

/-- **Routing with gates looking in any of the four directions.**

Terminals `i` in slot order (`x i`), gate direction `d i`:
* `down`: obstacle `obB` (strip upwards from `v i + w`, box of height `len i` if `fin i`),
  gate on its bottom side, channel `leadA` (column over the slot; `u i = x i + w`);
* `left`: obstacle `obA` (strip to the right from `u i`, box if `fin i`), channel `leadA`
  (column, then arm to the right; `x i + w < u i`);
* `right`: box `[u i - len i, u i] × [v i ± r i]`, gate on its right side, channel `leadR`
  (arm to the right, then column; `u i < x i - w`);
* `upR` / `upL`: box `[u i ± r i] × [c i - len i, c i]`, gate on its top side, channel
  `leadUR` / `leadUL` (riser, arm at height `v i` to the slot on the right / left, column).
Avoidance is stated as disjointness of channels, obstacles and forbidden rectangles
(`hLL`, `hLOb`, `hLR`); each obstacle and channel lies above the bus line `y = Y`.  The core
word is non-alternating; every other terminal is an interior box (`fin e`, `w ≤ r e`,
`0 ≤ len e`) with a core terminal of its label and a margin `δ` (`hsepB`, `hsepR`, `hsepD`).
Conclusion as in `routing_for_glue_general`. -/
theorem routing_four_dir {L : Type*} {n k : ℕ} (lab : Fin n → L) (d : Fin n → GateDir)
    (fin core : Fin n → Prop) (x u v c r len : Fin n → ℝ) (fa fb fc fd : Fin k → ℝ)
    (w D Y X0 X1 Y0 Y1 δ : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hδ : 0 < δ)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hbox : ∀ e, ¬ core e → fin e ∧ w ≤ r e ∧ 0 ≤ len e ∧ ∃ g, core g ∧ lab g = lab e)
    (hv : ∀ i, Y < v i - w)
    (hdown : ∀ i, d i = .down → u i = x i + w)
    (hleft : ∀ i, d i = .left → x i + w < u i ∧ Y < v i - r i)
    (hright : ∀ i, d i = .right → u i < x i - w ∧ Y < v i - r i)
    (hupL : ∀ i, d i = .upL → w ≤ r i ∧ 0 ≤ len i ∧ x i + w < u i - r i ∧ c i < v i - w ∧
      Y < c i - len i)
    (hupR : ∀ i, d i = .upR → w ≤ r i ∧ 0 ≤ len i ∧ u i + r i < x i - w ∧ c i < v i - w ∧
      Y < c i - len i)
    (hLL : ∀ i j, lab i ≠ lab j →
      Disjoint (lead4 d x u v c w Y i) (lead4 d x u v c w Y j))
    (hLOb : ∀ i j, i ≠ j → Disjoint (lead4 d x u v c w Y i) (ob4 d fin x u v c r len w j))
    (hLR : ∀ i j, Disjoint (lead4 d x u v c w Y i) (rect (fa j) (fb j) (fc j) (fd j)))
    (hrectY : ∀ j, Y < fc j)
    (hsepB : ∀ e, ¬ core e → ∀ i, i ≠ e →
      ∀ p ∈ lead4 d x u v c w Y e ∪ ob4 d fin x u v c r len w e,
      ∀ q ∈ lead4 d x u v c w Y i ∪ ob4 d fin x u v c r len w i, δ ≤ dist p q)
    (hsepR : ∀ e, ¬ core e → ∀ j,
      ∀ p ∈ lead4 d x u v c w Y e ∪ ob4 d fin x u v c r len w e,
      ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j), δ ≤ dist p q)
    (hsepD : ∀ e, ¬ core e → ∀ p ∈ lead4 d x u v c w Y e ∪ ob4 d fin x u v c r len w e,
      X0 + δ ≤ p.1 ∧ p.1 + δ ≤ X1 ∧ p.2 + δ ≤ Y1)
    (hY0 : Y0 ≤ Y - D) (hLD : ∀ i, lead4 d x u v c w Y i ⊆ rect X0 X1 Y0 Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lead4 d x u v c w Y i ⊆ C (lab i)) ∧
      (∀ i, gate4 d x u v c w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ ob4 d fin x u v c r len w j ⊆ gate4 d x u v c w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (ob4 d fin x u v c r len w j)) ∧
      (∀ a, Disjoint (C a)
        (boxForbidden (ob4 d fin x u v c r len w) (gate4 d x u v c w) fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lead4 d x u v c w Y i) ∨
        (∃ e, ¬ core e ∧ ∃ q ∈ lead4 d x u v c w Y e ∪ ob4 d fin x u v c r len w e,
          dist p q ≤ δ) ∨
        (Y - D ≤ p.2 ∧ p.2 ≤ Y + δ ∧ X0 ≤ p.1 ∧ p.1 ≤ X1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  classical
  have hgap : ∀ i, ∃ g : ℝ, 0 < g ∧ Y + g ≤ v i - w ∧
      (d i = .left → x i + w + g ≤ u i ∧ Y + g ≤ v i - r i) ∧
      (d i = .right → u i + g ≤ x i - w ∧ Y + g ≤ v i - r i) ∧
      (d i = .upL → x i + w + g ≤ u i - r i ∧ c i + g ≤ v i - w ∧ Y + g ≤ c i - len i) ∧
      (d i = .upR → u i + r i + g ≤ x i - w ∧ c i + g ≤ v i - w ∧ Y + g ≤ c i - len i) := by
    intro i
    have h0 := hv i
    rcases hd : d i with _ | _ | _ | _ | _
    · exact ⟨v i - w - Y, by linarith, by linarith, fun h => (by cases h), fun h => (by cases h),
        fun h => (by cases h), fun h => (by cases h)⟩
    · obtain ⟨h1, h2⟩ := hleft i hd
      obtain ⟨g, hg, g1, g2, g3, -⟩ := exists_pos_le4 (a1 := v i - w - Y)
        (a2 := u i - x i - w) (a3 := v i - r i - Y) (a4 := 1) (by linarith) (by linarith)
        (by linarith) one_pos
      exact ⟨g, hg, by linarith, fun _ => ⟨by linarith, by linarith⟩, fun h => (by cases h),
        fun h => (by cases h), fun h => (by cases h)⟩
    · obtain ⟨h1, h2⟩ := hright i hd
      obtain ⟨g, hg, g1, g2, g3, -⟩ := exists_pos_le4 (a1 := v i - w - Y)
        (a2 := x i - w - u i) (a3 := v i - r i - Y) (a4 := 1) (by linarith) (by linarith)
        (by linarith) one_pos
      exact ⟨g, hg, by linarith, fun h => (by cases h), fun _ => ⟨by linarith, by linarith⟩,
        fun h => (by cases h), fun h => (by cases h)⟩
    · obtain ⟨-, -, h1, h2, h3⟩ := hupL i hd
      obtain ⟨g, hg, g1, g2, g3, g4⟩ := exists_pos_le4 (a1 := v i - w - Y)
        (a2 := u i - r i - (x i + w)) (a3 := v i - w - c i) (a4 := c i - len i - Y)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨g, hg, by linarith, fun h => (by cases h), fun h => (by cases h),
        fun _ => ⟨by linarith, by linarith, by linarith⟩, fun h => (by cases h)⟩
    · obtain ⟨-, -, h1, h2, h3⟩ := hupR i hd
      obtain ⟨g, hg, g1, g2, g3, g4⟩ := exists_pos_le4 (a1 := v i - w - Y)
        (a2 := x i - w - (u i + r i)) (a3 := v i - w - c i) (a4 := c i - len i - Y)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨g, hg, by linarith, fun h => (by cases h), fun h => (by cases h),
        fun h => (by cases h), fun _ => ⟨by linarith, by linarith, by linarith⟩⟩
  choose g hg using hgap
  obtain ⟨ε, hε, hεg⟩ := exists_pos_lb g (fun i => (hg i).1)
  have E0 : ∀ i, Y + ε ≤ v i - w := fun i => by linarith [(hg i).2.1, hεg i]
  have EL : ∀ i, d i = .left → x i + w + ε ≤ u i ∧ Y + ε ≤ v i - r i := by
    intro i h
    obtain ⟨a1, a2⟩ := (hg i).2.2.1 h
    have := hεg i
    exact ⟨by linarith, by linarith⟩
  have ER : ∀ i, d i = .right → u i + ε ≤ x i - w ∧ Y + ε ≤ v i - r i := by
    intro i h
    obtain ⟨a1, a2⟩ := (hg i).2.2.2.1 h
    have := hεg i
    exact ⟨by linarith, by linarith⟩
  have EUL : ∀ i, d i = .upL →
      x i + w + ε ≤ u i - r i ∧ c i + ε ≤ v i - w ∧ Y + ε ≤ c i - len i := by
    intro i h
    obtain ⟨a1, a2, a3⟩ := (hg i).2.2.2.2.1 h
    have := hεg i
    exact ⟨by linarith, by linarith, by linarith⟩
  have EUR : ∀ i, d i = .upR →
      u i + r i + ε ≤ x i - w ∧ c i + ε ≤ v i - w ∧ Y + ε ≤ c i - len i := by
    intro i h
    obtain ⟨a1, a2, a3⟩ := (hg i).2.2.2.2.2 h
    have := hεg i
    exact ⟨by linarith, by linarith, by linarith⟩
  have hκ : (0 : ℝ) < ε / 4 := by linarith
  have kit : ∀ i, TermKit (lead4 d x u v c w Y i) (ob4 d fin x u v c r len w i)
      (gate4 d x u v c w i) (x i) w Y (ε / 4) := by
    intro i
    have e0 := E0 i
    rcases hd : d i with _ | _ | _ | _ | _ <;> simp only [lead4, ob4, gate4, hd]
    · exact termKit_B hw (hdown i hd) hκ (by linarith)
    · exact termKit_A hw (hleft i hd).1 hκ (by linarith) (by linarith [(EL i hd).2])
    · exact termKit_R hw (hright i hd).1 hκ (by linarith) (by linarith [(ER i hd).2])
    · obtain ⟨hwr, hl, h1, h2, -⟩ := hupL i hd
      exact termKit_UL hw hwr hl h1 h2 hκ (by linarith [(EUL i hd).2.2])
    · obtain ⟨hwr, hl, h1, h2, -⟩ := hupR i hd
      exact termKit_UR hw hwr hl h1 h2 hκ (by linarith [(EUR i hd).2.2])
  have akit : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ε / 4 →
      ArchKit (arch4 d x u v c r len w Y j s s')
        (lead4 d x u v c w Y j ∪ ob4 d fin x u v c r len w j) (x j) w Y (ε / 4) s s' := by
    intro j hj s s' hs hss hs'
    obtain ⟨hfin, hwr, hl, -⟩ := hbox j hj
    have e0 := E0 j
    rcases hd : d j with _ | _ | _ | _ | _ <;> simp only [arch4, lead4, ob4, hd]
    · exact archKit_B hw hs hss hwr hl (hdown j hd) (hv j) hκ.le (by linarith) hfin
    · exact archKit_A hw hs hss hwr hl (by linarith [(EL j hd).1]) hκ.le
        (by linarith [(EL j hd).2]) hfin
    · exact archKit_R hw hs hss hwr hl (by linarith [(ER j hd).1]) hκ.le
        (by linarith [(ER j hd).2])
    · exact archKit_UL hw hs hss hwr hl (by linarith [(EUL j hd).1])
        (by linarith [(EUL j hd).2.1]) hκ.le (by linarith [(EUL j hd).2.2])
    · exact archKit_UR hw hs hss hwr hl (by linarith [(EUR j hd).1])
        (by linarith [(EUR j hd).2.1]) hκ.le (by linarith [(EUR j hd).2.2])
  exact box_routing lab core x (lead4 d x u v c w Y) (ob4 d fin x u v c r len w)
    (gate4 d x u v c w) (arch4 d x u v c r len w Y) fa fb fc fd w (ε / 4) (ε / 4) D Y Y0 Y1
    X0 X1 δ hw hκ hκ hD hδ hx hcore (fun e he => (hbox e he).2.2.2)
    (fun i => (kit i).ru) (fun i => (kit i).fat) (fun i => (kit i).stub)
    (fun i => (kit i).base) hLL hLOb hLR (fun i => (kit i).own) (fun i => (kit i).gate)
    (fun i => (kit i).obY) hrectY
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').ru)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').fat)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').footL)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').footR)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').base)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').near)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').far)
    hsepB hsepR hsepD hY0 hLD

/-- **`routing_four_dir` with automatic core choice**: `hbox` does not ask for a core terminal
of the label; for a label without core terminal its first terminal is made core
(`autoCore`). -/
theorem routing_four_dir_auto {L : Type*} {n k : ℕ} (lab : Fin n → L) (d : Fin n → GateDir)
    (fin core : Fin n → Prop) (x u v c r len : Fin n → ℝ) (fa fb fc fd : Fin k → ℝ)
    (w D Y X0 X1 Y0 Y1 δ : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hδ : 0 < δ)
    (hx : ∀ i j : Fin n, i < j → x i + 2 * w < x j)
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hbox : ∀ e, ¬ core e → fin e ∧ w ≤ r e ∧ 0 ≤ len e)
    (hv : ∀ i, Y < v i - w)
    (hdown : ∀ i, d i = .down → u i = x i + w)
    (hleft : ∀ i, d i = .left → x i + w < u i ∧ Y < v i - r i)
    (hright : ∀ i, d i = .right → u i < x i - w ∧ Y < v i - r i)
    (hupL : ∀ i, d i = .upL → w ≤ r i ∧ 0 ≤ len i ∧ x i + w < u i - r i ∧ c i < v i - w ∧
      Y < c i - len i)
    (hupR : ∀ i, d i = .upR → w ≤ r i ∧ 0 ≤ len i ∧ u i + r i < x i - w ∧ c i < v i - w ∧
      Y < c i - len i)
    (hLL : ∀ i j, lab i ≠ lab j →
      Disjoint (lead4 d x u v c w Y i) (lead4 d x u v c w Y j))
    (hLOb : ∀ i j, i ≠ j → Disjoint (lead4 d x u v c w Y i) (ob4 d fin x u v c r len w j))
    (hLR : ∀ i j, Disjoint (lead4 d x u v c w Y i) (rect (fa j) (fb j) (fc j) (fd j)))
    (hrectY : ∀ j, Y < fc j)
    (hsepB : ∀ e, ¬ core e → ∀ i, i ≠ e →
      ∀ p ∈ lead4 d x u v c w Y e ∪ ob4 d fin x u v c r len w e,
      ∀ q ∈ lead4 d x u v c w Y i ∪ ob4 d fin x u v c r len w i, δ ≤ dist p q)
    (hsepR : ∀ e, ¬ core e → ∀ j,
      ∀ p ∈ lead4 d x u v c w Y e ∪ ob4 d fin x u v c r len w e,
      ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j), δ ≤ dist p q)
    (hsepD : ∀ e, ¬ core e → ∀ p ∈ lead4 d x u v c w Y e ∪ ob4 d fin x u v c r len w e,
      X0 + δ ≤ p.1 ∧ p.1 + δ ≤ X1 ∧ p.2 + δ ≤ Y1)
    (hY0 : Y0 ≤ Y - D) (hLD : ∀ i, lead4 d x u v c w Y i ⊆ rect X0 X1 Y0 Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, lead4 d x u v c w Y i ⊆ C (lab i)) ∧
      (∀ i, gate4 d x u v c w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ ob4 d fin x u v c r len w j ⊆ gate4 d x u v c w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (ob4 d fin x u v c r len w j)) ∧
      (∀ a, Disjoint (C a)
        (boxForbidden (ob4 d fin x u v c r len w) (gate4 d x u v c w) fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ lead4 d x u v c w Y i) ∨
        (∃ e, ¬ core e ∧ ∃ q ∈ lead4 d x u v c w Y e ∪ ob4 d fin x u v c r len w e,
          dist p q ≤ δ) ∨
        (Y - D ≤ p.2 ∧ p.2 ≤ Y + δ ∧ X0 ≤ p.1 ∧ p.1 ≤ X1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  have hn : ∀ e, ¬ autoCore lab core e → ¬ core e := fun e he => not_core_of_not_autoCore he
  obtain ⟨C, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
    routing_four_dir lab d fin (autoCore lab core) x u v c r len fa fb fc fd
      w D Y X0 X1 Y0 Y1 δ hw hD hδ hx (autoCore_word lab core hcore)
      (fun e he => ⟨(hbox e (hn e he)).1, (hbox e (hn e he)).2.1, (hbox e (hn e he)).2.2,
        autoCore_anc lab core e⟩)
      hv hdown hleft hright hupL hupR hLL hLOb hLR hrectY
      (fun e he => hsepB e (hn e he)) (fun e he => hsepR e (hn e he))
      (fun e he => hsepD e (hn e he)) hY0 hLD
  refine ⟨C, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_, c13, c14⟩
  intro a p hp
  rcases c12 a p hp with h | ⟨e, he, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, hn e he, h⟩)
  · exact Or.inr (Or.inr h)

lemma rect_sub {a b c d a' b' c' d' : ℝ} (h1 : a' ≤ a) (h2 : b ≤ b') (h3 : c' ≤ c)
    (h4 : d ≤ d') : rect a b c d ⊆ rect a' b' c' d' := by
  intro p hp
  rw [mem_rect] at hp ⊢
  exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩

/-- The hypotheses of `routing_four_dir` are consistent, with gates looking right and up: two
boundary terminals with gates looking down (labels `0`, `1`, slots `0`, `30`), a box with its
gate looking right (label `1`, slot `10`) and a box with its gate looking up, channel turning
right (label `0`, slot `20`).  The slot word `0, 1, 0, 1` alternates. -/
example : ∃ C : ℕ → Set (ℝ × ℝ), (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
    IsConnected (C 0) ∧ IsConnected (C 1) := by
  have hcast : ∀ i : Fin 4, (0 : ℝ) ≤ ((i : ℕ) : ℝ) ∧ ((i : ℕ) : ℝ) ≤ 3 := by
    intro i
    have h := i.isLt
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : (i : ℕ) ≤ 3)⟩
  have b0 : lead4 ![GateDir.down, .right, .upR, .down] ![0, 10, 20, 30] ![1/2, 8, 16, 61/2]
      ![5, 5, 6, 5] ![0, 0, 3, 0] (1/2) 0 0 ∪
      ob4 ![GateDir.down, .right, .upR, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 8, 16, 61/2] ![5, 5, 6, 5] ![0, 0, 3, 0] (fun _ => 1) ![10, 2, 2, 10] (1/2) 0 ⊆
      rect (-5) 1 0 (31/2) := by
    show leadA 0 (1/2) (1/2) 5 0 ∪ obB 0 (1/2) 1 5 10 True ⊆ _
    intro p hp
    refine mem_rect.2 ?_
    rcases hp with (hp | hp) | ⟨h1, h2, h3, h4⟩
    · rw [mem_rect] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2.1, by linarith [hp.2.2.2]⟩
    · rw [mem_rect] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.1],
        by linarith [hp.2.2.2]⟩
    · have := h4 trivial
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have b1 : lead4 ![GateDir.down, .right, .upR, .down] ![0, 10, 20, 30] ![1/2, 8, 16, 61/2]
      ![5, 5, 6, 5] ![0, 0, 3, 0] (1/2) 0 1 ∪
      ob4 ![GateDir.down, .right, .upR, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 8, 16, 61/2] ![5, 5, 6, 5] ![0, 0, 3, 0] (fun _ => 1) ![10, 2, 2, 10] (1/2) 1 ⊆
      rect 5 11 0 (31/2) := by
    show leadR 10 (1/2) 8 5 0 ∪ rect (8 - 2) 8 (5 - 1) (5 + 1) ⊆ _
    unfold leadR
    refine Set.union_subset (Set.union_subset ?_ ?_) ?_ <;> apply rect_sub <;> norm_num
  have b2 : lead4 ![GateDir.down, .right, .upR, .down] ![0, 10, 20, 30] ![1/2, 8, 16, 61/2]
      ![5, 5, 6, 5] ![0, 0, 3, 0] (1/2) 0 2 ∪
      ob4 ![GateDir.down, .right, .upR, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 8, 16, 61/2] ![5, 5, 6, 5] ![0, 0, 3, 0] (fun _ => 1) ![10, 2, 2, 10] (1/2) 2 ⊆
      rect 15 21 0 (31/2) := by
    show leadUR 20 (1/2) 16 6 3 0 ∪ rect (16 - 1) (16 + 1) (3 - 2) 3 ⊆ _
    unfold leadUR
    refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_ <;>
      apply rect_sub <;> norm_num
  have b3 : lead4 ![GateDir.down, .right, .upR, .down] ![0, 10, 20, 30] ![1/2, 8, 16, 61/2]
      ![5, 5, 6, 5] ![0, 0, 3, 0] (1/2) 0 3 ∪
      ob4 ![GateDir.down, .right, .upR, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 8, 16, 61/2] ![5, 5, 6, 5] ![0, 0, 3, 0] (fun _ => 1) ![10, 2, 2, 10] (1/2) 3 ⊆
      rect 25 31 0 (31/2) := by
    show leadA 30 (1/2) (61/2) 5 0 ∪ obB 30 (1/2) 1 5 10 True ⊆ _
    intro p hp
    refine mem_rect.2 ?_
    rcases hp with (hp | hp) | ⟨h1, h2, h3, h4⟩
    · rw [mem_rect] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2.1, by linarith [hp.2.2.2]⟩
    · rw [mem_rect] at hp
      exact ⟨by linarith [hp.1], by linarith [hp.2.1], by linarith [hp.2.2.1],
        by linarith [hp.2.2.2]⟩
    · have := h4 trivial
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbb : ∀ i : Fin 4,
      lead4 ![GateDir.down, .right, .upR, .down] ![0, 10, 20, 30] ![1/2, 8, 16, 61/2]
        ![5, 5, 6, 5] ![0, 0, 3, 0] (1/2) 0 i ∪
      ob4 ![GateDir.down, .right, .upR, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 8, 16, 61/2] ![5, 5, 6, 5] ![0, 0, 3, 0] (fun _ => 1) ![10, 2, 2, 10] (1/2) i ⊆
      rect (10 * ((i : ℕ) : ℝ) - 5) (10 * ((i : ℕ) : ℝ) + 1) 0 (31/2) := by
    intro i
    fin_cases i
    · exact b0.trans (rect_sub (by norm_num) (by norm_num) le_rfl le_rfl)
    · exact b1.trans (rect_sub (by norm_num) (by norm_num) le_rfl le_rfl)
    · exact b2.trans (rect_sub (by norm_num) (by norm_num) le_rfl le_rfl)
    · exact b3.trans (rect_sub (by norm_num) (by norm_num) le_rfl le_rfl)
  have sep : ∀ i j : Fin 4, i ≠ j →
      ∀ p ∈ lead4 ![GateDir.down, .right, .upR, .down] ![0, 10, 20, 30] ![1/2, 8, 16, 61/2]
        ![5, 5, 6, 5] ![0, 0, 3, 0] (1/2) 0 i ∪
      ob4 ![GateDir.down, .right, .upR, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 8, 16, 61/2] ![5, 5, 6, 5] ![0, 0, 3, 0] (fun _ => 1) ![10, 2, 2, 10] (1/2) i,
      ∀ q ∈ lead4 ![GateDir.down, .right, .upR, .down] ![0, 10, 20, 30] ![1/2, 8, 16, 61/2]
        ![5, 5, 6, 5] ![0, 0, 3, 0] (1/2) 0 j ∪
      ob4 ![GateDir.down, .right, .upR, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 8, 16, 61/2] ![5, 5, 6, 5] ![0, 0, 3, 0] (fun _ => 1) ![10, 2, 2, 10] (1/2) j,
      1 ≤ dist p q := by
    intro i j hij p hp q hq
    have hp' := mem_rect.1 (hbb i hp)
    have hq' := mem_rect.1 (hbb j hq)
    rcases lt_or_gt_of_ne hij with h | h
    · have h1 : (i : ℕ) + 1 ≤ j := h
      have h2 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h1
      exact le_trans (le_abs.2 (Or.inr (by linarith))) (abs_fst_le_dist p q)
    · have h1 : (j : ℕ) + 1 ≤ i := h
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h1
      exact le_trans (le_abs.2 (Or.inl (by linarith))) (abs_fst_le_dist p q)
  obtain ⟨C, -, -, h3, -, h5, -⟩ := routing_four_dir (fun i : Fin 4 => (i : ℕ) % 2)
    ![GateDir.down, .right, .upR, .down] (fun _ => True)
    (fun i : Fin 4 => (i : ℕ) = 0 ∨ (i : ℕ) = 3) ![0, 10, 20, 30] ![1/2, 8, 16, 61/2]
    ![5, 5, 6, 5] ![0, 0, 3, 0] (fun _ => 1) ![10, 2, 2, 10]
    (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 Fin.elim0 Fin.elim0
    (1/2) 5 0 (-10) 50 (-10) 20 1 (by norm_num) (by norm_num) (by norm_num)
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at h ⊢ <;> norm_num)
    (by
      intro i j k l hi hj hk hl hij hjk hkl _ _
      exfalso
      rw [Fin.lt_def] at hij hjk hkl
      omega)
    (by
      intro e he
      fin_cases e
      · exact absurd (Or.inl rfl) he
      · exact ⟨trivial, show (1/2 : ℝ) ≤ 1 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
          ⟨3, Or.inr rfl, rfl⟩⟩
      · exact ⟨trivial, show (1/2 : ℝ) ≤ 1 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
          ⟨0, Or.inl rfl, rfl⟩⟩
      · exact absurd (Or.inr rfl) he)
    (by
      intro i
      fin_cases i
      · show (0 : ℝ) < 5 - 1/2; norm_num
      · show (0 : ℝ) < 5 - 1/2; norm_num
      · show (0 : ℝ) < 6 - 1/2; norm_num
      · show (0 : ℝ) < 5 - 1/2; norm_num)
    (by
      intro i h
      fin_cases i
      · show (1/2 : ℝ) = 0 + 1/2; norm_num
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · show (61/2 : ℝ) = 30 + 1/2; norm_num)
    (by
      intro i h
      fin_cases i <;> exact absurd h (by decide))
    (by
      intro i h
      fin_cases i
      · exact absurd h (by decide)
      · exact ⟨show (8 : ℝ) < 10 - 1/2 by norm_num, show (0 : ℝ) < 5 - 1 by norm_num⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide))
    (by
      intro i h
      fin_cases i <;> exact absurd h (by decide))
    (by
      intro i h
      fin_cases i
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact ⟨show (1/2 : ℝ) ≤ 1 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
          show (16 : ℝ) + 1 < 20 - 1/2 by norm_num, show (3 : ℝ) < 6 - 1/2 by norm_num,
          show (0 : ℝ) < 3 - 2 by norm_num⟩
      · exact absurd h (by decide))
    (by
      intro i j hlab
      rw [Set.disjoint_left]
      intro p hp hq
      have := sep i j (fun e => hlab (e ▸ rfl)) p (Or.inl hp) p (Or.inl hq)
      rw [dist_self] at this
      linarith)
    (by
      intro i j hij
      rw [Set.disjoint_left]
      intro p hp hq
      have := sep i j hij p (Or.inl hp) p (Or.inr hq)
      rw [dist_self] at this
      linarith)
    (fun _ j => j.elim0) (fun j => j.elim0)
    (fun e _ i hie p hp q hq => sep e i (Ne.symm hie) p hp q hq)
    (fun _ _ j => j.elim0)
    (by
      intro e _ p hp
      have h := mem_rect.1 (hbb e hp)
      have := hcast e
      exact ⟨by linarith, by linarith, by linarith⟩)
    (by norm_num)
    (by
      intro i p hp
      have h := mem_rect.1 (hbb i (Or.inl hp))
      have := hcast i
      exact mem_rect.2 ⟨by linarith, by linarith, by linarith, by linarith⟩)
  exact ⟨C, h5, h3 0 ⟨0, rfl⟩, h3 1 ⟨1, rfl⟩⟩

/- -/

/-- One staircase step: the arm `[min x x' - w, max x x' + w] × [h - w, h + w]` and the column
`[x' - w, x' + w] × [B, h + w]` over the new abscissa, down to height `B`. -/
def stairArm (x x' w h B : ℝ) : Set (ℝ × ℝ) :=
  rect (min x x' - w) (max x x' + w) (h - w) (h + w) ∪ rect (x' - w) (x' + w) B (h + w)

/-- Arch step for a staircase step to the right (`x ≤ x'`). -/
def archStepR (A : Set (ℝ × ℝ)) (x x' w h Yo κ Yo' s s' : ℝ) : Set (ℝ × ℝ) :=
  A ∪ rect (x - w - s') (x - w - s) (h - w - s') (Yo + κ) ∪
    rect (x - w - s') (x' - w - s) (h - w - s') (h - w - s) ∪
    rect (x' - w - s') (x' - w - s) Yo' (h - w - s) ∪
    rect (x + w + s) (x + w + s') (h + w + s) (Yo + κ) ∪
    rect (x + w + s) (x' + w + s') (h + w + s) (h + w + s') ∪
    rect (x' + w + s) (x' + w + s') Yo' (h + w + s')

/-- Arch step for a staircase step to the left (`x' ≤ x`). -/
def archStepL (A : Set (ℝ × ℝ)) (x x' w h Yo κ Yo' s s' : ℝ) : Set (ℝ × ℝ) :=
  A ∪ rect (x + w + s) (x + w + s') (h - w - s') (Yo + κ) ∪
    rect (x' + w + s) (x + w + s') (h - w - s') (h - w - s) ∪
    rect (x' + w + s) (x' + w + s') Yo' (h - w - s) ∪
    rect (x - w - s') (x - w - s) (h + w + s) (Yo + κ) ∪
    rect (x' - w - s') (x - w - s) (h + w + s) (h + w + s') ∪
    rect (x' - w - s') (x' - w - s) Yo' (h + w + s')

section Stair

variable {Ld Ob G A K : Set (ℝ × ℝ)} {x x' w h B Yo κ κT Yo' κ' s s' : ℝ}

lemma TermKit.mono (hT : TermKit Ld Ob G x w Yo κT) (hκ : κ ≤ κT) :
    TermKit Ld Ob G x w Yo κ :=
  ⟨hT.ru, hT.fat, (rect_sub le_rfl le_rfl le_rfl (by linarith)).trans hT.stub,
    fun p hp => ⟨(hT.base p hp).1, fun h => (hT.base p hp).2 (by linarith)⟩,
    hT.own, hT.gate, fun p hp => by linarith [hT.obY p hp]⟩

lemma ArchKit.mono (hA : ArchKit A K x w Yo κT s s') (hκ : κ ≤ κT) :
    ArchKit A K x w Yo κ s s' :=
  ⟨hA.ru, hA.fat, (rect_sub le_rfl le_rfl le_rfl (by linarith)).trans hA.footL,
    (rect_sub le_rfl le_rfl le_rfl (by linarith)).trans hA.footR,
    fun p hp => ⟨(hA.base p hp).1, fun h => (hA.base p hp).2 (by linarith)⟩, hA.near, hA.far⟩

lemma TermKit.kbase (hT : TermKit Ld Ob G x w h κT) (hκT : 0 ≤ κT) :
    ∀ q ∈ Ld ∪ Ob, h ≤ q.2 ∧ (q.2 ≤ h + κT → x - w ≤ q.1 ∧ q.1 ≤ x + w) := by
  rintro q (hq | hq)
  · exact hT.base q hq
  · have := hT.obY q hq
    exact ⟨by linarith, fun h' => by exfalso; linarith⟩

/-- An arch is far from every point that is low, or in the column under its feet. -/
lemma ArchKit.far_low (hA : ArchKit A K x w Yo κ s s')
    (hstub : rect (x - w) (x + w) Yo (Yo + κ) ⊆ K) (hsκ : s ≤ κ) :
    ∀ p ∈ A, ∀ q : ℝ × ℝ, (x - w ≤ q.1 ∧ q.1 ≤ x + w ∧ q.2 ≤ Yo + κ) ∨ q.2 + s ≤ Yo →
      s ≤ dist p q := by
  intro p hp q hq
  obtain ⟨hb1, hb2⟩ := hA.base p hp
  rcases hq with ⟨q1, q2, q3⟩ | hq
  · by_cases hqY : Yo ≤ q.2
    · exact hA.far p hp q (hstub (mem_rect.2 ⟨q1, q2, hqY, q3⟩))
    · push_neg at hqY
      by_cases hpY : p.2 ≤ Yo + κ
      · rcases hb2 hpY with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact le_trans (le_abs.2 (Or.inr (by linarith))) (abs_fst_le_dist p q)
        · exact le_trans (le_abs.2 (Or.inl (by linarith))) (abs_fst_le_dist p q)
      · push_neg at hpY
        exact le_trans (le_abs.2 (Or.inl (by linarith))) (abs_snd_le_dist p q)
  · exact le_trans (le_abs.2 (Or.inl (by linarith))) (abs_snd_le_dist p q)

/-- A point beside a column (or below it) is far from a set that, up to height `h + κT`, lies in
that column. -/
lemma far_col (hK : ∀ q ∈ K, h ≤ q.2 ∧ (q.2 ≤ h + κT → x - w ≤ q.1 ∧ q.1 ≤ x + w))
    (p : ℝ × ℝ) (hp1 : p.2 + s ≤ h + κT)
    (hp2 : p.1 + s ≤ x - w ∨ x + w + s ≤ p.1 ∨ p.2 + s ≤ h) :
    ∀ q ∈ K, s ≤ dist p q := by
  intro q hq
  obtain ⟨k1, k2⟩ := hK q hq
  by_cases hqT : q.2 ≤ h + κT
  · obtain ⟨a1, a2⟩ := k2 hqT
    rcases hp2 with e | e | e
    · exact le_trans (le_abs.2 (Or.inr (by linarith))) (abs_fst_le_dist p q)
    · exact le_trans (le_abs.2 (Or.inl (by linarith))) (abs_fst_le_dist p q)
    · exact le_trans (le_abs.2 (Or.inr (by linarith))) (abs_snd_le_dist p q)
  · push_neg at hqT
    exact le_trans (le_abs.2 (Or.inr (by linarith))) (abs_snd_le_dist p q)

/-- Adding a staircase step to a terminal: the new slot is `x'`, the new bus line `B`. -/
lemma termKit_step (hT : TermKit Ld Ob G x w h κT) (hw : 0 < w) (hwT : w ≤ κT)
    (hκ' : 0 < κ') (hB' : B + κ' < h - w) :
    TermKit (Ld ∪ stairArm x x' w h B) Ob G x' w B κ' := by
  unfold stairArm
  have m1 : min x x' ≤ x := min_le_left _ _
  have m2 : min x x' ≤ x' := min_le_right _ _
  have m3 : x ≤ max x x' := le_max_left _ _
  have m4 : x' ≤ max x x' := le_max_right _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hT.ru.union ((isRectUnion_rect (by linarith) (by linarith)).union
      (isRectUnion_rect (by linarith) (by linarith)))
  · have f1 := hT.fat.union (fat_rect (a := min x x' - w) (b := max x x' + w) (c := h - w)
      (d := h + w) (by linarith) (by linarith))
      ⟨(x, h + w / 2), interior_mono hT.stub (by rect_int), by rect_int⟩
    have f2 := f1.union (fat_rect (a := x' - w) (b := x' + w) (c := B) (d := h + w)
      (by linarith) (by linarith))
      ⟨(x', h), interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
    rwa [Set.union_assoc] at f2
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inr (Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩))
  · intro p hp
    rcases hp with hp | hp | hp
    · have := (hT.base p hp).1
      exact ⟨by linarith, fun h' => by exfalso; linarith⟩
    · rw [mem_rect] at hp
      exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · rw [mem_rect] at hp
      exact ⟨hp.2.2.1, fun _ => ⟨hp.1, hp.2.1⟩⟩
  · rintro p ⟨hp, ho⟩
    rcases hp with hp | hp | hp
    · exact hT.own ⟨hp, ho⟩
    · rw [mem_rect] at hp
      have := hT.obY p ho
      exfalso
      linarith [hp.2.2.2]
    · rw [mem_rect] at hp
      have := hT.obY p ho
      exfalso
      linarith [hp.2.2.2]
  · exact hT.gate.trans Set.subset_union_left
  · intro p hp
    have := hT.obY p hp
    linarith

/-- Arch around box plus staircase after a step to the right. -/
lemma archKit_stepR (hT : TermKit Ld Ob G x w h κT) (hA : ArchKit A (Ld ∪ Ob) x w Yo κ s s')
    (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hsκ : s ≤ κ) (hκ : 0 < κ) (hxx : x ≤ x')
    (hYo : h + w + s' + s ≤ Yo) (hYT : Yo + κ ≤ h + κT) (hBY : B ≤ Yo') (hκ' : 0 ≤ κ')
    (hY' : Yo' + κ' + s' < h - w) :
    ArchKit (archStepR A x x' w h Yo κ Yo' s s') ((Ld ∪ stairArm x x' w h B) ∪ Ob)
      x' w Yo' κ' s s' := by
  have hmin : min x x' = x := min_eq_left hxx
  have hmax : max x x' = x' := max_eq_right hxx
  unfold stairArm archStepR
  rw [hmin, hmax]
  have hκT : 0 ≤ κT := by linarith
  have hK := hT.kbase hκT
  have hstub : rect (x - w) (x + w) Yo (Yo + κ) ⊆ Ld ∪ Ob := fun p hp =>
    Or.inl (hT.stub (rect_sub le_rfl le_rfl (by linarith) hYT hp))
  have hlow := hA.far_low hstub hsκ
  have colK : rect (x - w) (x + w) (h - w) (Yo + κ) ⊆ (Ld ∪ (rect (x - w) (x' + w) (h - w)
      (h + w) ∪ rect (x' - w) (x' + w) B (h + w))) ∪ Ob := by
    intro p hp
    rw [mem_rect] at hp
    by_cases hph : h ≤ p.2
    · exact Or.inl (Or.inl (hT.stub (mem_rect.2 ⟨hp.1, hp.2.1, hph, by linarith [hp.2.2.2]⟩)))
    · push_neg at hph
      exact Or.inl (Or.inr (Or.inl (mem_rect.2 ⟨hp.1, by linarith [hp.2.1], hp.2.2.1,
        by linarith⟩)))
  have hs' : 0 ≤ s' := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((((hA.ru.union ?_).union ?_).union ?_).union ?_).union ?_).union ?_ <;>
      exact isRectUnion_rect (by linarith) (by linarith)
  · have f1 := hA.fat.union (fat_rect (a := x - w - s') (b := x - w - s) (c := h - w - s')
      (d := Yo + κ) (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, Yo + κ / 2), interior_mono hA.footL (by rect_int), by rect_int⟩
    have f2 := f1.union (fat_rect (a := x - w - s') (b := x' - w - s) (c := h - w - s')
      (d := h - w - s) (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, h - w - (s + s') / 2),
        interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
    have f3 := f2.union (fat_rect (a := x' - w - s') (b := x' - w - s) (c := Yo')
      (d := h - w - s) (by linarith) (by linarith))
      ⟨(x' - w - (s + s') / 2, h - w - (s + s') / 2),
        interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
    have f4 := f3.union (fat_rect (a := x + w + s) (b := x + w + s') (c := h + w + s)
      (d := Yo + κ) (by linarith) (by linarith))
      ⟨(x + w + (s + s') / 2, Yo + κ / 2),
        interior_mono (fun p hp => Or.inl (Or.inl (Or.inl hp)))
          (interior_mono hA.footR (by rect_int)), by rect_int⟩
    have f5 := f4.union (fat_rect (a := x + w + s) (b := x' + w + s') (c := h + w + s)
      (d := h + w + s') (by linarith) (by linarith))
      ⟨(x + w + (s + s') / 2, h + w + (s + s') / 2),
        interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
    exact f5.union (fat_rect (a := x' + w + s) (b := x' + w + s') (c := Yo')
      (d := h + w + s') (by linarith) (by linarith))
      ⟨(x' + w + (s + s') / 2, h + w + (s + s') / 2),
        interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inl (Or.inl (Or.inl (Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1,
      by linarith [hp.2.2.2]⟩))))
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
  · intro p hp
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
    · have := (hA.base p hp).1
      exact ⟨by linarith, fun h' => by exfalso; linarith⟩
    all_goals rw [mem_rect] at hp
    · exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨hp.2.2.1, fun _ => Or.inl ⟨hp.1, hp.2.1⟩⟩
    · exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨hp.2.2.1, fun _ => Or.inr ⟨hp.1, hp.2.1⟩⟩
  · intro p hp
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
    · obtain ⟨q, hq, hd⟩ := hA.near p hp
      refine ⟨q, ?_, hd⟩
      rcases hq with hq | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inr hq
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x - w) (b' := x + w) (c' := h - w) (d' := Yo + κ)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, colK hq, hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x - w) (b' := x' + w) (c' := h - w) (d' := h + w)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, Or.inl (Or.inr (Or.inl hq)), hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x' - w) (b' := x' + w) (c' := B) (d' := h + w)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, Or.inl (Or.inr (Or.inr hq)), hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x - w) (b' := x + w) (c' := h - w) (d' := Yo + κ)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, colK hq, hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x - w) (b' := x' + w) (c' := h - w) (d' := h + w)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, Or.inl (Or.inr (Or.inl hq)), hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x' - w) (b' := x' + w) (c' := B) (d' := h + w)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, Or.inl (Or.inr (Or.inr hq)), hd⟩
  · intro p hp q hq
    have hq' : q ∈ Ld ∪ Ob ∨ q ∈ rect (x - w) (x' + w) (h - w) (h + w) ∨
        q ∈ rect (x' - w) (x' + w) B (h + w) := by
      rcases hq with (hq | hq | hq) | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr hq)
      · exact Or.inl (Or.inr hq)
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
    · rcases hq' with hq | hq | hq
      · exact hA.far p hp q hq
      · rw [mem_rect] at hq
        exact hlow p hp q (Or.inr (by linarith [hq.2.2.2]))
      · rw [mem_rect] at hq
        exact hlow p hp q (Or.inr (by linarith [hq.2.2.2]))
    all_goals
      have hp' := mem_rect.1 hp
      rcases hq' with hq | hq | hq
    -- L1
    · by_cases hpY : p.2 < Yo
      · exact far_col hK p (by linarith) (Or.inl (by linarith)) q hq
      · push_neg at hpY
        exact hA.far p (hA.footL (mem_rect.2 ⟨hp'.1, hp'.2.1, hpY, hp'.2.2.2⟩)) q hq
    · exact rect_far (Or.inl (by linarith)) p hp q hq
    · exact rect_far (Or.inl (by linarith)) p hp q hq
    -- L2
    · exact far_col hK p (by linarith) (Or.inr (Or.inr (by linarith))) q hq
    · exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p hp q hq
    · exact rect_far (Or.inl (by linarith)) p hp q hq
    -- L3
    · exact far_col hK p (by linarith) (Or.inr (Or.inr (by linarith))) q hq
    · exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p hp q hq
    · exact rect_far (Or.inl (by linarith)) p hp q hq
    
    · by_cases hpY : p.2 < Yo
      · exact far_col hK p (by linarith) (Or.inr (Or.inl (by linarith))) q hq
      · push_neg at hpY
        exact hA.far p (hA.footR (mem_rect.2 ⟨hp'.1, hp'.2.1, hpY, hp'.2.2.2⟩)) q hq
    · exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p hp q hq
    · exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p hp q hq
    
    · exact far_col hK p (by linarith) (Or.inr (Or.inl (by linarith))) q hq
    · exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p hp q hq
    · exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p hp q hq
    
    · exact far_col hK p (by linarith) (Or.inr (Or.inl (by linarith))) q hq
    · exact rect_far (Or.inr (Or.inl (by linarith))) p hp q hq
    · exact rect_far (Or.inr (Or.inl (by linarith))) p hp q hq

/-- Arch around box plus staircase after a step to the left. -/
lemma archKit_stepL (hT : TermKit Ld Ob G x w h κT) (hA : ArchKit A (Ld ∪ Ob) x w Yo κ s s')
    (hw : 0 < w) (hs : 0 < s) (hss : s < s') (hsκ : s ≤ κ) (hκ : 0 < κ) (hxx : x' ≤ x)
    (hYo : h + w + s' + s ≤ Yo) (hYT : Yo + κ ≤ h + κT) (hBY : B ≤ Yo') (hκ' : 0 ≤ κ')
    (hY' : Yo' + κ' + s' < h - w) :
    ArchKit (archStepL A x x' w h Yo κ Yo' s s') ((Ld ∪ stairArm x x' w h B) ∪ Ob)
      x' w Yo' κ' s s' := by
  have hmin : min x x' = x' := min_eq_right hxx
  have hmax : max x x' = x := max_eq_left hxx
  unfold stairArm archStepL
  rw [hmin, hmax]
  have hκT : 0 ≤ κT := by linarith
  have hK := hT.kbase hκT
  have hstub : rect (x - w) (x + w) Yo (Yo + κ) ⊆ Ld ∪ Ob := fun p hp =>
    Or.inl (hT.stub (rect_sub le_rfl le_rfl (by linarith) hYT hp))
  have hlow := hA.far_low hstub hsκ
  have colK : rect (x - w) (x + w) (h - w) (Yo + κ) ⊆ (Ld ∪ (rect (x' - w) (x + w) (h - w)
      (h + w) ∪ rect (x' - w) (x' + w) B (h + w))) ∪ Ob := by
    intro p hp
    rw [mem_rect] at hp
    by_cases hph : h ≤ p.2
    · exact Or.inl (Or.inl (hT.stub (mem_rect.2 ⟨hp.1, hp.2.1, hph, by linarith [hp.2.2.2]⟩)))
    · push_neg at hph
      exact Or.inl (Or.inr (Or.inl (mem_rect.2 ⟨by linarith [hp.1], hp.2.1, hp.2.2.1,
        by linarith⟩)))
  have hs' : 0 ≤ s' := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((((hA.ru.union ?_).union ?_).union ?_).union ?_).union ?_).union ?_ <;>
      exact isRectUnion_rect (by linarith) (by linarith)
  · have f1 := hA.fat.union (fat_rect (a := x + w + s) (b := x + w + s') (c := h - w - s')
      (d := Yo + κ) (by linarith) (by linarith))
      ⟨(x + w + (s + s') / 2, Yo + κ / 2), interior_mono hA.footR (by rect_int), by rect_int⟩
    have f2 := f1.union (fat_rect (a := x' + w + s) (b := x + w + s') (c := h - w - s')
      (d := h - w - s) (by linarith) (by linarith))
      ⟨(x + w + (s + s') / 2, h - w - (s + s') / 2),
        interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
    have f3 := f2.union (fat_rect (a := x' + w + s) (b := x' + w + s') (c := Yo')
      (d := h - w - s) (by linarith) (by linarith))
      ⟨(x' + w + (s + s') / 2, h - w - (s + s') / 2),
        interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
    have f4 := f3.union (fat_rect (a := x - w - s') (b := x - w - s) (c := h + w + s)
      (d := Yo + κ) (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, Yo + κ / 2),
        interior_mono (fun p hp => Or.inl (Or.inl (Or.inl hp)))
          (interior_mono hA.footL (by rect_int)), by rect_int⟩
    have f5 := f4.union (fat_rect (a := x' - w - s') (b := x - w - s) (c := h + w + s)
      (d := h + w + s') (by linarith) (by linarith))
      ⟨(x - w - (s + s') / 2, h + w + (s + s') / 2),
        interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
    exact f5.union (fat_rect (a := x' - w - s') (b := x' - w - s) (c := Yo')
      (d := h + w + s') (by linarith) (by linarith))
      ⟨(x' - w - (s + s') / 2, h + w + (s + s') / 2),
        interior_mono Set.subset_union_right (by rect_int), by rect_int⟩
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, by linarith [hp.2.2.2]⟩)
  · intro p hp
    rw [mem_rect] at hp
    exact Or.inl (Or.inl (Or.inl (Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1,
      by linarith [hp.2.2.2]⟩))))
  · intro p hp
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
    · have := (hA.base p hp).1
      exact ⟨by linarith, fun h' => by exfalso; linarith⟩
    all_goals rw [mem_rect] at hp
    · exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨hp.2.2.1, fun _ => Or.inr ⟨hp.1, hp.2.1⟩⟩
    · exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨by linarith [hp.2.2.1], fun h' => by exfalso; linarith [hp.2.2.1]⟩
    · exact ⟨hp.2.2.1, fun _ => Or.inl ⟨hp.1, hp.2.1⟩⟩
  · intro p hp
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
    · obtain ⟨q, hq, hd⟩ := hA.near p hp
      refine ⟨q, ?_, hd⟩
      rcases hq with hq | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inr hq
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x - w) (b' := x + w) (c' := h - w) (d' := Yo + κ)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, colK hq, hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x' - w) (b' := x + w) (c' := h - w) (d' := h + w)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, Or.inl (Or.inr (Or.inl hq)), hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x' - w) (b' := x' + w) (c' := B) (d' := h + w)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, Or.inl (Or.inr (Or.inr hq)), hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x - w) (b' := x + w) (c' := h - w) (d' := Yo + κ)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, colK hq, hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x' - w) (b' := x + w) (c' := h - w) (d' := h + w)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, Or.inl (Or.inr (Or.inl hq)), hd⟩
    · obtain ⟨q, hq, hd⟩ := rect_near (a' := x' - w) (b' := x' + w) (c' := B) (d' := h + w)
        hs' (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) p hp
      exact ⟨q, Or.inl (Or.inr (Or.inr hq)), hd⟩
  · intro p hp q hq
    have hq' : q ∈ Ld ∪ Ob ∨ q ∈ rect (x' - w) (x + w) (h - w) (h + w) ∨
        q ∈ rect (x' - w) (x' + w) B (h + w) := by
      rcases hq with (hq | hq | hq) | hq
      · exact Or.inl (Or.inl hq)
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr hq)
      · exact Or.inl (Or.inr hq)
    rcases hp with (((((hp | hp) | hp) | hp) | hp) | hp) | hp
    · rcases hq' with hq | hq | hq
      · exact hA.far p hp q hq
      · rw [mem_rect] at hq
        exact hlow p hp q (Or.inr (by linarith [hq.2.2.2]))
      · rw [mem_rect] at hq
        exact hlow p hp q (Or.inr (by linarith [hq.2.2.2]))
    all_goals
      have hp' := mem_rect.1 hp
      rcases hq' with hq | hq | hq
    
    · by_cases hpY : p.2 < Yo
      · exact far_col hK p (by linarith) (Or.inr (Or.inl (by linarith))) q hq
      · push_neg at hpY
        exact hA.far p (hA.footR (mem_rect.2 ⟨hp'.1, hp'.2.1, hpY, hp'.2.2.2⟩)) q hq
    · exact rect_far (Or.inr (Or.inl (by linarith))) p hp q hq
    · exact rect_far (Or.inr (Or.inl (by linarith))) p hp q hq
    
    · exact far_col hK p (by linarith) (Or.inr (Or.inr (by linarith))) q hq
    · exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p hp q hq
    · exact rect_far (Or.inr (Or.inl (by linarith))) p hp q hq
    
    · exact far_col hK p (by linarith) (Or.inr (Or.inr (by linarith))) q hq
    · exact rect_far (Or.inr (Or.inr (Or.inl (by linarith)))) p hp q hq
    · exact rect_far (Or.inr (Or.inl (by linarith))) p hp q hq
    -- L1
    · by_cases hpY : p.2 < Yo
      · exact far_col hK p (by linarith) (Or.inl (by linarith)) q hq
      · push_neg at hpY
        exact hA.far p (hA.footL (mem_rect.2 ⟨hp'.1, hp'.2.1, hpY, hp'.2.2.2⟩)) q hq
    · exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p hp q hq
    · exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p hp q hq
    -- L2
    · exact far_col hK p (by linarith) (Or.inl (by linarith)) q hq
    · exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p hp q hq
    · exact rect_far (Or.inr (Or.inr (Or.inr (by linarith)))) p hp q hq
    -- L3
    · exact far_col hK p (by linarith) (Or.inl (by linarith)) q hq
    · exact rect_far (Or.inl (by linarith)) p hp q hq
    · exact rect_far (Or.inl (by linarith)) p hp q hq

end Stair

/-! ### Staircases as lists of steps -/

/-- Height where the current column ends: the next arm, or the bus line `Y`. -/
def nextH (Y : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => Y
  | (h, _) :: _ => h

/-- The staircase below the column over `xp`: each step `(h, x')` is an arm at height `h` to the
abscissa `x'`, followed by the column over `x'` down to the next arm (or to the bus line). -/
def stairTail (w Y : ℝ) : ℝ → List (ℝ × ℝ) → Set (ℝ × ℝ)
  | _, [] => ∅
  | xp, (h, x') :: rest => stairArm xp x' w h (nextH Y rest) ∪ stairTail w Y x' rest

/-- Bus slot at the end of a staircase. -/
def stairEnd : ℝ → List (ℝ × ℝ) → ℝ
  | xp, [] => xp
  | _, (_, x') :: rest => stairEnd x' rest

/-- Every column of the staircase is longer than `2w`: the next arm (or the bus line) is more than
`2w` below the arm above it. -/
def StairOK (w Y : ℝ) : List (ℝ × ℝ) → Prop
  | [] => True
  | (h, _) :: rest => nextH Y rest + w < h - w ∧ StairOK w Y rest

/-- The line on which the terminal shape stands: the bus line `Y`, or the top of the first arm. -/
def topLine (w Y : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => Y
  | (h, _) :: _ => h + w

/-- **Kits for a staircase**, by induction on the steps.  Input: a terminal kit on the line
`nextH Y st` (the column ends there) and, under `P`, arches with feet on an auxiliary line `Yo`
above the first arm.  Output: kits for the whole staircase on the bus line `Y`. -/
lemma stair_kits (w Y : ℝ) (hw : 0 < w) (P : Prop) :
    ∀ (st : List (ℝ × ℝ)) (xp : ℝ) (Ld Ob G : Set (ℝ × ℝ)) (A : ℝ → ℝ → Set (ℝ × ℝ))
      (κT Yo κ ρ : ℝ), StairOK w Y st → 0 < κ → 0 < ρ → ρ ≤ κ →
      TermKit Ld Ob G xp w (nextH Y st) κT →
      (st = [] → Yo = Y ∧ κ ≤ κT) →
      (∀ h x' rest, st = (h, x') :: rest → h + w + 2 * ρ ≤ Yo ∧ Yo + κ ≤ h + κT) →
      (P → ∀ s s', 0 < s → s < s' → s' ≤ ρ → ArchKit (A s s') (Ld ∪ Ob) xp w Yo κ s s') →
      ∃ κf ρf : ℝ, 0 < κf ∧ 0 < ρf ∧ ∃ Af : ℝ → ℝ → Set (ℝ × ℝ),
        TermKit (Ld ∪ stairTail w Y xp st) Ob G (stairEnd xp st) w Y κf ∧
        (P → ∀ s s', 0 < s → s < s' → s' ≤ ρf →
          ArchKit (Af s s') ((Ld ∪ stairTail w Y xp st) ∪ Ob) (stairEnd xp st) w Y κf s s') := by
  intro st
  induction st with
  | nil =>
    intro xp Ld Ob G A κT Yo κ ρ _ hκ hρ _ hT h0 _ hA
    obtain ⟨hYo, hκT⟩ := h0 rfl
    subst hYo
    have e1 : Ld ∪ stairTail w Yo xp [] = Ld := Set.union_empty Ld
    have e2 : stairEnd xp [] = xp := rfl
    refine ⟨κ, ρ, hκ, hρ, A, ?_, ?_⟩
    · rw [e1, e2]
      exact hT.mono hκT
    · rw [e1, e2]
      exact hA
  | cons hd rest ih =>
    obtain ⟨h, x'⟩ := hd
    intro xp Ld Ob G A κT Yo κ ρ hok hκ hρ hρκ hT _ h1 hA
    have hok2 : nextH Y rest + w < h - w ∧ StairOK w Y rest := hok
    obtain ⟨hB, hok'⟩ := hok2
    have hT1 : TermKit Ld Ob G xp w h κT := hT
    obtain ⟨hYo, hYT⟩ := h1 h x' rest rfl
    obtain ⟨g, hg0, hgdef⟩ : ∃ g : ℝ, 0 < g ∧ g = (h - w) - (nextH Y rest + w) :=
      ⟨_, by linarith, rfl⟩
    obtain ⟨ρ', hρ'0, hρ'1, hρ'2⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ρ' ≤ g / 8 :=
      ⟨min ρ (g / 8), lt_min hρ (by linarith), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨Yo', hBY, hYtop, hc0, hc1⟩ : ∃ Yo' : ℝ, nextH Y rest ≤ Yo' ∧
        Yo' ≤ nextH Y rest + w + 2 * ρ' ∧ (rest = [] → Yo' = Y) ∧
        (∀ h2 x2 rest2, rest = (h2, x2) :: rest2 → h2 + w + 2 * ρ' ≤ Yo') := by
      rcases rest with _ | ⟨⟨h2, x2⟩, rest2⟩
      · refine ⟨Y, le_refl _, ?_, fun _ => rfl, ?_⟩
        · show Y ≤ Y + w + 2 * ρ'
          linarith
        · intro h2 x2 rest2 e
          exact absurd e.symm (List.cons_ne_nil _ _)
      · refine ⟨h2 + w + 2 * ρ', ?_, ?_, ?_, ?_⟩
        · show h2 ≤ h2 + w + 2 * ρ'
          linarith
        · show h2 + w + 2 * ρ' ≤ h2 + w + 2 * ρ'
          exact le_refl _
        · intro e
          exact absurd e (List.cons_ne_nil _ _)
        · intro h3 x3 rest3 e
          simp only [List.cons.injEq, Prod.mk.injEq] at e
          obtain ⟨⟨rfl, -⟩, -⟩ := e
          exact le_refl _
    have hT' : TermKit (Ld ∪ stairArm xp x' w h (nextH Y rest)) Ob G x' w (nextH Y rest)
        (w + g / 2) :=
      termKit_step hT1 hw (by linarith) (by linarith) (by linarith)
    have hA' : P → ∀ s s', 0 < s → s < s' → s' ≤ ρ' →
        ArchKit (if xp ≤ x' then archStepR (A s s') xp x' w h Yo κ Yo' s s'
          else archStepL (A s s') xp x' w h Yo κ Yo' s s')
          ((Ld ∪ stairArm xp x' w h (nextH Y rest)) ∪ Ob) x' w Yo' (g / 8) s s' := by
      intro hP s s' hs hss hs'
      have hAk := hA hP s s' hs hss (by linarith)
      by_cases hx : xp ≤ x'
      · rw [if_pos hx]
        exact archKit_stepR hT1 hAk hw hs hss (by linarith) hκ hx (by linarith) hYT hBY
          (by linarith) (by linarith)
      · rw [if_neg hx]
        exact archKit_stepL hT1 hAk hw hs hss (by linarith) hκ (not_le.1 hx).le (by linarith)
          hYT hBY (by linarith) (by linarith)
    obtain ⟨κf, ρf, hκf, hρf, Af, hTf, hAf⟩ := ih x' (Ld ∪ stairArm xp x' w h (nextH Y rest)) Ob G
      (fun s s' => if xp ≤ x' then archStepR (A s s') xp x' w h Yo κ Yo' s s'
        else archStepL (A s s') xp x' w h Yo κ Yo' s s')
      (w + g / 2) Yo' (g / 8) ρ' hok' (by linarith) hρ'0 (by linarith) hT'
      (fun e => ⟨hc0 e, by linarith⟩)
      (fun h2 x2 rest2 e => by
        refine ⟨hc1 h2 x2 rest2 e, ?_⟩
        have e' : nextH Y rest = h2 := by rw [e]; rfl
        linarith)
      hA'
    have e1 : Ld ∪ stairTail w Y xp ((h, x') :: rest) =
        (Ld ∪ stairArm xp x' w h (nextH Y rest)) ∪ stairTail w Y x' rest := by
      show Ld ∪ (stairArm xp x' w h (nextH Y rest) ∪ stairTail w Y x' rest) = _
      rw [Set.union_assoc]
    have e2 : stairEnd xp ((h, x') :: rest) = stairEnd x' rest := rfl
    refine ⟨κf, ρf, hκf, hρf, Af, ?_, ?_⟩
    · rw [e1, e2]
      exact hTf
    · rw [e1, e2]
      exact hAf

/-! ### Base kits for the terminal shapes on a lower or higher line -/

lemma union_low {S : Set (ℝ × ℝ)} {a b B Yo e : ℝ} :
    rect a b B e ∪ S ⊆ (rect a b Yo e ∪ S) ∪ rect a b B Yo := by
  rintro p (hp | hp)
  · rw [mem_rect] at hp
    by_cases h : Yo ≤ p.2
    · exact Or.inl (Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, h, hp.2.2.2⟩))
    · push_neg at h
      exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, h.le⟩)
  · exact Or.inl (Or.inr hp)

lemma union_low3 {S T : Set (ℝ × ℝ)} {a b B Yo e : ℝ} :
    rect a b B e ∪ S ∪ T ⊆ (rect a b Yo e ∪ S ∪ T) ∪ rect a b B Yo := by
  rintro p ((hp | hp) | hp)
  · rw [mem_rect] at hp
    by_cases h : Yo ≤ p.2
    · exact Or.inl (Or.inl (Or.inl (mem_rect.2 ⟨hp.1, hp.2.1, h, hp.2.2.2⟩)))
    · push_neg at h
      exact Or.inr (mem_rect.2 ⟨hp.1, hp.2.1, hp.2.2.1, h.le⟩)
  · exact Or.inl (Or.inl (Or.inr hp))
  · exact Or.inl (Or.inr hp)

section Base

variable {n : ℕ} {d : Fin n → GateDir} {fin : Fin n → Prop} {x u v c r len : Fin n → ℝ}
  {w B Yo : ℝ} {i : Fin n}

lemma lead4_mono (hBY : B ≤ Yo) : lead4 d x u v c w Yo i ⊆ lead4 d x u v c w B i := by
  have key : rect (x i - w) (x i + w) Yo (v i + w) ⊆ rect (x i - w) (x i + w) B (v i + w) :=
    rect_sub le_rfl le_rfl hBY le_rfl
  rcases hd : d i with _ | _ | _ | _ | _ <;> simp only [lead4, hd, leadA, leadR, leadUR, leadUL]
  · exact Set.union_subset_union key subset_rfl
  · exact Set.union_subset_union key subset_rfl
  · exact Set.union_subset_union key subset_rfl
  · exact Set.union_subset_union (Set.union_subset_union key subset_rfl) subset_rfl
  · exact Set.union_subset_union (Set.union_subset_union key subset_rfl) subset_rfl

lemma lead4_low :
    lead4 d x u v c w B i ⊆ lead4 d x u v c w Yo i ∪ rect (x i - w) (x i + w) B Yo := by
  rcases hd : d i with _ | _ | _ | _ | _ <;> simp only [lead4, hd, leadA, leadR, leadUR, leadUL]
  · exact union_low
  · exact union_low
  · exact union_low
  · exact union_low3
  · exact union_low3

end Base

/-- Moving the column bottom of a kit down: the arch on the line `Yo` stays an arch around the
longer column. -/
lemma ArchKit.lower {A Ld Ld' Ob G : Set (ℝ × ℝ)} {x w Yo κ s s' B : ℝ}
    (hA : ArchKit A (Ld ∪ Ob) x w Yo κ s s') (hT : TermKit Ld Ob G x w Yo κ) (hsκ : s ≤ κ)
    (hκ : 0 ≤ κ) (h1 : Ld' ⊆ Ld ∪ rect (x - w) (x + w) B Yo) (h2 : Ld ⊆ Ld') :
    ArchKit A (Ld' ∪ Ob) x w Yo κ s s' := by
  have hlow := hA.far_low (fun p hp => Or.inl (hT.stub hp)) hsκ
  refine ⟨hA.ru, hA.fat, hA.footL, hA.footR, hA.base, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hd⟩ := hA.near p hp
    exact ⟨q, Set.union_subset_union h2 subset_rfl hq, hd⟩
  · intro p hp q hq
    rcases hq with hq | hq
    · rcases h1 hq with hq | hq
      · exact hA.far p hp q (Or.inl hq)
      · rw [mem_rect] at hq
        exact hlow p hp q (Or.inl ⟨hq.1, hq.2.1, by linarith [hq.2.2.2]⟩)
    · exact hA.far p hp q (Or.inr hq)

/-- Kits of one terminal shape (`lead4`, `ob4`, `gate4`, `arch4`) with the column ending on any
line `B` and the arch feet on any line `Yo`, given strict shape inequalities on a line `T`. -/
lemma kit4_base {n : ℕ} (d : Fin n → GateDir) (fin : Fin n → Prop) (x u v c r len : Fin n → ℝ)
    (w T : ℝ) (i : Fin n) (hw : 0 < w)
    (hv : T < v i - w)
    (hdown : d i = .down → u i = x i + w)
    (hleft : d i = .left → x i + w < u i ∧ T < v i - r i)
    (hright : d i = .right → u i < x i - w ∧ T < v i - r i)
    (hupL : d i = .upL → w ≤ r i ∧ 0 ≤ len i ∧ x i + w < u i - r i ∧ c i < v i - w ∧
      T < c i - len i)
    (hupR : d i = .upR → w ≤ r i ∧ 0 ≤ len i ∧ u i + r i < x i - w ∧ c i < v i - w ∧
      T < c i - len i) :
    ∃ g : ℝ, 0 < g ∧
      (∀ B κT, 0 < κT → B + κT < T + g →
        TermKit (lead4 d x u v c w B i) (ob4 d fin x u v c r len w i) (gate4 d x u v c w i)
          (x i) w B κT) ∧
      (fin i → w ≤ r i → 0 ≤ len i → ∀ B Yo κ s s', B ≤ Yo → 0 < κ → 0 < s → s < s' →
        s ≤ κ → s' ≤ g / 2 → Yo + κ + s' < T + g →
        ArchKit (arch4 d x u v c r len w Yo i s s')
          (lead4 d x u v c w B i ∪ ob4 d fin x u v c r len w i) (x i) w Yo κ s s') := by
  obtain ⟨g, hg, E0, EL, ER, EUL, EUR⟩ : ∃ g : ℝ, 0 < g ∧ T + g ≤ v i - w ∧
      (d i = .left → x i + w + g ≤ u i ∧ T + g ≤ v i - r i) ∧
      (d i = .right → u i + g ≤ x i - w ∧ T + g ≤ v i - r i) ∧
      (d i = .upL → x i + w + g ≤ u i - r i ∧ c i + g ≤ v i - w ∧ T + g ≤ c i - len i) ∧
      (d i = .upR → u i + r i + g ≤ x i - w ∧ c i + g ≤ v i - w ∧ T + g ≤ c i - len i) := by
    rcases hd : d i with _ | _ | _ | _ | _
    · exact ⟨v i - w - T, by linarith, by linarith, fun h => (by cases h), fun h => (by cases h),
        fun h => (by cases h), fun h => (by cases h)⟩
    · obtain ⟨h1, h2⟩ := hleft hd
      obtain ⟨g, hg, g1, g2, g3, -⟩ := exists_pos_le4 (a1 := v i - w - T)
        (a2 := u i - x i - w) (a3 := v i - r i - T) (a4 := 1) (by linarith) (by linarith)
        (by linarith) one_pos
      exact ⟨g, hg, by linarith, fun _ => ⟨by linarith, by linarith⟩, fun h => (by cases h),
        fun h => (by cases h), fun h => (by cases h)⟩
    · obtain ⟨h1, h2⟩ := hright hd
      obtain ⟨g, hg, g1, g2, g3, -⟩ := exists_pos_le4 (a1 := v i - w - T)
        (a2 := x i - w - u i) (a3 := v i - r i - T) (a4 := 1) (by linarith) (by linarith)
        (by linarith) one_pos
      exact ⟨g, hg, by linarith, fun h => (by cases h), fun _ => ⟨by linarith, by linarith⟩,
        fun h => (by cases h), fun h => (by cases h)⟩
    · obtain ⟨-, -, h1, h2, h3⟩ := hupL hd
      obtain ⟨g, hg, g1, g2, g3, g4⟩ := exists_pos_le4 (a1 := v i - w - T)
        (a2 := u i - r i - (x i + w)) (a3 := v i - w - c i) (a4 := c i - len i - T)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨g, hg, by linarith, fun h => (by cases h), fun h => (by cases h),
        fun _ => ⟨by linarith, by linarith, by linarith⟩, fun h => (by cases h)⟩
    · obtain ⟨-, -, h1, h2, h3⟩ := hupR hd
      obtain ⟨g, hg, g1, g2, g3, g4⟩ := exists_pos_le4 (a1 := v i - w - T)
        (a2 := x i - w - (u i + r i)) (a3 := v i - w - c i) (a4 := c i - len i - T)
        (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨g, hg, by linarith, fun h => (by cases h), fun h => (by cases h),
        fun h => (by cases h), fun _ => ⟨by linarith, by linarith, by linarith⟩⟩
  have tk : ∀ B κT, 0 < κT → B + κT < T + g →
      TermKit (lead4 d x u v c w B i) (ob4 d fin x u v c r len w i) (gate4 d x u v c w i)
        (x i) w B κT := by
    intro B κT hκ hB
    rcases hd : d i with _ | _ | _ | _ | _ <;> simp only [lead4, ob4, gate4, hd]
    · exact termKit_B hw (hdown hd) hκ (by linarith)
    · exact termKit_A hw (hleft hd).1 hκ (by linarith) (by linarith [(EL hd).2])
    · exact termKit_R hw (hright hd).1 hκ (by linarith) (by linarith [(ER hd).2])
    · obtain ⟨hwr, hl, h1, h2, -⟩ := hupL hd
      exact termKit_UL hw hwr hl h1 h2 hκ (by linarith [(EUL hd).2.2])
    · obtain ⟨hwr, hl, h1, h2, -⟩ := hupR hd
      exact termKit_UR hw hwr hl h1 h2 hκ (by linarith [(EUR hd).2.2])
  refine ⟨g, hg, tk, ?_⟩
  intro hfin hwr hl B Yo κ s s' hBY hκ hs hss hsκ hs' hY
  have hA : ArchKit (arch4 d x u v c r len w Yo i s s')
      (lead4 d x u v c w Yo i ∪ ob4 d fin x u v c r len w i) (x i) w Yo κ s s' := by
    rcases hd : d i with _ | _ | _ | _ | _ <;> simp only [arch4, lead4, ob4, hd]
    · exact archKit_B hw hs hss hwr hl (hdown hd) (by linarith) hκ.le (by linarith) hfin
    · exact archKit_A hw hs hss hwr hl (by linarith [(EL hd).1]) hκ.le
        (by linarith [(EL hd).2]) hfin
    · exact archKit_R hw hs hss hwr hl (by linarith [(ER hd).1]) hκ.le
        (by linarith [(ER hd).2])
    · exact archKit_UL hw hs hss hwr hl (by linarith [(EUL hd).1])
        (by linarith [(EUL hd).2.1]) hκ.le (by linarith [(EUL hd).2.2])
    · exact archKit_UR hw hs hss hwr hl (by linarith [(EUR hd).1])
        (by linarith [(EUR hd).2.1]) hκ.le (by linarith [(EUR hd).2.2])
  exact hA.lower (tk Yo κ hκ (by linarith)) hsκ hκ.le lead4_low (lead4_mono hBY)

/-- Kits of one terminal whose channel is a terminal shape followed by a staircase. -/
lemma stair_kit_one {n : ℕ} (d : Fin n → GateDir) (fin : Fin n → Prop)
    (x u v c r len : Fin n → ℝ) (w Y : ℝ) (i : Fin n) (st : List (ℝ × ℝ)) (P : Prop)
    (hw : 0 < w) (hok : StairOK w Y st)
    (hv : topLine w Y st < v i - w)
    (hdown : d i = .down → u i = x i + w)
    (hleft : d i = .left → x i + w < u i ∧ topLine w Y st < v i - r i)
    (hright : d i = .right → u i < x i - w ∧ topLine w Y st < v i - r i)
    (hupL : d i = .upL → w ≤ r i ∧ 0 ≤ len i ∧ x i + w < u i - r i ∧ c i < v i - w ∧
      topLine w Y st < c i - len i)
    (hupR : d i = .upR → w ≤ r i ∧ 0 ≤ len i ∧ u i + r i < x i - w ∧ c i < v i - w ∧
      topLine w Y st < c i - len i)
    (hP : P → fin i ∧ w ≤ r i ∧ 0 ≤ len i) :
    ∃ κf ρf : ℝ, 0 < κf ∧ 0 < ρf ∧ ∃ Af : ℝ → ℝ → Set (ℝ × ℝ),
      TermKit (lead4 d x u v c w (nextH Y st) i ∪ stairTail w Y (x i) st)
        (ob4 d fin x u v c r len w i) (gate4 d x u v c w i) (stairEnd (x i) st) w Y κf ∧
      (P → ∀ s s', 0 < s → s < s' → s' ≤ ρf →
        ArchKit (Af s s') ((lead4 d x u v c w (nextH Y st) i ∪ stairTail w Y (x i) st) ∪
          ob4 d fin x u v c r len w i) (stairEnd (x i) st) w Y κf s s') := by
  obtain ⟨g, hg, htk, hak⟩ := kit4_base d fin x u v c r len w (topLine w Y st) i hw hv hdown
    hleft hright hupL hupR
  rcases st with _ | ⟨⟨h, x'⟩, rest⟩
  · exact stair_kits w Y hw P [] (x i) _ _ _ (fun s s' => arch4 d x u v c r len w Y i s s')
      (g / 2) Y (g / 8) (g / 8) hok (by linarith) (by linarith) le_rfl
      (htk Y (g / 2) (by linarith) (by show Y + g / 2 < Y + g; linarith))
      (fun _ => ⟨rfl, by linarith⟩) (fun h x' rest e => absurd e.symm (List.cons_ne_nil _ _))
      (fun hp s s' hs hss hs' => hak (hP hp).1 (hP hp).2.1 (hP hp).2.2 Y Y (g / 8) s s' le_rfl
        (by linarith) hs hss (by linarith) (by linarith)
        (by show Y + g / 8 + s' < Y + g; linarith))
  · exact stair_kits w Y hw P ((h, x') :: rest) (x i) _ _ _
      (fun s s' => arch4 d x u v c r len w (h + w + 2 * (g / 8)) i s s')
      (w + g / 2) (h + w + 2 * (g / 8)) (g / 8) (g / 8) hok (by linarith) (by linarith) le_rfl
      (htk h (w + g / 2) (by linarith) (by show h + (w + g / 2) < h + w + g; linarith))
      (fun e => absurd e (List.cons_ne_nil _ _))
      (fun h2 x2 rest2 e => by
        simp only [List.cons.injEq, Prod.mk.injEq] at e
        obtain ⟨⟨rfl, -⟩, -⟩ := e
        constructor <;> linarith)
      (fun hp s s' hs hss hs' => hak (hP hp).1 (hP hp).2.1 (hP hp).2.2 h (h + w + 2 * (g / 8))
        (g / 8) s s' (by linarith) (by linarith) hs hss (by linarith) (by linarith)
        (by show h + w + 2 * (g / 8) + g / 8 + s' < h + w + g; linarith))

variable {n : ℕ} in
/-- Channel of terminal `i` with a staircase: the shape `lead4` (its column ending at the first
arm, or at the bus line if `st i = []`) and the steps `st i`. -/
def stairLead (d : Fin n → GateDir) (x u v c : Fin n → ℝ) (w Y : ℝ) (st : Fin n → List (ℝ × ℝ))
    (i : Fin n) : Set (ℝ × ℝ) :=
  lead4 d x u v c w (nextH Y (st i)) i ∪ stairTail w Y (x i) (st i)

/-- **Routing with staircase channels and gates in any of the four directions.**

Every terminal `i` has a gate shape `d i` as in `routing_four_dir`, whose channel column (over
`x i`) now ends at the first arm of a staircase `st i : List (ℝ × ℝ)`: a step `(h, x')` is an
arm `[min ± w] × [h - w, h + w]` from the current abscissa to `x'`, then the column over `x'`
down to the next arm or to the bus line `Y`.  The bus slot is `stairEnd (x i) (st i)` (the last
abscissa).  `StairOK` asks every column to be longer than `2w`; the shape inequalities are those
of `routing_four_dir` on the line `topLine w Y (st i)` (the top of the first arm) instead of `Y`.
Avoidance and margins are stated for the whole channel `stairLead`.  Conclusion as in
`routing_four_dir` with `lead4` replaced by `stairLead`.  `st i = []` gives back the shapes of
`routing_four_dir`. -/
theorem routing_stair {L : Type*} {n k : ℕ} (lab : Fin n → L) (d : Fin n → GateDir)
    (fin core : Fin n → Prop) (x u v c r len : Fin n → ℝ) (st : Fin n → List (ℝ × ℝ))
    (fa fb fc fd : Fin k → ℝ) (w D Y X0 X1 Y0 Y1 δ : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hδ : 0 < δ)
    (hx : ∀ i j : Fin n, i < j → stairEnd (x i) (st i) + 2 * w < stairEnd (x j) (st j))
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hbox : ∀ e, ¬ core e → fin e ∧ w ≤ r e ∧ 0 ≤ len e ∧ ∃ g, core g ∧ lab g = lab e)
    (hst : ∀ i, StairOK w Y (st i))
    (hv : ∀ i, topLine w Y (st i) < v i - w)
    (hdown : ∀ i, d i = .down → u i = x i + w)
    (hleft : ∀ i, d i = .left → x i + w < u i ∧ topLine w Y (st i) < v i - r i)
    (hright : ∀ i, d i = .right → u i < x i - w ∧ topLine w Y (st i) < v i - r i)
    (hupL : ∀ i, d i = .upL → w ≤ r i ∧ 0 ≤ len i ∧ x i + w < u i - r i ∧ c i < v i - w ∧
      topLine w Y (st i) < c i - len i)
    (hupR : ∀ i, d i = .upR → w ≤ r i ∧ 0 ≤ len i ∧ u i + r i < x i - w ∧ c i < v i - w ∧
      topLine w Y (st i) < c i - len i)
    (hLL : ∀ i j, lab i ≠ lab j →
      Disjoint (stairLead d x u v c w Y st i) (stairLead d x u v c w Y st j))
    (hLOb : ∀ i j, i ≠ j →
      Disjoint (stairLead d x u v c w Y st i) (ob4 d fin x u v c r len w j))
    (hLR : ∀ i j, Disjoint (stairLead d x u v c w Y st i) (rect (fa j) (fb j) (fc j) (fd j)))
    (hrectY : ∀ j, Y < fc j)
    (hsepB : ∀ e, ¬ core e → ∀ i, i ≠ e →
      ∀ p ∈ stairLead d x u v c w Y st e ∪ ob4 d fin x u v c r len w e,
      ∀ q ∈ stairLead d x u v c w Y st i ∪ ob4 d fin x u v c r len w i, δ ≤ dist p q)
    (hsepR : ∀ e, ¬ core e → ∀ j,
      ∀ p ∈ stairLead d x u v c w Y st e ∪ ob4 d fin x u v c r len w e,
      ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j), δ ≤ dist p q)
    (hsepD : ∀ e, ¬ core e →
      ∀ p ∈ stairLead d x u v c w Y st e ∪ ob4 d fin x u v c r len w e,
      X0 + δ ≤ p.1 ∧ p.1 + δ ≤ X1 ∧ p.2 + δ ≤ Y1)
    (hY0 : Y0 ≤ Y - D) (hLD : ∀ i, stairLead d x u v c w Y st i ⊆ rect X0 X1 Y0 Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, stairLead d x u v c w Y st i ⊆ C (lab i)) ∧
      (∀ i, gate4 d x u v c w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ ob4 d fin x u v c r len w j ⊆ gate4 d x u v c w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (ob4 d fin x u v c r len w j)) ∧
      (∀ a, Disjoint (C a)
        (boxForbidden (ob4 d fin x u v c r len w) (gate4 d x u v c w) fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ stairLead d x u v c w Y st i) ∨
        (∃ e, ¬ core e ∧ ∃ q ∈ stairLead d x u v c w Y st e ∪ ob4 d fin x u v c r len w e,
          dist p q ≤ δ) ∨
        (Y - D ≤ p.2 ∧ p.2 ≤ Y + δ ∧ X0 ≤ p.1 ∧ p.1 ≤ X1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  classical
  have hkit : ∀ i, ∃ κf ρf : ℝ, 0 < κf ∧ 0 < ρf ∧ ∃ Af : ℝ → ℝ → Set (ℝ × ℝ),
      TermKit (stairLead d x u v c w Y st i) (ob4 d fin x u v c r len w i) (gate4 d x u v c w i)
        (stairEnd (x i) (st i)) w Y κf ∧
      (¬ core i → ∀ s s', 0 < s → s < s' → s' ≤ ρf →
        ArchKit (Af s s') (stairLead d x u v c w Y st i ∪ ob4 d fin x u v c r len w i)
          (stairEnd (x i) (st i)) w Y κf s s') := fun i =>
    stair_kit_one d fin x u v c r len w Y i (st i) (¬ core i) hw (hst i) (hv i) (hdown i)
      (hleft i) (hright i) (hupL i) (hupR i)
      (fun h => ⟨(hbox i h).1, (hbox i h).2.1, (hbox i h).2.2.1⟩)
  choose κf ρf hκf hρf Af hT hA using hkit
  obtain ⟨ε, hε, hεle⟩ := exists_pos_lb (fun i => min (κf i) (ρf i))
    (fun i => lt_min (hκf i) (hρf i))
  have hεκ : ∀ i, ε ≤ κf i := fun i => (hεle i).trans (min_le_left _ _)
  have hερ : ∀ i, ε ≤ ρf i := fun i => (hεle i).trans (min_le_right _ _)
  have kit := fun i => (hT i).mono (hεκ i)
  have akit : ∀ j, ¬ core j → ∀ s s', 0 < s → s < s' → s' ≤ ε →
      ArchKit (Af j s s') (stairLead d x u v c w Y st j ∪ ob4 d fin x u v c r len w j)
        (stairEnd (x j) (st j)) w Y ε s s' :=
    fun j hj s s' hs hss hs' => (hA j hj s s' hs hss (hs'.trans (hερ j))).mono (hεκ j)
  exact box_routing lab core (fun i => stairEnd (x i) (st i)) (stairLead d x u v c w Y st)
    (ob4 d fin x u v c r len w) (gate4 d x u v c w) Af fa fb fc fd w ε ε D Y Y0 Y1
    X0 X1 δ hw hε hε hD hδ hx hcore (fun e he => (hbox e he).2.2.2)
    (fun i => (kit i).ru) (fun i => (kit i).fat) (fun i => (kit i).stub)
    (fun i => (kit i).base) hLL hLOb hLR (fun i => (kit i).own) (fun i => (kit i).gate)
    (fun i => (kit i).obY) hrectY
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').ru)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').fat)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').footL)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').footR)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').base)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').near)
    (fun j hj s s' hs hss hs' => (akit j hj s s' hs hss hs').far)
    hsepB hsepR hsepD hY0 hLD

/-- **`routing_stair` with automatic core choice** (as `routing_four_dir_auto`). -/
theorem routing_stair_auto {L : Type*} {n k : ℕ} (lab : Fin n → L) (d : Fin n → GateDir)
    (fin core : Fin n → Prop) (x u v c r len : Fin n → ℝ) (st : Fin n → List (ℝ × ℝ))
    (fa fb fc fd : Fin k → ℝ) (w D Y X0 X1 Y0 Y1 δ : ℝ)
    (hw : 0 < w) (hD : 0 < D) (hδ : 0 < δ)
    (hx : ∀ i j : Fin n, i < j → stairEnd (x i) (st i) + 2 * w < stairEnd (x j) (st j))
    (hcore : ∀ i j k l : Fin n, core i → core j → core k → core l → i < j → j < k → k < l →
      lab i = lab k → lab j = lab l → lab i = lab j)
    (hbox : ∀ e, ¬ core e → fin e ∧ w ≤ r e ∧ 0 ≤ len e)
    (hst : ∀ i, StairOK w Y (st i))
    (hv : ∀ i, topLine w Y (st i) < v i - w)
    (hdown : ∀ i, d i = .down → u i = x i + w)
    (hleft : ∀ i, d i = .left → x i + w < u i ∧ topLine w Y (st i) < v i - r i)
    (hright : ∀ i, d i = .right → u i < x i - w ∧ topLine w Y (st i) < v i - r i)
    (hupL : ∀ i, d i = .upL → w ≤ r i ∧ 0 ≤ len i ∧ x i + w < u i - r i ∧ c i < v i - w ∧
      topLine w Y (st i) < c i - len i)
    (hupR : ∀ i, d i = .upR → w ≤ r i ∧ 0 ≤ len i ∧ u i + r i < x i - w ∧ c i < v i - w ∧
      topLine w Y (st i) < c i - len i)
    (hLL : ∀ i j, lab i ≠ lab j →
      Disjoint (stairLead d x u v c w Y st i) (stairLead d x u v c w Y st j))
    (hLOb : ∀ i j, i ≠ j →
      Disjoint (stairLead d x u v c w Y st i) (ob4 d fin x u v c r len w j))
    (hLR : ∀ i j, Disjoint (stairLead d x u v c w Y st i) (rect (fa j) (fb j) (fc j) (fd j)))
    (hrectY : ∀ j, Y < fc j)
    (hsepB : ∀ e, ¬ core e → ∀ i, i ≠ e →
      ∀ p ∈ stairLead d x u v c w Y st e ∪ ob4 d fin x u v c r len w e,
      ∀ q ∈ stairLead d x u v c w Y st i ∪ ob4 d fin x u v c r len w i, δ ≤ dist p q)
    (hsepR : ∀ e, ¬ core e → ∀ j,
      ∀ p ∈ stairLead d x u v c w Y st e ∪ ob4 d fin x u v c r len w e,
      ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j), δ ≤ dist p q)
    (hsepD : ∀ e, ¬ core e →
      ∀ p ∈ stairLead d x u v c w Y st e ∪ ob4 d fin x u v c r len w e,
      X0 + δ ≤ p.1 ∧ p.1 + δ ≤ X1 ∧ p.2 + δ ≤ Y1)
    (hY0 : Y0 ≤ Y - D) (hLD : ∀ i, stairLead d x u v c w Y st i ⊆ rect X0 X1 Y0 Y1) :
    ∃ C : L → Set (ℝ × ℝ),
      (∀ a, IsRectUnion (C a)) ∧ (∀ a, Fat (C a)) ∧
      (∀ a, (∃ i, lab i = a) → IsConnected (C a)) ∧
      (∀ a, (¬ ∃ i, lab i = a) → C a = ∅) ∧
      (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
      (∀ i, stairLead d x u v c w Y st i ⊆ C (lab i)) ∧
      (∀ i, gate4 d x u v c w i ⊆ C (lab i)) ∧
      (∀ a j, C a ∩ ob4 d fin x u v c r len w j ⊆ gate4 d x u v c w j) ∧
      (∀ a j, a ≠ lab j → Disjoint (C a) (ob4 d fin x u v c r len w j)) ∧
      (∀ a, Disjoint (C a)
        (boxForbidden (ob4 d fin x u v c r len w) (gate4 d x u v c w) fa fb fc fd)) ∧
      (∀ a, C a ⊆ rect X0 X1 Y0 Y1) ∧
      (∀ a p, p ∈ C a → (∃ i, lab i = a ∧ p ∈ stairLead d x u v c w Y st i) ∨
        (∃ e, ¬ core e ∧ ∃ q ∈ stairLead d x u v c w Y st e ∪ ob4 d fin x u v c r len w e,
          dist p q ≤ δ) ∨
        (Y - D ≤ p.2 ∧ p.2 ≤ Y + δ ∧ X0 ≤ p.1 ∧ p.1 ≤ X1)) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a b, a ≠ b → ∀ p ∈ C a, ∀ q ∈ C b, ε ≤ dist p q) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ a j, ∀ p ∈ C a, ∀ q ∈ rect (fa j) (fb j) (fc j) (fd j),
        ε ≤ dist p q) := by
  have hn : ∀ e, ¬ autoCore lab core e → ¬ core e := fun e he => not_core_of_not_autoCore he
  obtain ⟨C, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
    routing_stair lab d fin (autoCore lab core) x u v c r len st fa fb fc fd
      w D Y X0 X1 Y0 Y1 δ hw hD hδ hx (autoCore_word lab core hcore)
      (fun e he => ⟨(hbox e (hn e he)).1, (hbox e (hn e he)).2.1, (hbox e (hn e he)).2.2,
        autoCore_anc lab core e⟩)
      hst hv hdown hleft hright hupL hupR hLL hLOb hLR hrectY
      (fun e he => hsepB e (hn e he)) (fun e he => hsepR e (hn e he))
      (fun e he => hsepD e (hn e he)) hY0 hLD
  refine ⟨C, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ?_, c13, c14⟩
  intro a p hp
  rcases c12 a p hp with h | ⟨e, he, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨e, hn e he, h⟩)
  · exact Or.inr (Or.inr h)

/-- **Slot-order bridge.**  If a list `l` of terminals, sorted by strictly increasing slot,
contains every core terminal and its label word is non-alternating in the sense of
`Conj1.GateWord`, then the core terminals have no pattern `a, b, a, b` in slot order (the form of
the word hypothesis used with real slot coordinates, e.g. `GlueRoutingApp.CoreNonAlternating`). -/
theorem slot_nonAlternating_of_list {I L : Type*} (core : I → Prop) (label : I → L)
    (slot : I → ℝ) (l : List I) (hcov : ∀ i, core i → i ∈ l)
    (hsort : l.Pairwise (fun a b => slot a < slot b))
    (hna : Conj1.NonAlternating (l.map label)) :
    ∀ i j k m, core i → core j → core k → core m → slot i < slot j → slot j < slot k →
      slot k < slot m → label i = label k → label j = label m → label i = label j := by
  intro i j k m hi hj hk hm hij hjk hkm hik hjm
  have hlt : ∀ a b (ha : a < l.length) (hb : b < l.length), slot l[a] < slot l[b] → a < b := by
    intro a b ha hb h
    by_contra hn
    push_neg at hn
    rcases hn.lt_or_eq with hn | hn
    · have := List.pairwise_iff_getElem.1 hsort b a hb ha hn
      linarith
    · subst hn
      exact lt_irrefl _ h
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.1 (hcov i hi)
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 (hcov j hj)
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.1 (hcov k hk)
  obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.1 (hcov m hm)
  have key := hna.indices (i := ⟨a, by simpa using ha⟩) (j := ⟨b, by simpa using hb⟩)
    (k := ⟨c, by simpa using hc⟩) (l := ⟨e, by simpa using he⟩)
    (Fin.mk_lt_mk.2 (hlt a b ha hb hij)) (Fin.mk_lt_mk.2 (hlt b c hb hc hjk))
    (Fin.mk_lt_mk.2 (hlt c e hc he hkm)) (by simpa using hik) (by simpa using hjm)
  simpa using key

/-- The hypotheses of `routing_stair` are consistent, with genuine staircases: boundary
terminals (gates down) of labels `0`, `1` at slots `0`, `30`, and two boxes with gates down whose
channels are two-step staircases: box `1` (label `1`, column `10`) steps right to `13` at height
`4` and back left to `11` at height `2`; box `2` (label `0`, column `20`) steps left to `17` and
right to `19`.  Bus slot word `0, 1, 0, 1` (slots `0, 11, 19, 30`) alternates. -/
example : ∃ C : ℕ → Set (ℝ × ℝ), (∀ a b, a ≠ b → Disjoint (C a) (C b)) ∧
    IsConnected (C 0) ∧ IsConnected (C 1) := by
  have hcast : ∀ i : Fin 4, (0 : ℝ) ≤ ((i : ℕ) : ℝ) ∧ ((i : ℕ) : ℝ) ≤ 3 := by
    intro i
    have h := i.isLt
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (by omega : (i : ℕ) ≤ 3)⟩
  have b0 : stairLead ![GateDir.down, .down, .down, .down] ![0, 10, 20, 30]
      ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (1/2) 0
      ![[], [(4, 13), (2, 11)], [(4, 17), (2, 19)], []] 0 ∪
      ob4 ![GateDir.down, .down, .down, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (fun _ => 1) ![10, 2, 2, 10]
        (1/2) 0 ⊆ rect (-4) 4 0 (31/2) := by
    show (leadA 0 (1/2) (1/2) 5 0 ∪ ∅) ∪ obB 0 (1/2) 1 5 10 True ⊆ _
    unfold leadA
    refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) (Set.empty_subset _)) ?_
    · apply rect_sub <;> norm_num
    · apply rect_sub <;> norm_num
    · rintro p ⟨h1, h2, h3, h4⟩
      have := h4 trivial
      exact mem_rect.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  have b1 : stairLead ![GateDir.down, .down, .down, .down] ![0, 10, 20, 30]
      ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (1/2) 0
      ![[], [(4, 13), (2, 11)], [(4, 17), (2, 19)], []] 1 ∪
      ob4 ![GateDir.down, .down, .down, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (fun _ => 1) ![10, 2, 2, 10]
        (1/2) 1 ⊆ rect 6 14 0 (31/2) := by
    show (leadA 10 (1/2) (21/2) 6 4 ∪ (stairArm 10 13 (1/2) 4 2 ∪
      (stairArm 13 11 (1/2) 2 0 ∪ ∅))) ∪ obB 10 (1/2) 1 6 2 True ⊆ _
    unfold leadA stairArm
    rw [min_eq_left (by norm_num : (10 : ℝ) ≤ 13), max_eq_right (by norm_num : (10 : ℝ) ≤ 13),
      min_eq_right (by norm_num : (11 : ℝ) ≤ 13), max_eq_left (by norm_num : (11 : ℝ) ≤ 13)]
    refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_)
      (Set.union_subset (Set.union_subset ?_ ?_)
        (Set.union_subset (Set.union_subset ?_ ?_) (Set.empty_subset _)))) ?_
    all_goals try (apply rect_sub <;> norm_num)
    rintro p ⟨h1, h2, h3, h4⟩
    have := h4 trivial
    exact mem_rect.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  have b2 : stairLead ![GateDir.down, .down, .down, .down] ![0, 10, 20, 30]
      ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (1/2) 0
      ![[], [(4, 13), (2, 11)], [(4, 17), (2, 19)], []] 2 ∪
      ob4 ![GateDir.down, .down, .down, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (fun _ => 1) ![10, 2, 2, 10]
        (1/2) 2 ⊆ rect 16 24 0 (31/2) := by
    show (leadA 20 (1/2) (41/2) 6 4 ∪ (stairArm 20 17 (1/2) 4 2 ∪
      (stairArm 17 19 (1/2) 2 0 ∪ ∅))) ∪ obB 20 (1/2) 1 6 2 True ⊆ _
    unfold leadA stairArm
    rw [min_eq_right (by norm_num : (17 : ℝ) ≤ 20), max_eq_left (by norm_num : (17 : ℝ) ≤ 20),
      min_eq_left (by norm_num : (17 : ℝ) ≤ 19), max_eq_right (by norm_num : (17 : ℝ) ≤ 19)]
    refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_)
      (Set.union_subset (Set.union_subset ?_ ?_)
        (Set.union_subset (Set.union_subset ?_ ?_) (Set.empty_subset _)))) ?_
    all_goals try (apply rect_sub <;> norm_num)
    rintro p ⟨h1, h2, h3, h4⟩
    have := h4 trivial
    exact mem_rect.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  have b3 : stairLead ![GateDir.down, .down, .down, .down] ![0, 10, 20, 30]
      ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (1/2) 0
      ![[], [(4, 13), (2, 11)], [(4, 17), (2, 19)], []] 3 ∪
      ob4 ![GateDir.down, .down, .down, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (fun _ => 1) ![10, 2, 2, 10]
        (1/2) 3 ⊆ rect 26 34 0 (31/2) := by
    show (leadA 30 (1/2) (61/2) 5 0 ∪ ∅) ∪ obB 30 (1/2) 1 5 10 True ⊆ _
    unfold leadA
    refine Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) (Set.empty_subset _)) ?_
    · apply rect_sub <;> norm_num
    · apply rect_sub <;> norm_num
    · rintro p ⟨h1, h2, h3, h4⟩
      have := h4 trivial
      exact mem_rect.2 ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbb : ∀ i : Fin 4,
      stairLead ![GateDir.down, .down, .down, .down] ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (1/2) 0
        ![[], [(4, 13), (2, 11)], [(4, 17), (2, 19)], []] i ∪
      ob4 ![GateDir.down, .down, .down, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (fun _ => 1) ![10, 2, 2, 10]
        (1/2) i ⊆ rect (10 * ((i : ℕ) : ℝ) - 4) (10 * ((i : ℕ) : ℝ) + 4) 0 (31/2) := by
    intro i
    fin_cases i
    · exact b0.trans (rect_sub (by norm_num) (by norm_num) le_rfl le_rfl)
    · exact b1.trans (rect_sub (by norm_num) (by norm_num) le_rfl le_rfl)
    · exact b2.trans (rect_sub (by norm_num) (by norm_num) le_rfl le_rfl)
    · exact b3.trans (rect_sub (by norm_num) (by norm_num) le_rfl le_rfl)
  have sep : ∀ i j : Fin 4, i ≠ j →
      ∀ p ∈ stairLead ![GateDir.down, .down, .down, .down] ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (1/2) 0
        ![[], [(4, 13), (2, 11)], [(4, 17), (2, 19)], []] i ∪
      ob4 ![GateDir.down, .down, .down, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (fun _ => 1) ![10, 2, 2, 10]
        (1/2) i,
      ∀ q ∈ stairLead ![GateDir.down, .down, .down, .down] ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (1/2) 0
        ![[], [(4, 13), (2, 11)], [(4, 17), (2, 19)], []] j ∪
      ob4 ![GateDir.down, .down, .down, .down] (fun _ => True) ![0, 10, 20, 30]
        ![1/2, 21/2, 41/2, 61/2] ![5, 6, 6, 5] ![0, 0, 0, 0] (fun _ => 1) ![10, 2, 2, 10]
        (1/2) j,
      1 ≤ dist p q := by
    intro i j hij p hp q hq
    have hp' := mem_rect.1 (hbb i hp)
    have hq' := mem_rect.1 (hbb j hq)
    rcases lt_or_gt_of_ne hij with h | h
    · have h1 : (i : ℕ) + 1 ≤ j := h
      have h2 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h1
      exact le_trans (le_abs.2 (Or.inr (by linarith))) (abs_fst_le_dist p q)
    · have h1 : (j : ℕ) + 1 ≤ i := h
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h1
      exact le_trans (le_abs.2 (Or.inl (by linarith))) (abs_fst_le_dist p q)
  obtain ⟨C, -, -, h3, -, h5, -⟩ := routing_stair (fun i : Fin 4 => (i : ℕ) % 2)
    ![GateDir.down, .down, .down, .down] (fun _ => True)
    (fun i : Fin 4 => (i : ℕ) = 0 ∨ (i : ℕ) = 3) ![0, 10, 20, 30] ![1/2, 21/2, 41/2, 61/2]
    ![5, 6, 6, 5] ![0, 0, 0, 0] (fun _ => 1) ![10, 2, 2, 10]
    ![[], [(4, 13), (2, 11)], [(4, 17), (2, 19)], []]
    (Fin.elim0 : Fin 0 → ℝ) Fin.elim0 Fin.elim0 Fin.elim0
    (1/2) 5 0 (-10) 50 (-10) 20 1 (by norm_num) (by norm_num) (by norm_num)
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [Fin.lt_def, stairEnd] at h ⊢ <;> norm_num)
    (by
      intro i j k l hi hj hk hl hij hjk hkl _ _
      exfalso
      rw [Fin.lt_def] at hij hjk hkl
      omega)
    (by
      intro e he
      fin_cases e
      · exact absurd (Or.inl rfl) he
      · exact ⟨trivial, show (1/2 : ℝ) ≤ 1 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
          ⟨3, Or.inr rfl, rfl⟩⟩
      · exact ⟨trivial, show (1/2 : ℝ) ≤ 1 by norm_num, show (0 : ℝ) ≤ 2 by norm_num,
          ⟨0, Or.inl rfl, rfl⟩⟩
      · exact absurd (Or.inr rfl) he)
    (by
      intro i
      fin_cases i
      · exact trivial
      · show (2 : ℝ) + 1/2 < 4 - 1/2 ∧ ((0 : ℝ) + 1/2 < 2 - 1/2 ∧ True)
        norm_num
      · show (2 : ℝ) + 1/2 < 4 - 1/2 ∧ ((0 : ℝ) + 1/2 < 2 - 1/2 ∧ True)
        norm_num
      · exact trivial)
    (by
      intro i
      fin_cases i
      · show (0 : ℝ) < 5 - 1/2; norm_num
      · show (4 : ℝ) + 1/2 < 6 - 1/2; norm_num
      · show (4 : ℝ) + 1/2 < 6 - 1/2; norm_num
      · show (0 : ℝ) < 5 - 1/2; norm_num)
    (by
      intro i _
      fin_cases i
      · show (1/2 : ℝ) = 0 + 1/2; norm_num
      · show (21/2 : ℝ) = 10 + 1/2; norm_num
      · show (41/2 : ℝ) = 20 + 1/2; norm_num
      · show (61/2 : ℝ) = 30 + 1/2; norm_num)
    (by
      intro i h
      fin_cases i <;> exact absurd h (by decide))
    (by
      intro i h
      fin_cases i <;> exact absurd h (by decide))
    (by
      intro i h
      fin_cases i <;> exact absurd h (by decide))
    (by
      intro i h
      fin_cases i <;> exact absurd h (by decide))
    (by
      intro i j hlab
      rw [Set.disjoint_left]
      intro p hp hq
      have := sep i j (fun e => hlab (e ▸ rfl)) p (Or.inl hp) p (Or.inl hq)
      rw [dist_self] at this
      linarith)
    (by
      intro i j hij
      rw [Set.disjoint_left]
      intro p hp hq
      have := sep i j hij p (Or.inl hp) p (Or.inr hq)
      rw [dist_self] at this
      linarith)
    (fun _ j => j.elim0) (fun j => j.elim0)
    (fun e _ i hie p hp q hq => sep e i (Ne.symm hie) p hp q hq)
    (fun _ _ j => j.elim0)
    (by
      intro e _ p hp
      have h := mem_rect.1 (hbb e hp)
      have := hcast e
      exact ⟨by linarith, by linarith, by linarith⟩)
    (by norm_num)
    (by
      intro i p hp
      have h := mem_rect.1 (hbb i (Or.inl hp))
      have := hcast i
      exact mem_rect.2 ⟨by linarith, by linarith, by linarith, by linarith⟩)
  exact ⟨C, h5, h3 0 ⟨0, rfl⟩, h3 1 ⟨1, rfl⟩⟩

end


end Routing
end Conj1
