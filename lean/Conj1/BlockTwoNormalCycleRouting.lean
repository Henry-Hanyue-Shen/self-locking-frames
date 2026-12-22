import Mathlib
import Conj1.Model
import Conj1.GlueGeomProfiles
import Conj1.BlockGeomProfileJoin

/- -/

namespace Conj1.BlockTwoNormalCycle.Routing

open Set
open BlockGeom

noncomputable section

def width : ℝ := 1 / 40

lemma width_pos : 0 < width := by norm_num [width]

def rectangle (a b c d : ℝ) (hab : a < b) (hcd : c < d) : Rect where
  lo := ![a, c]
  hi := ![b, d]
  positive j := by fin_cases j <;> simp [hab, hcd]

@[simp] lemma mem_rectangle (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (p : PlanePoint) :
    p ∈ (rectangle a b c d hab hcd).closed ↔
      a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d := by
  constructor
  · intro h
    exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩
  · rintro ⟨ha, hb, hc, hd⟩ j
    fin_cases j <;> simp [rectangle, ha, hb, hc, hd]

lemma interior_rectangle (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (p : PlanePoint) :
    p ∈ interior (rectangle a b c d hab hcd).closed ↔
      a < p 0 ∧ p 0 < b ∧ c < p 1 ∧ p 1 < d := by
  rw [rect_mem_interior]
  constructor
  · intro h
    exact ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩
  · rintro ⟨ha, hb, hc, hd⟩ j
    fin_cases j <;> simp [rectangle, ha, hb, hc, hd]

lemma rank_gap {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    4 ≤ |4 * (i.val : ℝ) - 4 * (j.val : ℝ)| := by
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with h | h
  · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- A finite staircase, with small horizontal and vertical increments. -/
structure Stair where
  count : ℕ
  count_pos : 0 < count
  a : ℝ
  c : ℝ
  dx : ℝ
  dy : ℝ
  dx_small : |dx| < 1
  dy_pos : 0 < dy
  dy_small : dy < 1

def Stair.lastX (s : Stair) : ℝ := s.a + (s.count : ℝ) * s.dx
def Stair.lastY (s : Stair) : ℝ := s.c + (s.count : ℝ) * s.dy

theorem exists_stair (a b c d : ℝ) (hcd : c < d) :
    ∃ s : Stair, s.a = a ∧ s.c = c ∧ s.lastX = b ∧ s.lastY = d := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max |b - a| (d - c))
  have hNabs : |b - a| < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hNheight : d - c < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
  have hNr : (0 : ℝ) < N := lt_of_le_of_lt (abs_nonneg _) hNabs
  have hNn : 0 < N := by exact_mod_cast hNr
  let s : Stair :=
    { count := N
      count_pos := hNn
      a := a
      c := c
      dx := (b - a) / N
      dy := (d - c) / N
      dx_small := by rw [abs_div, abs_of_pos hNr]; exact (div_lt_one hNr).mpr hNabs
      dy_pos := div_pos (by linarith) hNr
      dy_small := (div_lt_one hNr).mpr hNheight }
  refine ⟨s, rfl, rfl, ?_, ?_⟩
  · dsimp [Stair.lastX, s]
    field_simp [ne_of_gt hNr] <;> ring
  · dsimp [Stair.lastY, s]
    field_simp [ne_of_gt hNr] <;> ring

def Stair.tile (s : Stair) (rank : ℕ) (j : Fin s.count) : Rect :=
  rectangle
    (s.a + 4 * rank + s.dx * j.val + min 0 s.dx - width)
    (s.a + 4 * rank + s.dx * j.val + max 0 s.dx + width)
    (s.c + s.dy * j.val - s.dy / 4)
    (s.c + s.dy * (j.val + 1) + s.dy / 4)
    (by have h : min (0 : ℝ) s.dx ≤ max 0 s.dx := min_le_max
        linarith [width_pos])
    (by linarith [s.dy_pos])

lemma Stair.tile_mem (s : Stair) (rank : ℕ) (j : Fin s.count) (p : PlanePoint) :
    p ∈ (s.tile rank j).closed ↔
      s.a + 4 * rank + s.dx * j.val + min 0 s.dx - width ≤ p 0 ∧
      p 0 ≤ s.a + 4 * rank + s.dx * j.val + max 0 s.dx + width ∧
      s.c + s.dy * j.val - s.dy / 4 ≤ p 1 ∧
      p 1 ≤ s.c + s.dy * (j.val + 1) + s.dy / 4 := by
  exact mem_rectangle _ _ _ _ _ _ p

lemma Stair.tile_horizontal (s : Stair) (rank : ℕ) (j : Fin s.count)
    {p : PlanePoint} (hp : p ∈ (s.tile rank j).closed) :
    |p 0 - (s.a + 4 * rank + s.dx * j.val)| ≤ |s.dx| + width := by
  obtain ⟨h₁, h₂, -, -⟩ := (s.tile_mem rank j p).mp hp
  have hmin : -|s.dx| ≤ min 0 s.dx := le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)
  have hmax : max 0 s.dx ≤ |s.dx| := max_le (abs_nonneg _) (le_abs_self _)
  apply abs_le.mpr
  constructor <;> linarith

lemma Stair.tile_height (s : Stair) (rank : ℕ) (j : Fin s.count)
    {p : PlanePoint} (hp : p ∈ (s.tile rank j).closed) :
    s.c - s.dy / 4 ≤ p 1 ∧ p 1 ≤ s.lastY + s.dy / 4 := by
  obtain ⟨-, -, h₁, h₂⟩ := (s.tile_mem rank j p).mp hp
  have hj₀ : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hjN : (j.val : ℝ) + 1 ≤ s.count := by
    exact_mod_cast (show j.val + 1 ≤ s.count by omega)
  dsimp [Stair.lastY]
  constructor <;> nlinarith [s.dy_pos]

lemma Stair.tile_start (s : Stair) (rank : ℕ) (j : Fin s.count)
    {p : PlanePoint} (hp : p ∈ (s.tile rank j).closed) (hz : p 1 ≤ s.c) :
    |p 0 - (s.a + 4 * rank)| ≤ |s.dx| + width := by
  have hj : j.val = 0 := by
    by_contra hn
    have h₁ := ((s.tile_mem rank j p).mp hp).2.2.1
    have hj₁ : (1 : ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val by omega)
    nlinarith [s.dy_pos]
  simpa only [hj, Nat.cast_zero, mul_zero, add_zero] using s.tile_horizontal rank j hp

lemma Stair.tile_end (s : Stair) (rank : ℕ) (j : Fin s.count)
    {p : PlanePoint} (hp : p ∈ (s.tile rank j).closed) (hz : s.lastY ≤ p 1) :
    |p 0 - (s.lastX + 4 * rank)| ≤ |s.dx| + width := by
  have hj : j.val + 1 = s.count := by
    by_contra hn
    have h₂ := ((s.tile_mem rank j p).mp hp).2.2.2
    have hj₂ : (j.val : ℝ) + 2 ≤ s.count := by
      exact_mod_cast (show j.val + 2 ≤ s.count by omega)
    dsimp [Stair.lastY] at hz
    nlinarith [s.dy_pos]
  obtain ⟨h₁, h₂, -, -⟩ := (s.tile_mem rank j p).mp hp
  have hjeq : (s.count : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hj.symm
  have hmin : -|s.dx| ≤ min 0 s.dx - s.dx := by
    rcases le_total (0 : ℝ) s.dx with h | h
    · rw [min_eq_left h, abs_of_nonneg h]; linarith
    · rw [min_eq_right h]; linarith [abs_nonneg s.dx]
  have hmax : max 0 s.dx - s.dx ≤ |s.dx| := by
    rcases le_total (0 : ℝ) s.dx with h | h
    · rw [max_eq_right h]; linarith [abs_nonneg s.dx]
    · rw [max_eq_left h, abs_of_nonpos h]; linarith
  dsimp [Stair.lastX]
  rw [hjeq]
  apply abs_le.mpr
  constructor <;> nlinarith

lemma Stair.tile_join (s : Stair) (rank : ℕ) {j k : Fin s.count}
    (hjk : k.val = j.val + 1) : RectJoin (s.tile rank j) (s.tile rank k) := by
  apply RectJoin.of_overlap
  intro q
  have he : (k.val : ℝ) = (j.val : ℝ) + 1 := by exact_mod_cast hjk
  have hmin₀ := min_le_left (0 : ℝ) s.dx
  have hmin₁ := min_le_right (0 : ℝ) s.dx
  have hmax₀ := le_max_left (0 : ℝ) s.dx
  have hmax₁ := le_max_right (0 : ℝ) s.dx
  fin_cases q <;> dsimp [Stair.tile, rectangle] <;> rw [he] <;>
    constructor <;> nlinarith [width_pos, s.dy_pos]

lemma Stair.chain (s : Stair) (rank : ℕ) : RectChain (List.ofFn (s.tile rank)) := by
  apply RectChain.ofFn _ s.count_pos
  intro i hi
  let j : Fin s.count := ⟨i.val - 1, by omega⟩
  refine ⟨j, by dsimp [j]; omega, s.tile_join rank ?_⟩
  dsimp [j]
  omega

def Stair.profile (s : Stair) (rank : ℕ) : Profile :=
  profileOfChain (List.ofFn (s.tile rank)) (s.chain rank)

@[simp] lemma Stair.mem_profile (s : Stair) (rank : ℕ) (p : PlanePoint) :
    p ∈ (s.profile rank).carrier ↔ ∃ j, p ∈ (s.tile rank j).closed := by
  rw [Stair.profile, profileOfChain_carrier]
  change (∃ r ∈ List.ofFn (s.tile rank), p ∈ r.closed) ↔ _
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨r, ⟨j, rfl⟩, hp⟩
    exact ⟨j, hp⟩
  · rintro ⟨j, hp⟩
    exact ⟨s.tile rank j, ⟨j, rfl⟩, hp⟩

lemma Stair.profile_height (s : Stair) (rank : ℕ) {p : PlanePoint}
    (hp : p ∈ (s.profile rank).carrier) :
    s.c - s.dy / 4 ≤ p 1 ∧ p 1 ≤ s.lastY + s.dy / 4 := by
  obtain ⟨j, hp⟩ := (s.mem_profile rank p).mp hp
  exact s.tile_height rank j hp

lemma Stair.profile_start (s : Stair) (rank : ℕ) {p : PlanePoint}
    (hp : p ∈ (s.profile rank).carrier) (hz : p 1 ≤ s.c) :
    |p 0 - (s.a + 4 * rank)| ≤ |s.dx| + width := by
  obtain ⟨j, hp⟩ := (s.mem_profile rank p).mp hp
  exact s.tile_start rank j hp hz

lemma Stair.profile_end (s : Stair) (rank : ℕ) {p : PlanePoint}
    (hp : p ∈ (s.profile rank).carrier) (hz : s.lastY ≤ p 1) :
    |p 0 - (s.lastX + 4 * rank)| ≤ |s.dx| + width := by
  obtain ⟨j, hp⟩ := (s.mem_profile rank p).mp hp
  exact s.tile_end rank j hp hz

lemma Stair.common_height_indices (s : Stair) {i k : Fin s.count} {z : ℝ}
    (hi : s.c + s.dy * i.val - s.dy / 4 ≤ z ∧
      z ≤ s.c + s.dy * (i.val + 1) + s.dy / 4)
    (hk : s.c + s.dy * k.val - s.dy / 4 ≤ z ∧
      z ≤ s.c + s.dy * (k.val + 1) + s.dy / 4) :
    |(i.val : ℝ) - k.val| ≤ 1 := by
  have hik : i.val ≤ k.val + 1 := by
    by_contra hn
    have h : (k.val : ℝ) + 2 ≤ i.val := by exact_mod_cast (show k.val + 2 ≤ i.val by omega)
    nlinarith [s.dy_pos]
  have hki : k.val ≤ i.val + 1 := by
    by_contra hn
    have h : (i.val : ℝ) + 2 ≤ k.val := by exact_mod_cast (show i.val + 2 ≤ k.val by omega)
    nlinarith [s.dy_pos]
  have hik' : (i.val : ℝ) ≤ k.val + 1 := by exact_mod_cast hik
  have hki' : (k.val : ℝ) ≤ i.val + 1 := by exact_mod_cast hki
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma Stair.profiles_disjoint (s : Stair) {n : ℕ} {i k : Fin n} (hik : i ≠ k) :
    Disjoint (s.profile i.val).carrier (s.profile k.val).carrier := by
  rw [Set.disjoint_left]
  intro p hpi hpk
  obtain ⟨j, hj⟩ := (s.mem_profile i.val p).mp hpi
  obtain ⟨l, hl⟩ := (s.mem_profile k.val p).mp hpk
  have hjx := s.tile_horizontal i.val j hj
  have hlx := s.tile_horizontal k.val l hl
  have hjz := ((s.tile_mem i.val j p).mp hj).2.2
  have hlz := ((s.tile_mem k.val l p).mp hl).2.2
  have hjl := s.common_height_indices hjz hlz
  have hprod : |s.dx * ((j.val : ℝ) - l.val)| ≤ |s.dx| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hjl (abs_nonneg _)).trans_eq (mul_one _)
  have habs : |4 * (i.val : ℝ) - 4 * (k.val : ℝ)| ≤ 3 * |s.dx| + 2 * width := by
    obtain ⟨hjlo, hjhi⟩ := abs_le.mp hjx
    obtain ⟨hllo, hlhi⟩ := abs_le.mp hlx
    obtain ⟨hplo, hphi⟩ := abs_le.mp hprod
    apply abs_le.mpr
    constructor <;> nlinarith
  have hg := rank_gap hik
  norm_num [width] at habs
  linarith [s.dx_small]

def row (a z : ℝ) (rank : ℕ) : Rect :=
  rectangle (a + 4 * rank - width) (a + 4 * rank + width)
    (z - 3/2) (z + 3/2) (by linarith [width_pos]) (by linarith)

def box (b z : ℝ) : Rect :=
  rectangle (b - 1) (b + 1) (z - 1) (z + 1) (by linarith) (by linarith)

def gate (b z : ℝ) : Rect :=
  rectangle (b + 1/2) (b + 11/10) (z - 1/20) (z + 1/20)
    (by linarith) (by linarith)

def offset (b : ℝ) (rank : ℕ) : ℝ := b + 21/20 - 4 * rank

lemma mem_row (a z : ℝ) (rank : ℕ) (p : PlanePoint) :
    p ∈ (row a z rank).closed ↔
      |p 0 - (a + 4 * rank)| ≤ width ∧ z - 3/2 ≤ p 1 ∧ p 1 ≤ z + 3/2 := by
  simp only [row, mem_rectangle, abs_le]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨by linarith, by linarith⟩, h₃, h₄⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨by linarith, by linarith, h₃, h₄⟩

lemma mem_box (b z : ℝ) (p : PlanePoint) :
    p ∈ (box b z).closed ↔ |p 0 - b| ≤ 1 ∧ |p 1 - z| ≤ 1 := by
  simp only [box, mem_rectangle, abs_le]
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma mem_gate (b z : ℝ) (p : PlanePoint) :
    p ∈ (gate b z).closed ↔
      b + 1/2 ≤ p 0 ∧ p 0 ≤ b + 11/10 ∧ z - 1/20 ≤ p 1 ∧ p 1 ≤ z + 1/20 :=
  mem_rectangle _ _ _ _ _ _ p

lemma common_center_bound {p A B r t : ℝ}
    (hA : |p - A| ≤ r) (hB : |p - B| ≤ t) : |A - B| ≤ r + t := by
  obtain ⟨hA₁, hA₂⟩ := abs_le.mp hA
  obtain ⟨hB₁, hB₂⟩ := abs_le.mp hB
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma rows_disjoint (a z w : ℝ) {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    Disjoint (row a z i.val).closed (row a w j.val).closed := by
  rw [Set.disjoint_left]
  intro p hp hq
  have h := common_center_bound ((mem_row a z i.val p).mp hp).1
    ((mem_row a w j.val p).mp hq).1
  have he : (a + 4 * (i.val : ℝ)) - (a + 4 * j.val) = 4 * i.val - 4 * j.val := by ring
  rw [he] at h
  have := rank_gap hne
  norm_num [width] at h
  linarith

lemma row_box_disjoint (b z : ℝ) {n : ℕ} (host i : Fin n) :
    Disjoint (row (offset b host.val) z i.val).closed (box b z).closed := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hx := ((mem_row _ _ _ p).mp hp).1
  have hq := ((mem_box b z p).mp hq).1
  have hh := common_center_bound hx hq
  by_cases hi : i = host
  · subst i
    have he : offset b host.val + 4 * (host.val : ℝ) - b = 21/20 := by
      dsimp [offset]; ring
    rw [he] at hh
    norm_num [width] at hh
  · have hg := rank_gap hi
    have hdiff : |4 * (i.val : ℝ) - 4 * host.val| ≤
        |(offset b host.val + 4 * i.val) - b| + 21/20 := by
      have hlo := neg_abs_le ((offset b host.val + 4 * i.val) - b)
      have hhi := le_abs_self ((offset b host.val + 4 * i.val) - b)
      apply abs_le.mpr
      dsimp [offset] at *
      constructor <;> linarith
    norm_num [width] at hh
    linarith

lemma row_gate_disjoint (b z : ℝ) {n : ℕ} {host i : Fin n} (hi : i ≠ host) :
    Disjoint (row (offset b host.val) z i.val).closed (gate b z).closed := by
  rw [Set.disjoint_left]
  intro p hp hq
  obtain ⟨h₁, h₂, -, -⟩ := (mem_gate b z p).mp hq
  have hx : |p 0 - (offset b host.val + 4 * host.val)| ≤ 11/20 := by
    dsimp [offset]
    apply abs_le.mpr
    constructor <;> linarith
  have hh := common_center_bound ((mem_row _ _ _ p).mp hp).1 hx
  have he : (offset b host.val + 4 * (i.val : ℝ)) -
      (offset b host.val + 4 * host.val) = 4 * i.val - 4 * host.val := by ring
  rw [he] at hh
  have hg := rank_gap hi
  norm_num [width] at hh
  linarith

lemma row_gate_overlap (b z : ℝ) (host : ℕ) :
    (interior (row (offset b host) z host).closed ∩ interior (gate b z).closed).Nonempty := by
  refine ⟨![b + 21/20, z], ?_, ?_⟩
  · rw [row, interior_rectangle]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    dsimp [offset]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [width] <;> linarith
  · rw [gate, interior_rectangle]
    norm_num <;> linarith

lemma Stair.start_interior (s : Stair) (rank : ℕ) :
    ![s.a + 4 * rank, s.c - s.dy / 8] ∈ interior (s.profile rank).carrier := by
  let j : Fin s.count := ⟨0, s.count_pos⟩
  apply interior_mono (show (s.tile rank j).closed ⊆ (s.profile rank).carrier from
    fun p hp => (s.mem_profile rank p).mpr ⟨j, hp⟩)
  rw [Stair.tile, interior_rectangle]
  have hmin := min_le_left (0 : ℝ) s.dx
  have hmax := le_max_left (0 : ℝ) s.dx
  simp only [j, Fin.val_mk, Nat.cast_zero, mul_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [width_pos, s.dy_pos]

lemma Stair.end_interior (s : Stair) (rank : ℕ) :
    ![s.lastX + 4 * rank, s.lastY + s.dy / 8] ∈ interior (s.profile rank).carrier := by
  let j : Fin s.count := ⟨s.count - 1, by have := s.count_pos; omega⟩
  have hj : (j.val : ℝ) + 1 = s.count := by
    exact_mod_cast (show j.val + 1 = s.count by
      have := s.count_pos
      dsimp [j]
      omega)
  apply interior_mono (show (s.tile rank j).closed ⊆ (s.profile rank).carrier from
    fun p hp => (s.mem_profile rank p).mpr ⟨j, hp⟩)
  rw [Stair.tile, interior_rectangle]
  have hmin := min_le_right (0 : ℝ) s.dx
  have hmax := le_max_right (0 : ℝ) s.dx
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  dsimp [Stair.lastX, Stair.lastY]
  simp only [← hj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [width_pos, s.dy_pos]

/-- The current top row is retained as actual material; only that thin
ranked row is present near the top. This is the induction invariant. -/
structure Family {m n : ℕ} (lab : Fin m → Fin n) (b Z : Fin m → ℝ) (a t : ℝ) where
  profiles : Fin n → Profile
  separated : ∀ i j, i ≠ j → Disjoint (profiles i).carrier (profiles j).carrier
  gates : ∀ e, (gate (b e) (Z e)).closed ⊆ (profiles (lab e)).carrier
  box_control : ∀ i e p, p ∈ (profiles i).carrier → p ∈ (box (b e) (Z e)).closed →
    i = lab e ∧ p ∈ (gate (b e) (Z e)).closed
  below : ∀ e, Z e ≤ t
  upper : ∀ i p, p ∈ (profiles i).carrier → p 1 ≤ t + 3/2
  top : ∀ i p, p ∈ (profiles i).carrier → t + 1 ≤ p 1 →
    |p 0 - (a + 4 * i.val)| ≤ width
  anchor : ∀ i, (row a t i.val).closed ⊆ (profiles i).carrier

lemma fin_split {m : ℕ} (e : Fin (m + 1)) :
    e = Fin.last m ∨ ∃ j : Fin m, e = j.castSucc := by
  by_cases he : e.val = m
  · exact Or.inl (Fin.ext he)
  · exact Or.inr ⟨⟨e.val, by omega⟩, Fin.ext rfl⟩

def Family.empty {n : ℕ} (lab : Fin 0 → Fin n) (b Z : Fin 0 → ℝ) (a t : ℝ) :
    Family lab b Z a t where
  profiles i := GlueGeom.rectangleProfile (row a t i.val)
  separated i j h := by simpa only [GlueGeom.rectangleProfile_carrier] using rows_disjoint a t t h
  gates e := Fin.elim0 e
  box_control _ e := Fin.elim0 e
  below e := Fin.elim0 e
  upper i p hp := ((mem_row a t i.val p).mp (by simpa using hp)).2.2
  top i p hp _ := ((mem_row a t i.val p).mp (by simpa using hp)).1
  anchor i := by simp only [GlueGeom.rectangleProfile_carrier]; exact Set.Subset.rfl

@[irreducible] def withGate {n : ℕ} (P : Fin n → Profile) (host : Fin n) (G : Profile)
    (hoverlap : (interior (P host).carrier ∩ interior G.carrier).Nonempty)
    (i : Fin n) : Profile :=
  if i = host then GlueGeom.mergeProfiles (P host) G hoverlap
  else P i

lemma mem_withGate {n : ℕ} (P : Fin n → Profile) (host : Fin n) (G : Profile)
    (hoverlap : (interior (P host).carrier ∩ interior G.carrier).Nonempty)
    (i : Fin n) (p : PlanePoint) :
    p ∈ (withGate P host G hoverlap i).carrier ↔
      p ∈ (P i).carrier ∨ (i = host ∧ p ∈ G.carrier) := by
  by_cases hi : i = host
  · simp [withGate, hi, GlueGeom.mergeProfiles_carrier]
  · simp [withGate, hi]

lemma withGate_separated {n : ℕ} (P : Fin n → Profile) (host : Fin n) (G : Profile)
    (hoverlap : (interior (P host).carrier ∩ interior G.carrier).Nonempty)
    (hsep : ∀ i j, i ≠ j → Disjoint (P i).carrier (P j).carrier)
    (hforeign : ∀ i, i ≠ host → Disjoint (P i).carrier G.carrier) :
    ∀ i j, i ≠ j →
      Disjoint (withGate P host G hoverlap i).carrier (withGate P host G hoverlap j).carrier := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hp hq
  rw [mem_withGate] at hp hq
  rcases hp with hp | ⟨hi, hp⟩ <;> rcases hq with hq | ⟨hj, hq⟩
  · exact Set.disjoint_left.mp (hsep i j hij) hp hq
  · subst j
    exact Set.disjoint_left.mp (hforeign i hij) hp hq
  · subst i
    exact Set.disjoint_left.mp (hforeign j hij.symm) hq hp
  · exact hij (hi.trans hj.symm)

theorem Family.extend {m n : ℕ} {lab : Fin (m + 1) → Fin n}
    {b Z : Fin (m + 1) → ℝ} {a t : ℝ}
    (F : Family (fun e : Fin m => lab e.castSucc)
      (fun e : Fin m => b e.castSucc) (fun e : Fin m => Z e.castSucc) a t)
    (hgap : t + 4 < Z (Fin.last m)) :
    Nonempty (Family lab b Z
      (offset (b (Fin.last m)) (lab (Fin.last m)).val) (Z (Fin.last m))) := by
  let host := lab (Fin.last m)
  let b₁ := b (Fin.last m)
  let z₁ := Z (Fin.last m)
  let a₁ := offset b₁ host.val
  have hgap' : t + 4 < z₁ := hgap
  obtain ⟨s, ha, hc, hb, hd⟩ := exists_stair a a₁ (t + 3/2) (z₁ - 3/2) (by linarith)
  have startMeet (i : Fin n) :
      (interior (F.profiles i).carrier ∩ interior (s.profile i.val).carrier).Nonempty := by
    refine ⟨![s.a + 4 * i.val, s.c - s.dy / 8], ?_, s.start_interior i.val⟩
    apply interior_mono (F.anchor i)
    rw [row, interior_rectangle]
    simp only [ha, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [width_pos, s.dy_pos, s.dy_small]
  let P (i : Fin n) := GlueGeom.mergeProfiles (F.profiles i) (s.profile i.val) (startMeet i)
  have endMeet (i : Fin n) :
      (interior (P i).carrier ∩ interior (row a₁ z₁ i.val).closed).Nonempty := by
    refine ⟨![s.lastX + 4 * i.val, s.lastY + s.dy / 8], ?_, ?_⟩
    · apply interior_mono (show (s.profile i.val).carrier ⊆ (P i).carrier by
        change (s.profile i.val).carrier ⊆ (GlueGeom.mergeProfiles _ _ _).carrier
        rw [GlueGeom.mergeProfiles_carrier]; exact Set.subset_union_right)
      exact s.end_interior i.val
    · rw [row, interior_rectangle]
      simp only [hb, hd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [width_pos, s.dy_pos, s.dy_small]
  let Q (i : Fin n) := GlueGeom.mergeProfiles (P i)
    (GlueGeom.rectangleProfile (row a₁ z₁ i.val)) (by simpa using endMeet i)
  have memQ (i : Fin n) (p : PlanePoint) :
      p ∈ (Q i).carrier ↔
      (p ∈ (F.profiles i).carrier ∨ p ∈ (s.profile i.val).carrier) ∨
        p ∈ (row a₁ z₁ i.val).closed := by
    simp only [Q, P, GlueGeom.mergeProfiles_carrier, GlueGeom.rectangleProfile_carrier,
      Set.mem_union]
  have hrow (i : Fin n) : (row a₁ z₁ i.val).closed ⊆ (Q i).carrier :=
    fun p hp => (memQ i p).mpr (Or.inr hp)
  have oldStair {i j : Fin n} (hij : i ≠ j) :
      Disjoint (F.profiles i).carrier (s.profile j.val).carrier := by
    rw [Set.disjoint_left]
    intro p hp hq
    have hpz := F.upper i p hp
    have hqz := (s.profile_height j.val hq).1
    rw [hc] at hqz
    have hpt := F.top i p hp (by linarith [s.dy_small])
    have hqt := s.profile_start j.val hq (by rw [hc]; exact hpz)
    rw [ha] at hqt
    have hh := common_center_bound hpt hqt
    have he : (a + 4 * (i.val : ℝ)) - (a + 4 * j.val) = 4 * i.val - 4 * j.val := by ring
    rw [he] at hh
    have hg := rank_gap hij
    norm_num [width] at hh
    linarith [s.dx_small]
  have oldRow (i j : Fin n) :
      Disjoint (F.profiles i).carrier (row a₁ z₁ j.val).closed := by
    rw [Set.disjoint_left]
    intro p hp hq
    have := F.upper i p hp
    have := ((mem_row a₁ z₁ j.val p).mp hq).2.1
    linarith
  have stairRow {i j : Fin n} (hij : i ≠ j) :
      Disjoint (s.profile i.val).carrier (row a₁ z₁ j.val).closed := by
    rw [Set.disjoint_left]
    intro p hp hq
    obtain ⟨hqx, hqz, -⟩ := (mem_row a₁ z₁ j.val p).mp hq
    have hpx := s.profile_end i.val hp (by rw [hd]; exact hqz)
    rw [hb] at hpx
    have hh := common_center_bound hpx hqx
    have he : (a₁ + 4 * (i.val : ℝ)) - (a₁ + 4 * j.val) = 4 * i.val - 4 * j.val := by ring
    rw [he] at hh
    have hg := rank_gap hij
    norm_num [width] at hh
    linarith [s.dx_small]
  have Qsep (i j : Fin n) (hij : i ≠ j) : Disjoint (Q i).carrier (Q j).carrier := by
    rw [Set.disjoint_left]
    intro p hp hq
    rw [memQ] at hp hq
    rcases hp with (hp | hp) | hp <;> rcases hq with (hq | hq) | hq
    · exact Set.disjoint_left.mp (F.separated i j hij) hp hq
    · exact Set.disjoint_left.mp (oldStair hij) hp hq
    · exact Set.disjoint_left.mp (oldRow i j) hp hq
    · exact Set.disjoint_left.mp (oldStair hij.symm) hq hp
    · exact Set.disjoint_left.mp (s.profiles_disjoint hij) hp hq
    · exact Set.disjoint_left.mp (stairRow hij) hp hq
    · exact Set.disjoint_left.mp (oldRow j i) hq hp
    · exact Set.disjoint_left.mp (stairRow hij.symm) hq hp
    · exact Set.disjoint_left.mp (rows_disjoint a₁ z₁ z₁ hij) hp hq
  have Qgate (i : Fin n) (hi : i ≠ host) : Disjoint (Q i).carrier (gate b₁ z₁).closed := by
    rw [Set.disjoint_left]
    intro p hp hq
    have hqz := ((mem_gate b₁ z₁ p).mp hq).2.2.1
    rcases (memQ i p).mp hp with (hp | hp) | hp
    · have := F.upper i p hp
      linarith
    · have h := (s.profile_height i.val hp).2
      rw [hd] at h
      linarith [s.dy_small]
    · exact Set.disjoint_left.mp (row_gate_disjoint b₁ z₁ hi) hp hq
  have gateMeet : (interior (Q host).carrier ∩
      interior (GlueGeom.rectangleProfile (gate b₁ z₁)).carrier).Nonempty := by
    obtain ⟨p, hp, hg⟩ := row_gate_overlap b₁ z₁ host.val
    exact ⟨p, interior_mono (hrow host) hp, by simpa only [GlueGeom.rectangleProfile_carrier] using hg⟩
  let C := withGate Q host (GlueGeom.rectangleProfile (gate b₁ z₁)) gateMeet
  have memC (i : Fin n) (p : PlanePoint) :
      p ∈ (C i).carrier ↔
      ((p ∈ (F.profiles i).carrier ∨ p ∈ (s.profile i.val).carrier) ∨
        p ∈ (row a₁ z₁ i.val).closed) ∨
      (i = host ∧ p ∈ (gate b₁ z₁).closed) := by
    dsimp only [C]
    rw [mem_withGate, memQ, GlueGeom.rectangleProfile_carrier]
  refine ⟨{ profiles := C,
            separated := withGate_separated Q host (GlueGeom.rectangleProfile (gate b₁ z₁))
              gateMeet Qsep (by simpa only [GlueGeom.rectangleProfile_carrier] using Qgate),
            gates := ?_,
            box_control := ?_,
            below := ?_,
            upper := ?_,
            top := ?_,
            anchor := ?_ }⟩
  · intro e p hp
    rcases fin_split e with rfl | ⟨e, rfl⟩
    · exact (memC host p).mpr (Or.inr ⟨rfl, hp⟩)
    · exact (memC _ p).mpr (Or.inl (Or.inl (Or.inl (F.gates e hp))))
  · intro i e p hp hq
    have hqz := (abs_le.mp ((mem_box (b e) (Z e) p).mp hq).2)
    rcases fin_split e with rfl | ⟨e, rfl⟩
    · rcases (memC i p).mp hp with ((hp | hp) | hp) | ⟨hi, hp⟩
      · have := F.upper i p hp
        change -(1 : ℝ) ≤ p 1 - z₁ ∧ p 1 - z₁ ≤ 1 at hqz
        exfalso; linarith
      · have h := (s.profile_height i.val hp).2
        rw [hd] at h
        change -(1 : ℝ) ≤ p 1 - z₁ ∧ p 1 - z₁ ≤ 1 at hqz
        exfalso; linarith [s.dy_small]
      · exact (Set.disjoint_left.mp (row_box_disjoint b₁ z₁ host i) hp hq).elim
      · exact ⟨hi, hp⟩
    · rcases (memC i p).mp hp with ((hp | hp) | hp) | ⟨-, hp⟩
      · exact F.box_control i e p hp hq
      · have h := (s.profile_height i.val hp).1
        rw [hc] at h
        have := F.below e
        exfalso; linarith [s.dy_small]
      · have h := ((mem_row a₁ z₁ i.val p).mp hp).2.1
        have := F.below e
        exfalso; linarith
      · have h := ((mem_gate b₁ z₁ p).mp hp).2.2.1
        have := F.below e
        exfalso; linarith
  · intro e
    rcases fin_split e with rfl | ⟨e, rfl⟩
    · exact le_rfl
    · have := F.below e
      linarith
  · intro i p hp
    rcases (memC i p).mp hp with ((hp | hp) | hp) | ⟨-, hp⟩
    · have := F.upper i p hp; linarith
    · have h := (s.profile_height i.val hp).2
      rw [hd] at h
      linarith [s.dy_small]
    · exact ((mem_row a₁ z₁ i.val p).mp hp).2.2
    · have := ((mem_gate b₁ z₁ p).mp hp).2.2.2
      linarith
  · intro i p hp hz
    rcases (memC i p).mp hp with ((hp | hp) | hp) | ⟨-, hp⟩
    · have := F.upper i p hp; exfalso; linarith
    · have h := (s.profile_height i.val hp).2
      rw [hd] at h
      exfalso; linarith [s.dy_small]
    · exact ((mem_row a₁ z₁ i.val p).mp hp).1
    · have := ((mem_gate b₁ z₁ p).mp hp).2.2.2
      exfalso; linarith
  · intro i p hp
    exact (memC i p).mpr (Or.inl (Or.inr hp))

private theorem exists_family_aux {n : ℕ} (m : ℕ)
    (lab : Fin m → Fin n) (b Z : Fin m → ℝ) (a₀ t₀ : ℝ)
    (hbase : ∀ e, t₀ + 4 < Z e)
    (hZ : ∀ e f, e < f → Z e + 4 < Z f) :
    ∃ a t, Nonempty (Family lab b Z a t) ∧
      (m = 0 → a = a₀ ∧ t = t₀) ∧
      (∀ e : Fin m, e.val + 1 = m → a = offset (b e) (lab e).val ∧ t = Z e) := by
  induction m with
  | zero =>
    exact ⟨a₀, t₀, ⟨Family.empty lab b Z a₀ t₀⟩, fun _ => ⟨rfl, rfl⟩,
      fun e => Fin.elim0 e⟩
  | succ m ih =>
    obtain ⟨a, t, ⟨F⟩, hempty, hlast⟩ := ih
      (fun e : Fin m => lab e.castSucc)
      (fun e : Fin m => b e.castSucc)
      (fun e : Fin m => Z e.castSucc)
      (fun e => hbase e.castSucc)
      (fun e f hef => hZ e.castSucc f.castSucc hef)
    have hgap : t + 4 < Z (Fin.last m) := by
      by_cases hm : m = 0
      · rw [(hempty hm).2]
        exact hbase (Fin.last m)
      · let e : Fin m := ⟨m - 1, by omega⟩
        have he : e.val + 1 = m := by dsimp [e]; omega
        rw [(hlast e he).2]
        apply hZ e.castSucc (Fin.last m)
        change e.val < m
        exact e.isLt
    obtain ⟨F'⟩ := F.extend hgap
    refine ⟨offset (b (Fin.last m)) (lab (Fin.last m)).val, Z (Fin.last m),
      ⟨F'⟩, ?_, ?_⟩
    · intro hm
      omega
    · intro e he
      have heq : e = Fin.last m := Fin.ext (by simpa using Nat.add_right_cancel he)
      subst e
      exact ⟨rfl, rfl⟩

/-- Unconditional actual-profile routing for arbitrary labels in separated
height windows. The prescribed gate is included verbatim; no protection box
is filled. The fourth conclusion is stronger than the required buffer bound. -/
theorem exists_profiles {m n : ℕ} (hm : 0 < m)
    (lab : Fin m → Fin n) (b Z : Fin m → ℝ)
    (hZ : ∀ e f, e < f → Z e + 4 < Z f) :
    ∃ C : Fin n → Profile,
      (∀ e, (gate (b e) (Z e)).closed ⊆ (C (lab e)).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier) ∧
      (∀ i e, i ≠ lab e → Disjoint (C i).carrier (box (b e) (Z e)).closed) ∧
      (∀ i e p, p ∈ (C i).carrier → p ∈ (box (b e) (Z e)).closed →
        i = lab e ∧ p ∈ (gate (b e) (Z e)).closed) ∧
      (∀ i e p, p ∈ (C i).carrier → p ∈ (box (b e) (Z e)).closed →
        b e + 1/2 ≤ p 0 ∧ |p 1 - Z e| ≤ 1/10) := by
  let e₀ : Fin m := ⟨0, hm⟩
  have hbase : ∀ e, (Z e₀ - 10) + 4 < Z e := by
    intro e
    by_cases he : e = e₀
    · subst e; linarith
    · have hlt : e₀ < e := by
        change 0 < e.val
        have hne : e.val ≠ 0 := fun hz => he (Fin.ext hz)
        omega
      have := hZ e₀ e hlt
      linarith
  obtain ⟨a, t, ⟨F⟩, -, -⟩ := exists_family_aux m lab b Z 0 (Z e₀ - 10) hbase hZ
  refine ⟨F.profiles, F.gates, F.separated, ?_, F.box_control, ?_⟩
  · intro i e hie
    rw [Set.disjoint_left]
    intro p hp hq
    exact hie (F.box_control i e p hp hq).1
  · intro i e p hp hq
    obtain ⟨-, hg⟩ := F.box_control i e p hp hq
    obtain ⟨h₁, -, h₃, h₄⟩ := (mem_gate (b e) (Z e) p).mp hg
    refine ⟨h₁, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith

#print axioms exists_stair
#print axioms Stair.profiles_disjoint
#print axioms Family.extend
#print axioms exists_profiles

end
end Conj1.BlockTwoNormalCycle.Routing
