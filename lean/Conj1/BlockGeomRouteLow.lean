import Mathlib
import Conj1.Routing
import Conj1.BlockGeomWindows

/-!
# Low-band L channels with freely chosen bus slots

Distinct actual XY heights permit distinct poles in one narrow interval,
even when the original support coordinates repeat. Higher terminals have
farther-left poles. All virtual holes remain protection sets, not material.
-/

namespace Conj1
namespace BlockGeom
namespace RouteLow

noncomputable section

def channelWidth (N : ℕ) : ℝ := 1 / (1000*((N : ℝ)+1))

def pole (base : ℝ) (N k : ℕ) : ℝ := base-19-((k : ℝ)+1)/((N : ℝ)+1)

theorem channelWidth_bounds (N : ℕ) : 0 < channelWidth N ∧ channelWidth N ≤ 1/1000 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold channelWidth
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 1000)).mpr
    nlinarith

theorem pole_bounds (base : ℝ) {N k : ℕ} (hk : k < N) :
    base-20 < pole base N k ∧ pole base N k < base-19 := by
  have hN : (0 : ℝ) < (N : ℝ)+1 := by positivity
  have hk0 : (0 : ℝ) < (k : ℝ)+1 := by positivity
  have hkN : (k : ℝ)+1 < (N : ℝ)+1 := by
    exact_mod_cast (Nat.add_lt_add_right hk 1)
  have hp := div_pos hk0 hN
  have hq : ((k : ℝ)+1)/((N : ℝ)+1) < 1 := (div_lt_one hN).mpr hkN
  unfold pole
  constructor <;> linarith

theorem poles_reverse_separated (base : ℝ) {N k l : ℕ} (hkl : k < l) :
    pole base N l+2*channelWidth N < pole base N k := by
  have hN : (0 : ℝ) < (N : ℝ)+1 := by positivity
  have hkl' : (k : ℝ)+1 ≤ l := by exact_mod_cast hkl
  have hs : 0 < 1/((N : ℝ)+1) := div_pos one_pos hN
  have hd : ((k : ℝ)+1)/((N : ℝ)+1) + 1/((N : ℝ)+1) ≤
      ((l : ℝ)+1)/((N : ℝ)+1) := by
    rw [← add_div]
    exact (div_le_div_iff_of_pos_right hN).mpr (by linarith)
  have hw : channelWidth N = (1/((N : ℝ)+1))/1000 := by
    unfold channelWidth
    rw [div_div]
    ring
  unfold pole
  rw [hw]
  linarith

structure Terminal where
  pole : ℝ
  gateX : ℝ
  level : ℝ
  radius : ℝ
  length : ℝ
  finite : Prop

def Terminal.lead (d : Terminal) (w Y : ℝ) : Set (ℝ × ℝ) :=
  Routing.lLead (fun _ : Fin 1 => d.pole) (fun _ => d.gateX)
    (fun _ => d.level) w Y 0

def Terminal.obstacle (d : Terminal) (w : ℝ) : Set (ℝ × ℝ) :=
  Routing.tOb (fun _ : Fin 1 => False) (fun _ => d.finite)
    (fun _ => d.pole) (fun _ => d.gateX) (fun _ => d.level)
    (fun _ => d.radius) (fun _ => d.length) w 0

def Terminal.package (d : Terminal) (w Y : ℝ) : Set (ℝ × ℝ) :=
  d.lead w Y ∪ d.obstacle w

theorem Terminal.mem_package (d : Terminal) (w Y : ℝ) (p : ℝ × ℝ) :
    p ∈ d.package w Y ↔
      (d.pole-w ≤ p.1 ∧ p.1 ≤ d.pole+w ∧ Y ≤ p.2 ∧ p.2 ≤ d.level+w) ∨
      (d.pole-w ≤ p.1 ∧ p.1 ≤ d.gateX ∧ d.level-w ≤ p.2 ∧ p.2 ≤ d.level+w) ∨
      (d.gateX ≤ p.1 ∧ (d.finite → p.1 ≤ d.gateX+d.length) ∧
        d.level-d.radius ≤ p.2 ∧ p.2 ≤ d.level+d.radius) := by
  simp only [Terminal.package, Terminal.lead, Terminal.obstacle,
    Routing.lLead, Routing.tOb, Set.mem_union, Routing.mem_rect, Set.mem_setOf_eq,
    false_and, not_false_eq_true, true_and, false_or]
  exact or_assoc

/-- This proof covers both finite XY holes and the unbounded macro strips. -/
theorem Terminal.packages_disjoint (d e : Terminal) {w Y : ℝ}
    (hw : 0 ≤ w) (hdr : w ≤ d.radius) (her : w ≤ e.radius)
    (hslots : d.pole+2*w < e.pole)
    (hleftD : e.pole+w < d.gateX) (hleftE : d.pole+w < e.gateX)
    (hlevels : e.level+e.radius+2*w < d.level-d.radius) :
    Disjoint (d.package w Y) (e.package w Y) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  rw [d.mem_package] at hp
  rw [e.mem_package] at hq
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq
  · linarith [hp.2.1, hq.1]
  · linarith [hp.2.1, hq.1]
  · linarith [hp.2.1, hq.1]
  · linarith [hp.2.2.1, hq.2.2.2]
  · linarith [hp.2.2.1, hq.2.2.2]
  · linarith [hp.2.2.1, hq.2.2.2]
  · linarith [hp.1, hq.2.1]
  · linarith [hp.2.2.1, hq.2.2.2]
  · linarith [hp.2.2.1, hq.2.2.2]

def pairIndex {N : ℕ} (i j : Fin N) : ℕ := N*j.val+i.val

theorem pairIndex_lt {N : ℕ} (i j : Fin N) : pairIndex i j < N*N := by
  have hi := i.isLt
  have hj : j.val+1 ≤ N := j.isLt
  have hm := Nat.mul_le_mul_left N hj
  unfold pairIndex
  nlinarith

theorem pairIndex_lt_iff {N : ℕ} (i j k l : Fin N) :
    pairIndex i j < pairIndex k l ↔ j < l ∨ (j = l ∧ i < k) := by
  have hi := i.isLt
  have hk := k.isLt
  unfold pairIndex
  constructor
  · intro h
    rcases lt_trichotomy j l with hj | hj | hj
    · exact Or.inl hj
    · subst l
      exact Or.inr ⟨rfl, by change i.val < k.val; omega⟩
    · have hm := Nat.mul_le_mul_left N (show l.val+1 ≤ j.val from hj)
      exfalso
      nlinarith
  · rintro (hj | ⟨rfl, hik⟩)
    · have hm := Nat.mul_le_mul_left N (show j.val+1 ≤ l.val from hj)
      nlinarith
    · have hik' : i.val < k.val := hik
      omega

theorem pairIndex_injective {N : ℕ} :
    Function.Injective (fun p : Fin N × Fin N => pairIndex p.1 p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  have hnot := not_lt.mpr he.ge
  have hnot' := not_lt.mpr he.le
  rw [pairIndex_lt_iff] at hnot hnot'
  have hj : j = l := by
    rcases lt_trichotomy j l with h | h | h
    · exact (hnot (Or.inl h)).elim
    · exact h
    · exact (hnot' (Or.inl h)).elim
  subst l
  have hi : i = k := by
    rcases lt_trichotomy i k with h | h | h
    · exact (hnot (Or.inr ⟨rfl,h⟩)).elim
    · exact h
    · exact (hnot' (Or.inr ⟨rfl,h⟩)).elim
  subst k
  rfl

theorem height_increases_ten (cMin : ℝ) {N : ℕ} (i j k l : Fin N)
    (h : pairIndex i j < pairIndex k l) :
    xyPairHeight cMin i j+10 ≤ xyPairHeight cMin k l := by
  rcases (pairIndex_lt_iff i j k l).mp h with hj | ⟨rfl,hik⟩
  · have hgap : (j.val : ℝ)+1 ≤ l.val := by exact_mod_cast hj
    have hi : (i.val : ℝ)+1 ≤ N := by exact_mod_cast i.isLt
    have hk : (0 : ℝ) ≤ k.val := Nat.cast_nonneg k.val
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hm := mul_nonneg (show (0 : ℝ) ≤ (N : ℝ)+1 by linarith)
      (show (0 : ℝ) ≤ (l.val : ℝ)-j.val-1 by linarith)
    unfold xyPairHeight xyBandBase
    nlinarith
  · have hgap : (i.val : ℝ)+1 ≤ k.val := by exact_mod_cast hik
    unfold xyPairHeight
    linarith

/-- Literal left virtual hole of an XY port. The true right gate will be
attached by the already verified six-rectangle hook. -/
def xyTerminal (base cMin b : ℝ) {N : ℕ} (i j : Fin N) : Terminal where
  pole := pole base (N*N) (pairIndex i j)
  gateX := b-2
  level := xyPairHeight cMin i j
  radius := 2
  length := 4
  finite := True

theorem xy_packages_disjoint (base cMin b d : ℝ) {N : ℕ}
    (i j k l : Fin N) (hb : base ≤ b) (hd : base ≤ d)
    (hne : (i,j) ≠ (k,l)) (Y : ℝ) :
    Disjoint ((xyTerminal base cMin b i j).package (channelWidth (N*N)) Y)
      ((xyTerminal base cMin d k l).package (channelWidth (N*N)) Y) := by
  have hi := pole_bounds base (pairIndex_lt i j)
  have hk := pole_bounds base (pairIndex_lt k l)
  have hw := channelWidth_bounds (N*N)
  have hne' : pairIndex i j ≠ pairIndex k l := fun he => hne (pairIndex_injective he)
  rcases lt_or_gt_of_ne hne' with hh | hh
  · apply Disjoint.symm
    apply Terminal.packages_disjoint _ _ hw.1.le (by dsimp [xyTerminal]; linarith [hw.2])
      (by dsimp [xyTerminal]; linarith [hw.2])
    · exact poles_reverse_separated base hh
    · change pole base (N*N) (pairIndex i j)+channelWidth (N*N) < d-2
      linarith [hi.2, hw.2]
    · change pole base (N*N) (pairIndex k l)+channelWidth (N*N) < b-2
      linarith [hk.2, hw.2]
    · have hg := height_increases_ten cMin i j k l hh
      change xyPairHeight cMin i j+2+2*channelWidth (N*N) < xyPairHeight cMin k l-2
      linarith [hw.2]
  · apply Terminal.packages_disjoint _ _ hw.1.le (by dsimp [xyTerminal]; linarith [hw.2])
      (by dsimp [xyTerminal]; linarith [hw.2])
    · exact poles_reverse_separated base hh
    · change pole base (N*N) (pairIndex k l)+channelWidth (N*N) < b-2
      linarith [hk.2, hw.2]
    · change pole base (N*N) (pairIndex i j)+channelWidth (N*N) < d-2
      linarith [hi.2, hw.2]
    · have hg := height_increases_ten cMin k l i j hh
      change xyPairHeight cMin k l+2+2*channelWidth (N*N) < xyPairHeight cMin i j-2
      linarith [hw.2]

theorem channelWidth_antitone {M N : ℕ} (hMN : M ≤ N) :
    channelWidth N ≤ channelWidth M := by
  have hm : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmn : (M : ℝ) ≤ N := by exact_mod_cast hMN
  unfold channelWidth
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem xy_package_right (base cMin b : ℝ) {N : ℕ} (i j : Fin N)
    (hb : base ≤ b) (Y : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ (xyTerminal base cMin b i j).package (channelWidth (N*N)) Y) :
    base-21 < p.1 := by
  have hi := pole_bounds base (pairIndex_lt i j)
  have hw := channelWidth_bounds (N*N)
  rw [Terminal.mem_package] at hp
  rcases hp with hp | hp | hp <;>
    dsimp only [xyTerminal] at hp <;> linarith [hp.1,hi.1,hw.2]

/-- A whole macro is a right boundary strip; its actual finite material
fits in this larger protection strip. No filled strip becomes material. -/
def macroTerminal (base cMin : ℝ) {N : ℕ} (j : Fin N) : Terminal where
  pole := pole base N j.val
  gateX := base-2-1/5
  level := xyBandBase cMin N N j+8
  radius := 10*(N : ℝ)+2
  length := 0
  finite := False

theorem macro_package_right (base cMin : ℝ) {N : ℕ} (j : Fin N)
    (Y : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ (macroTerminal base cMin j).package (channelWidth (N*N)) Y) :
    base-21 < p.1 := by
  have hi := pole_bounds base j.isLt
  have hw := channelWidth_bounds (N*N)
  rw [Terminal.mem_package] at hp
  rcases hp with hp | hp | hp <;>
    dsimp only [macroTerminal] at hp <;> linarith [hp.1,hi.1,hw.2]

#print axioms Terminal.packages_disjoint
#print axioms height_increases_ten
#print axioms xy_packages_disjoint
#print axioms xy_package_right
#print axioms macro_package_right

end
end RouteLow
end BlockGeom
end Conj1
