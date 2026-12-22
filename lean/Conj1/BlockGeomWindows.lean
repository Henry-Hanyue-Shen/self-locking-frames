import Mathlib
import Conj1.BlockGeomCapAssembly
import Conj1.BlockGeomXY

/-!
# Fixed private windows and root-strip separation

Every margin follows from the actual macro indices. Supports may repeat and
ordinary cap heights may lie above or below the key. These are layout facts
for the route construction and material exclusions, not an assumed routing.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

def privateCenter (base : ℝ) (N depth label : ℕ) : ℝ :=
  capOrigin base (macroWidth N) depth + 10*((label : ℝ)+1)

theorem privateCenter_inside (base : ℝ) {N k i : ℕ} (hi : i < N) :
    capOrigin base (macroWidth N) k < privateCenter base N k i - 1 ∧
    privateCenter base N k i + 1 < capOrigin base (macroWidth N) k + macroWidth N :=
  private_band_inside hi _

theorem privateCenter_far_left (base : ℝ) {N k i : ℕ} (hi : i < N) :
    privateCenter base N k i + 2 < base - 80 := by
  have hrow := (privateCenter_inside base (k := k) hi).2
  have hleft := capOrigin_far_left (base := base) (macroWidth_pos N)
    (show (0 : ℝ) ≤ (k : ℝ) by positivity)
  linarith

theorem macro_origin_margin (base : ℝ) {N k l : ℕ} (hkl : k < l) :
    capOrigin base (macroWidth N) l + macroWidth N + 10 <
      capOrigin base (macroWidth N) k := by
  have hkl' : (k : ℝ)+1 ≤ l := by exact_mod_cast (Nat.add_one_le_iff.mpr hkl)
  have hw : (100 : ℝ) ≤ macroWidth N := by
    unfold macroWidth
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hmul := mul_le_mul_of_nonneg_left hkl' (macroWidth_pos N).le
  unfold capOrigin
  nlinarith

/-- Distinct depth/label pairs have disjoint closed width-four buffers. -/
theorem privateCenter_separated (base : ℝ) {N k l i j : ℕ}
    (hi : i < N) (hj : j < N) (hne : k ≠ l ∨ i ≠ j) :
    privateCenter base N k i + 4 < privateCenter base N l j ∨
      privateCenter base N l j + 4 < privateCenter base N k i := by
  by_cases hkl : k = l
  · subst l
    have hij : i ≠ j := hne.resolve_left (by simp)
    rcases lt_or_gt_of_ne hij with hij | hji
    · left
      have hr : (i : ℝ)+1 ≤ j := by exact_mod_cast (Nat.add_one_le_iff.mpr hij)
      unfold privateCenter
      linarith
    · right
      have hr : (j : ℝ)+1 ≤ i := by exact_mod_cast (Nat.add_one_le_iff.mpr hji)
      unfold privateCenter
      linarith
  · rcases lt_or_gt_of_ne hkl with hkl | hlk
    · right
      have h1 := (privateCenter_inside base (k := l) hj).2
      have h2 := macro_origin_margin (N := N) base hkl
      have h3 := (privateCenter_inside base (k := k) hi).1
      linarith
    · left
      have h1 := (privateCenter_inside base (k := k) hi).2
      have h2 := macro_origin_margin (N := N) base hlk
      have h3 := (privateCenter_inside base (k := l) hj).1
      linarith

def privateBuffer (row support : ℝ) : Rect :=
  rectangle (row-2) (row+2) (support-2) (support+2) (by linarith) (by linarith)

def upwardRootStrip (row support : ℝ) : Set PlanePoint :=
  {p | row-1 ≤ p 0 ∧ p 0 ≤ row+1 ∧ support-1 ≤ p 1}

theorem privateBuffers_disjoint_of_separated {r s c d : ℝ}
    (h : r+4 < s ∨ s+4 < r) :
    Disjoint (privateBuffer r c).closed (privateBuffer s d).closed := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp0 := hp 0
  have hq0 := hq 0
  dsimp [privateBuffer, rectangle] at hp0 hq0
  rcases h with h | h <;> linarith [hp0.1, hp0.2, hq0.1, hq0.2]

theorem privateBuffer_rootStrip_disjoint_of_separated {r s c d : ℝ}
    (h : r+4 < s ∨ s+4 < r) :
    Disjoint (privateBuffer r c).closed (upwardRootStrip s d) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp0 := hp 0
  dsimp [privateBuffer, rectangle] at hp0
  rcases hq with ⟨hq0, hq1, hq2⟩
  rcases h with h | h <;> linarith [hp0.1, hp0.2]

theorem private_buffers_disjoint (base : ℝ) {N k l i j : ℕ} (c d : ℝ)
    (hi : i < N) (hj : j < N) (hne : k ≠ l ∨ i ≠ j) :
    Disjoint (privateBuffer (privateCenter base N k i) c).closed
      (privateBuffer (privateCenter base N l j) d).closed :=
  privateBuffers_disjoint_of_separated (privateCenter_separated base hi hj hne)

def xyPairHeight (cMin : ℝ) {N : ℕ} (i j : Fin N) : ℝ :=
  xyBandBase cMin N N j + 10*((i.val : ℝ)+1)

theorem xyPairHeight_bounds (cMin : ℝ) {N : ℕ} (i j : Fin N) :
    xyBandBase cMin N N j+10 ≤ xyPairHeight cMin i j ∧
      xyPairHeight cMin i j ≤ xyBandBase cMin N N j+10*N := by
  have hi : (i.val : ℝ)+1 ≤ N := by
    exact_mod_cast (show i.val+1 ≤ N from i.isLt)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  unfold xyPairHeight
  constructor <;> linarith

theorem xyPairHeight_below_caps (cMin : ℝ) {N : ℕ} (i j : Fin N) :
    xyPairHeight cMin i j+2 < cMin-1000 := by
  have hh := (xyPairHeight_bounds cMin i j).2
  have hb := xyBandBase_below_caps cMin N N j
  linarith

theorem xyPairHeight_separated (cMin : ℝ) {N : ℕ} (i j k l : Fin N)
    (hne : i ≠ k ∨ j ≠ l) :
    xyPairHeight cMin i j+4 < xyPairHeight cMin k l ∨
      xyPairHeight cMin k l+4 < xyPairHeight cMin i j := by
  by_cases hjl : j = l
  · subst l
    have hik := hne.resolve_right (by simp)
    rcases lt_or_gt_of_ne hik with hik | hki
    · left
      have hval : i.val+1 ≤ k.val := hik
      have hr : (i.val : ℝ)+1 ≤ k.val := by exact_mod_cast hval
      unfold xyPairHeight
      linarith
    · right
      have hval : k.val+1 ≤ i.val := hki
      have hr : (k.val : ℝ)+1 ≤ i.val := by exact_mod_cast hval
      unfold xyPairHeight
      linarith
  · have hi := xyPairHeight_bounds cMin i j
    have hk := xyPairHeight_bounds cMin k l
    rcases lt_or_gt_of_ne hjl with hjl | hlj
    · left
      have hb := xyBandBase_separated cMin N N j l hjl
      linarith [hi.2, hk.1]
    · right
      have hb := xyBandBase_separated cMin N N l j hlj
      linarith [hk.2, hi.1]

theorem privateBuffers_disjoint_of_heights {r s c d : ℝ}
    (h : c+4 < d ∨ d+4 < c) :
    Disjoint (privateBuffer r c).closed (privateBuffer s d).closed := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp1 := hp 1
  have hq1 := hq 1
  dsimp [privateBuffer, rectangle] at hp1 hq1
  rcases h with h | h <;> linarith [hp1.1, hp1.2, hq1.1, hq1.2]

theorem xyPairBuffers_disjoint (cMin b b' : ℝ) {N : ℕ} (i j k l : Fin N)
    (hne : i ≠ k ∨ j ≠ l) :
    Disjoint (privateBuffer b (xyPairHeight cMin i j)).closed
      (privateBuffer b' (xyPairHeight cMin k l)).closed :=
  privateBuffers_disjoint_of_heights (xyPairHeight_separated cMin i j k l hne)

theorem xyPairBuffer_capBuffer_disjoint (cMin b row c : ℝ) {N : ℕ} (i j : Fin N)
    (hc : cMin ≤ c) :
    Disjoint (privateBuffer b (xyPairHeight cMin i j)).closed (privateBuffer row c).closed := by
  apply privateBuffers_disjoint_of_heights
  left
  linarith [xyPairHeight_below_caps cMin i j]

theorem xyPairBuffer_rootStrip_disjoint (cMin b row c : ℝ) {N : ℕ} (i j : Fin N)
    (hc : cMin ≤ c) :
    Disjoint (privateBuffer b (xyPairHeight cMin i j)).closed (upwardRootStrip row c) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp1 := hp 1
  dsimp [privateBuffer, rectangle] at hp1
  rcases hq with ⟨_, _, hq⟩
  linarith [hp1.2, xyPairHeight_below_caps cMin i j]

section ActualRows

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem CapAssembly.Setup.xRows_separated (s : CapAssembly.Setup frame)
    (z w x y : V) (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .x) (hne : z ≠ w ∨ x ≠ y) :
    (s.xPort z x hx).eta + 4 < (s.xPort w y hy).eta ∨
      (s.xPort w y hy).eta + 4 < (s.xPort z x hx).eta := by
  rw [s.xPort_row z x hx, s.xPort_row w y hy]
  apply privateCenter_separated (s.axisMin .y) (s.index x).isLt (s.index y).isLt
  rcases hne with h | h
  · left; intro he; exact h (s.index.injective (Fin.ext he))
  · right; intro he; exact h (s.index.injective (Fin.ext he))

theorem CapAssembly.Setup.yColumns_separated (s : CapAssembly.Setup frame)
    (z w x y : V) (hx : (frame.rectangle x).normal = .y)
    (hy : (frame.rectangle y).normal = .y) (hne : z ≠ w ∨ x ≠ y) :
    (s.yPort z x hx).xi + 4 < (s.yPort w y hy).xi ∨
      (s.yPort w y hy).xi + 4 < (s.yPort z x hx).xi := by
  rw [s.yPort_column z x hx, s.yPort_column w y hy]
  apply privateCenter_separated (s.axisMin .x) (s.index x).isLt (s.index y).isLt
  rcases hne with h | h
  · left; intro he; exact h (s.index.injective (Fin.ext he))
  · right; intro he; exact h (s.index.injective (Fin.ext he))

theorem CapAssembly.Setup.xBuffers_root_disjoint (s : CapAssembly.Setup frame)
    (z x y : V) (hx : (frame.rectangle x).normal = .x)
    (hy : (frame.rectangle y).normal = .x) (hne : z ≠ s.key ∨ x ≠ y) :
    Disjoint (privateBuffer (s.xPort z x hx).eta (frame.rectangle z).support).closed
      (upwardRootStrip (s.xPort s.key y hy).eta (frame.rectangle s.key).support) :=
  privateBuffer_rootStrip_disjoint_of_separated (s.xRows_separated z s.key x y hx hy hne)

theorem CapAssembly.Setup.yBuffers_root_disjoint (s : CapAssembly.Setup frame)
    (z x y : V) (hx : (frame.rectangle x).normal = .y)
    (hy : (frame.rectangle y).normal = .y) (hne : z ≠ s.key ∨ x ≠ y) :
    Disjoint (privateBuffer (s.yPort z x hx).xi (frame.rectangle z).support).closed
      (upwardRootStrip (s.yPort s.key y hy).xi (frame.rectangle s.key).support) :=
  privateBuffer_rootStrip_disjoint_of_separated (s.yColumns_separated z s.key x y hx hy hne)

theorem CapAssembly.Setup.xRow_far_left (s : CapAssembly.Setup frame)
    (z x : V) (hx : (frame.rectangle x).normal = .x) :
    (s.xPort z x hx).eta+2 < s.axisMin .y-80 := by
  rw [s.xPort_row z x hx]
  exact privateCenter_far_left _ (s.index x).isLt

theorem CapAssembly.Setup.yColumn_far_left (s : CapAssembly.Setup frame)
    (z y : V) (hy : (frame.rectangle y).normal = .y) :
    (s.yPort z y hy).xi+2 < s.axisMin .x-80 := by
  rw [s.yPort_column z y hy]
  exact privateCenter_far_left _ (s.index y).isLt

end ActualRows

#print axioms privateCenter_separated
#print axioms xyPairHeight_separated
#print axioms CapAssembly.Setup.xBuffers_root_disjoint
#print axioms CapAssembly.Setup.yBuffers_root_disjoint

end
end BlockGeom
end Conj1
