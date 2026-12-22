import Mathlib
import Conj1.Model
import Conj1.GlueGeomCoordinates
import Conj1.BlockTwoNormalCycleRouting

/-!
# Explicit coordinates for the two-normal construction

Rows are reserved for all ordered pairs, grouped by their second vertex.
A nonedge row contains a right-buffer gate only, not any joint material.
Thus neither incidence enumeration nor a separation of input supports is
assumed. The material exclusion at unused rows is proved downstream.
-/

namespace Conj1.BlockTwoNormalCycle.Coordinates

noncomputable section

def cell {n : ℕ} (i j : Fin n) : Fin (n*n) := finProdFinEquiv (j,i)

def rowX {n : ℕ} (e : Fin (n*n)) : Fin n := (finProdFinEquiv.symm e).2

def rowY {n : ℕ} (e : Fin (n*n)) : Fin n := (finProdFinEquiv.symm e).1

@[simp] theorem rowX_cell {n : ℕ} (i j : Fin n) : rowX (cell i j) = i := by
  simp [rowX, cell]

@[simp] theorem rowY_cell {n : ℕ} (i j : Fin n) : rowY (cell i j) = j := by
  simp [rowY, cell]

@[simp] theorem cell_val {n : ℕ} (i j : Fin n) :
    (cell i j).val = i.val + n*j.val := by
  simp [cell]

def height {m : ℕ} (e : Fin m) : ℝ := 10 * ((e.val : ℝ) + 1)

theorem height_order {m : ℕ} {e f : Fin m} (hef : e < f) :
    height e + 4 < height f := by
  have h : (e.val : ℝ) + 1 ≤ f.val := by
    exact_mod_cast (show e.val + 1 ≤ f.val from hef)
  dsimp [height]
  linarith

theorem height_gap {m : ℕ} {e f : Fin m} (hef : e ≠ f) :
    10 ≤ |height e - height f| := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hef) with h | h
  · have hh : (e.val : ℝ) + 1 ≤ f.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hd : height e ≤ height f := by dsimp [height]; linarith
    rw [abs_of_nonpos (sub_nonpos.mpr hd)]
    dsimp [height]
    linarith
  · have hh : (f.val : ℝ) + 1 ≤ e.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hd : height f ≤ height e := by dsimp [height]; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hd)]
    dsimp [height]
    linarith

def bandLo {n : ℕ} (j : Fin n) : ℝ := 10 * ((n : ℝ)*j.val + 1) - 1

def bandHi {n : ℕ} (j : Fin n) : ℝ := 10 * ((n : ℝ)*j.val + n) + 1

theorem cell_in_band {n : ℕ} (i j : Fin n) :
    bandLo j ≤ height (cell i j) - 1 ∧
      height (cell i j) + 1 ≤ bandHi j := by
  have hi0 : (0 : ℝ) ≤ i.val := by positivity
  have hi1 : (i.val : ℝ) + 1 ≤ n := by
    exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  simp only [height, cell_val, Nat.cast_add, Nat.cast_mul, bandLo, bandHi]
  constructor <;> linarith

theorem band_positive {n : ℕ} (j : Fin n) : bandLo j < bandHi j := by
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by have hj := j.isLt; omega)
  dsimp [bandLo, bandHi]
  linarith

theorem band_order {n : ℕ} {j k : Fin n} (hjk : j < k) :
    bandHi j + 8 ≤ bandLo k := by
  have h : (j.val : ℝ) + 1 ≤ k.val := by
    exact_mod_cast (Nat.succ_le_of_lt (show j.val < k.val from hjk))
  have hn : (0 : ℝ) ≤ n := by positivity
  have hm := mul_le_mul_of_nonneg_left h hn
  dsimp [bandHi, bandLo]
  nlinarith

/-- The Y--Y part of every lift and horizontal tail. The normal supports
play no role because the complete profiles are in separated height bands. -/
theorem bands_lift_apart {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    {z w t : ℝ} (hz : bandLo j ≤ z ∧ z ≤ bandHi j)
    (hw : bandLo k ≤ w ∧ w ≤ bandHi k) (ht : 0 ≤ t) (ht1 : t < 1) :
    w ≠ z + t := by
  intro he
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hj | hk
  · have hb := band_order (show j < k from hj)
    linarith
  · have hb := band_order (show k < j from hk)
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def index : V ≃ Fin (Fintype.card V) := Fintype.equivFin V

def portHeight (i j : V) : ℝ := height (cell (index i) (index j))

def rowSupport (frame : EndpointFrame V) (e : Fin (Fintype.card V * Fintype.card V)) : ℝ :=
  (frame.rectangle (index.symm (rowY e))).support

@[simp] theorem rowSupport_cell (frame : EndpointFrame V) (i j : V) :
    rowSupport frame (cell (index i) (index j)) = (frame.rectangle j).support := by
  simp [rowSupport]

def protection (frame : EndpointFrame V) (i j : V) : Rect :=
  Routing.box (frame.rectangle j).support (portHeight i j)

def gate (frame : EndpointFrame V) (i j : V) : Rect :=
  Routing.gate (frame.rectangle j).support (portHeight i j)

/-- The actual profile routing is instantiated from the explicit grid.
There is no word-order premise and no already-routed core argument. -/
theorem exists_routes (frame : EndpointFrame V) :
    ∃ C : V → Profile,
      (∀ i j, (gate frame i j).closed ⊆ (C i).carrier) ∧
      (∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier) ∧
      (∀ k i j, k ≠ i → Disjoint (C k).carrier (protection frame i j).closed) ∧
      (∀ k i j p, p ∈ (C k).carrier → p ∈ (protection frame i j).closed →
        k = i ∧ p ∈ (gate frame i j).closed) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨C, hg, hd, hf, hc, -⟩ := Routing.exists_profiles
    (Nat.mul_pos hn hn) (@rowX (Fintype.card V)) (rowSupport frame) height
    (fun _ _ h => height_order h)
  refine ⟨fun v => C (index v), ?_, ?_, ?_, ?_⟩
  · intro i j
    simpa [gate, portHeight] using hg (cell (index i) (index j))
  · intro i j hij
    exact hd _ _ (fun h => hij (index.injective h))
  · intro k i j hki
    have hne : index k ≠ rowX (cell (index i) (index j)) := by
      simpa using (fun h => hki (index.injective h) : index k ≠ index i)
    simpa [protection, portHeight] using hf _ (cell (index i) (index j)) hne
  · intro k i j p hp hq
    have hq' : p ∈ (Routing.box
        (rowSupport frame (cell (index i) (index j)))
        (height (cell (index i) (index j)))).closed := by
      simpa [protection, portHeight] using hq
    obtain ⟨hki, hgate⟩ := hc (index k) (cell (index i) (index j)) p hp hq'
    refine ⟨index.injective (by simpa using hki), ?_⟩
    simpa [gate, portHeight] using hgate

/-- An existing common support minimum supplies a rear spine behind EVERY
input slab, with no assumption on coinciding support values. -/
theorem rear_spine_behind (frame : EndpointFrame V) {h : ℝ}
    (hh : h < 1/1000) (v : V) :
    GlueGeom.globalCut frame + 1/10 < (frame.rectangle v).support - h := by
  have hm := GlueGeom.globalSupportMin_le frame v
  dsimp [GlueGeom.globalCut]
  linarith

theorem rear_extension_positive (frame : EndpointFrame V) {h : ℝ}
    (hh : h < 1/1000) (v : V) :
    GlueGeom.globalCut frame < (frame.rectangle v).support - h := by
  linarith [rear_spine_behind frame hh v]

#print axioms height_gap
#print axioms bands_lift_apart
#print axioms exists_routes
#print axioms rear_spine_behind

end
end Conj1.BlockTwoNormalCycle.Coordinates
