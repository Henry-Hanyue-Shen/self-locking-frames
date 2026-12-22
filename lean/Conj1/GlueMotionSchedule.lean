import Mathlib
import Conj1.GlueMotion
import Conj1.Separation

/-!
# Whole-final-material and keys-first schedule consumers

Only the moving plate is removed. In particular the covers used below are
covers of unchanged FINAL plates, independent of the current remainder.
No global ordering or coordinate realization is postulated to exist here.
-/
namespace Conj1
namespace GlueMotion
open GlueGeom

inductive PanelRole where
  | x | y | rootY | z | rootZ
  deriving DecidableEq

def panelPath (r : PanelRole) (h Δ Θ : ℝ)
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ) : AxisPath :=
  match r with
  | .x => xPath h hh
  | .y => yPath Δ hΔ
  | .rootY => rootYPath
  | .z => zPath h Δ Θ hh hΔ hΘ
  | .rootZ => rootZPath h Δ Θ hh hΔ hΘ

def PanelTable (A B : List Box) (r : PanelRole) (h Δ Θ : ℝ) : Prop :=
  match r with
  | .x => XTable A B h
  | .y => YTable A B Δ
  | .rootY => RootYTable A B
  | .z => ZTable A B h Δ Θ
  | .rootZ => RootZTable A B h Δ Θ

theorem panelTable_checks {A B : List Box} (r : PanelRole) {h Δ Θ : ℝ}
    (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hc : PanelTable A B r h Δ Θ) :
    FiniteChecks A B (panelPath r h Δ Θ hh hΔ hΘ) := by
  cases r with
  | x => exact xTable_checks hh hc
  | y => exact yTable_checks hΔ hc
  | rootY => exact rootYTable_checks hc
  | z => exact zTable_checks hh hΔ hΘ hc
  | rootZ => exact rootZTable_checks hh hΔ hΘ hc

/-- Exhaustive material covers are independent of adjacency and removal.
The index may enumerate core/route/current ports/old frames/low gates/
bridge returns/far trees, or U's actual finite gate-profile list. -/
def Covers {I : Type*} (pieces : I → List Box) (A : List Box) : Prop :=
  ∀ a ∈ A, ∃ i, a ∈ pieces i

theorem endpointSegments_of_cover {I J : Type*} {A B : List Box}
    {partsA : I → List Box} {partsB : J → List Box}
    (hA : Covers partsA A) (hB : Covers partsB B)
    (ss : List AxisSegment) (u : Point)
    (hc : ∀ i j, EndpointSegments (partsA i) (partsB j) u ss) :
    EndpointSegments A B u ss := by
  induction ss generalizing u with
  | nil => trivial
  | cons s ss ih =>
      refine ⟨?_, ih _ (fun i j => (hc i j).2)⟩
      intro a ha b hb
      obtain ⟨i, hi⟩ := hA a ha
      obtain ⟨j, hj⟩ := hB b hb
      exact (hc i j).1 a hi b hj

theorem finiteChecks_of_cover {I J : Type*} {A B : List Box}
    {partsA : I → List Box} {partsB : J → List Box} {γ : AxisPath}
    (hA : Covers partsA A) (hB : Covers partsB B)
    (hc : ∀ i j, FiniteChecks (partsA i) (partsB j) γ) : FiniteChecks A B γ := by
  refine ⟨endpointSegments_of_cover hA hB _ _ (fun i j => (hc i j).1), ?_⟩
  intro a ha b hb
  obtain ⟨i, hi⟩ := hA a ha
  obtain ⟨j, hj⟩ := hB b hb
  exact (hc i j).2 a hi b hj

/-- No piece is excised when its neighbor has left. Both covers range over
p.boxes and q.boxes in their entirety. -/
theorem whole_plate_of_material_tables {I J : Type*} {p q : Plate}
    (partsA : I → List Box) (partsB : J → List Box)
    (hA : Covers partsA p.boxes) (hB : Covers partsB q.boxes)
    (r : PanelRole) {h Δ Θ : ℝ} (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hc : ∀ i j, PanelTable (partsA i) (partsB j) r h Δ Θ) :
    ∀ u ∈ (panelPath r h Δ Θ hh hΔ hΘ).trace, ¬ Collision p q u := by
  exact finiteChecks_collision_free
    (finiteChecks_of_cover hA hB (fun i j => panelTable_checks r hh hΔ hΘ (hc i j)))

section Schedule
variable {P : Type*} [DecidableEq P]

theorem safeSchedule_of_pairwise (plate : P → Plate) (path : P → AxisPath)
    (order : List P)
    (hsafe : order.Pairwise (fun p q =>
      ∀ u ∈ (path p).trace, ¬ Collision (plate p) (plate q) u)) :
    SafeSchedule plate path order := by
  induction order with
  | nil => trivial
  | cons p rest ih =>
      obtain ⟨hp, hr⟩ := List.pairwise_cons.mp hsafe
      exact ⟨hp, ih hr⟩

/-- Exact requested U consumer. q may be a pending root: no role restriction
is placed on q, and the order need not place all roots first. -/
theorem original_order_pairwise (plate : P → Plate) (role : P → PanelRole)
    (order : List P) {h Δ Θ : ℝ} (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hc : order.Pairwise (fun p q =>
      PanelTable (plate p).boxes (plate q).boxes (role p) h Δ Θ)) :
    order.Pairwise (fun p q =>
      ∀ u ∈ (panelPath (role p) h Δ Θ hh hΔ hΘ).trace,
        ¬ Collision (plate p) (plate q) u) := by
  induction order with
  | nil => exact List.Pairwise.nil
  | cons p rest ih =>
      obtain ⟨hp, hr⟩ := List.pairwise_cons.mp hc
      apply List.pairwise_cons.mpr
      exact ⟨fun q hq => finiteChecks_collision_free
        (panelTable_checks (role p) hh hΔ hΘ (hp q hq)), ih hr⟩

/-- Keys are removed in the supplied arbitrary order before the panels.
The front premise is the actual entire closed FrontRegion, and covers
remaining keys as well as all original panels. Antigravity supplies it. -/
theorem prepend_keys_safeSchedule (plate : P → Plate) (path : P → AxisPath)
    (direction : P → Dir) (keys panels : List P)
    (hnd : (keys ++ panels).Nodup)
    (hpath : ∀ k ∈ keys, path k = rayPath (direction k))
    (hzero : ∀ k ∈ keys, ∀ q ∈ keys ++ panels, q ≠ k →
      ¬ Collision (plate k) (plate q) 0)
    (hfront : ∀ k ∈ keys, ∀ q ∈ keys ++ panels, q ≠ k →
      Disjoint (FrontRegion (plate k) (direction k)) (plate q).solid)
    (hpanels : SafeSchedule plate path panels) :
    SafeSchedule plate path (keys ++ panels) := by
  induction keys with
  | nil => exact hpanels
  | cons k ks ih =>
      have hnd' : k ∉ ks ++ panels ∧ (ks ++ panels).Nodup :=
        List.nodup_cons.mp hnd
      refine ⟨?_, ih hnd'.2 ?_ ?_ ?_⟩
      · intro q hq u hu
        have hqk : q ≠ k := by intro he; subst q; exact hnd'.1 hq
        have hqall : q ∈ (k :: ks) ++ panels := by
          simp only [List.cons_append, List.mem_cons]
          exact Or.inr hq
        rw [hpath k (by simp)] at hu
        obtain ⟨t, ht, rfl⟩ := (mem_rayPath_trace _ _).mp hu
        exact frontRegion_disjoint_straight_free
          (hzero k (by simp) q hqall hqk) (hfront k (by simp) q hqall hqk) t ht
      · intro j hj
        exact hpath j (List.mem_cons_of_mem k hj)
      · intro j hj q hq hqj
        apply hzero j (List.mem_cons_of_mem k hj) q _ hqj
        simp only [List.cons_append, List.mem_cons]
        exact Or.inr hq
      · intro j hj q hq hqj
        apply hfront j (List.mem_cons_of_mem k hj) q _ hqj
        simp only [List.cons_append, List.mem_cons]
        exact Or.inr hq

/-- The full safe schedule satisfies the binding two-handed recursion. -/
theorem separable_after_keys_and_panels (plate : P → Plate) (path : P → AxisPath)
    (direction : P → Dir) (keys panels : List P)
    (hnd : (keys ++ panels).Nodup) (hne : keys ++ panels ≠ [])
    (hpath : ∀ k ∈ keys, path k = rayPath (direction k))
    (hzero : ∀ k ∈ keys, ∀ q ∈ keys ++ panels, q ≠ k →
      ¬ Collision (plate k) (plate q) 0)
    (hfront : ∀ k ∈ keys, ∀ q ∈ keys ++ panels, q ≠ k →
      Disjoint (FrontRegion (plate k) (direction k)) (plate q).solid)
    (hpanels : panels.Pairwise (fun p q =>
      ∀ u ∈ (path p).trace, ¬ Collision (plate p) (plate q) u)) :
    Separable plate (keys ++ panels).toFinset := by
  apply separable_of_safeSchedule plate path _ hnd hne
  exact prepend_keys_safeSchedule plate path direction keys panels hnd hpath hzero hfront
    (safeSchedule_of_pairwise plate path panels hpanels)
end Schedule

#print axioms whole_plate_of_material_tables
#print axioms original_order_pairwise
#print axioms prepend_keys_safeSchedule
#print axioms separable_after_keys_and_panels
end GlueMotion
end Conj1
