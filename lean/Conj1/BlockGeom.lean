import Mathlib
import Conj1.Model
import Conj1.LockComb
import Conj1.Graph
import Conj1.BlockGeomLayout
import Conj1.BlockGeomPaths
import Conj1.BlockGeomLayoutBoxes

/-!
# Interfaces for the prescribed-original-key block theorem

Target (NOT yet proved): for every nontrivial deletion-connected endpoint
frame and every original K, there is D : Design frame with D.numAux = 0
and D.keys = {Sum.inl K}. See NOTES_BlockGeom.md for the exact open gaps.

This file converts Graph's st data and LockComb's all-cut theorem to the
binding Model, and converts a complete one-at-a-time schedule to Separable.
It does not assume the block theorem as an axiom or hide it in a structure.
-/

namespace Conj1
namespace BlockGeom

def dirOfRay : LockComb.Ray → Dir
  | .px => .posX
  | .nx => .negX
  | .py => .posY
  | .ny => .negY
  | .pz => .posZ
  | .nz => .negZ

def rayOfDir : Dir → LockComb.Ray
  | .posX => .px
  | .negX => .nx
  | .posY => .py
  | .negY => .ny
  | .posZ => .pz
  | .negZ => .nz

@[simp] theorem dirOfRay_rayOfDir (d : Dir) : dirOfRay (rayOfDir d) = d := by
  cases d <;> rfl

@[simp] theorem rayOfDir_dirOfRay (d : LockComb.Ray) : rayOfDir (dirOfRay d) = d := by
  cases d <;> rfl

@[simp] theorem dirOfRay_neg (d : LockComb.Ray) : dirOfRay (-d) = -(dirOfRay d) := by
  cases d <;> rfl

noncomputable def masks {P : Type*} (plates : P → Plate) : LockComb.Masks P :=
  fun p q => Finset.univ.filter (fun d => dirOfRay d ∈ F (plates p) (plates q))

@[simp] theorem mem_masks {P : Type*} (plates : P → Plate) (p q : P)
    (d : LockComb.Ray) : d ∈ masks plates p q ↔ dirOfRay d ∈ F (plates p) (plates q) := by
  classical
  simp [masks]

theorem masks_antisymmetric {P : Type*} (plates : P → Plate) :
    LockComb.AntisymmetricMasks (masks plates) := by
  intro p q
  ext d
  rw [LockComb.mem_negateMask, mem_masks, mem_masks, dirOfRay_neg]
  exact (mem_F_reverse (plates q) (plates p) (dirOfRay d))

/-- Uses LockComb's all-cut result; no geometric lock proof is duplicated. -/
theorem localLock_of_mask_lock {P : Type*} [Fintype P] [DecidableEq P]
    (plates : P → Plate) (K : Finset P)
    (hlock : LockComb.LocalLock (masks plates) (K : Set P)) :
    Conj1.LocalLock plates K := by
  intro S _ _ hS hT d hfree
  have hs : ¬ (S : Set P) ⊆ (K : Set P) := by
    intro h
    exact hS h
  have ht : ¬ (S : Set P)ᶜ ⊆ (K : Set P) := by
    intro h
    apply hT
    intro p hp
    exact h (Finset.mem_sdiff.mp hp).2
  obtain ⟨p, q, hp, hq, hb⟩ := hlock (S : Set P) hs ht (rayOfDir d)
  apply hb
  apply (mem_masks plates p q (rayOfDir d)).mpr
  simpa only [dirOfRay_rayOfDir] using
    hfree p hp q (Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩)

theorem localLock_of_six_strong {P : Type*} [Fintype P] [DecidableEq P]
    (plates : P → Plate) (K : Finset P)
    (hstrong : ∀ d, LockComb.TerminalStrong (LockComb.Blocks (masks plates) d)
      (K : Set P)ᶜ) : Conj1.LocalLock plates K :=
  localLock_of_mask_lock plates K (LockComb.localLock_of_terminalStrong hstrong)

section OrderAdapter

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} {B : Finset V} {K H : V}

noncomputable def stRank (o : STNumbering G B K H) (v : V) : ℕ :=
  if hv : v ∈ B then (o.number ⟨v, hv⟩).val else 0

@[simp] theorem stRank_mem (o : STNumbering G B K H) (v : V) (hv : v ∈ B) :
    stRank o v = (o.number ⟨v, hv⟩).val := by
  simp [stRank, hv]

/-- No st-numbering existence is smuggled into this adapter. The root-host
edge is supplied explicitly because STNumbering does not store that edge. -/
noncomputable def stOrder (o : STNumbering G B K H) (hKH : G.Adj K H) :
    LockComb.STOrder G.Adj (B : Set V) K H where
  rank := stRank o
  bound := B.card
  bounded a ha := by
    rw [stRank_mem o a ha]
    exact (o.number ⟨a, ha⟩).isLt.le
  root_mem := o.source_mem
  host_mem := o.sink_mem
  distinct := o.source_ne_sink.symm
  root_first := by
    rw [stRank_mem o K o.source_mem]
    exact o.source_first
  root_host := hKH
  symm := fun _ _ h => h.symm
  earlier a ha hak := by
    obtain ⟨b, hba, hr⟩ := o.earlier ⟨a, ha⟩ hak
    refine ⟨b.val, b.property, hba, ?_⟩
    rw [stRank_mem o b.val b.property, stRank_mem o a ha]
    exact hr
  later a ha hah := by
    obtain ⟨b, hab, hr⟩ := o.later ⟨a, ha⟩ hah
    refine ⟨b.val, b.property, hab, ?_⟩
    rw [stRank_mem o a ha, stRank_mem o b.val b.property]
    exact hr

end OrderAdapter

/-- Any exact singleton joint automatically satisfies the binding two-axis
real-joint rule. This finite six-direction check is not design enumeration. -/
theorem realJoint_of_singleton {p q : Plate} {d : Dir} (hf : F p q = {d}) :
    RealJoint p q := by
  refine ⟨by rw [hf]; exact Finset.singleton_nonempty d, ?_⟩
  cases d with
  | posX => exact ⟨.negX, .posY, by simp [hf], by simp [hf], by decide⟩
  | negX => exact ⟨.posX, .posY, by simp [hf], by simp [hf], by decide⟩
  | posY => exact ⟨.posX, .negY, by simp [hf], by simp [hf], by decide⟩
  | negY => exact ⟨.posX, .posY, by simp [hf], by simp [hf], by decide⟩
  | posZ => exact ⟨.posX, .posY, by simp [hf], by simp [hf], by decide⟩
  | negZ => exact ⟨.posX, .posY, by simp [hf], by simp [hf], by decide⟩

/-- A host gives five obstructions. Whole-assembly freedom in the sixth
direction is a separate, necessary geometric premise. -/
theorem freeRays_eq_singleton {P : Type*} [Fintype P] [DecidableEq P]
    (plates : P → Plate) {K H : P} {d : Dir} (hHK : H ≠ K)
    (hhost : F (plates K) (plates H) = {d})
    (hfree : ∀ q, q ≠ K → d ∈ F (plates K) (plates q)) :
    FreeRays plates K = {d} := by
  classical
  ext e
  simp only [FreeRays, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro he
    simpa only [hhost, Finset.mem_singleton] using he H hHK
  · intro he
    subst e
    exact hfree

/-- A genuine complete extraction schedule implies D6. The pairwise
condition ranges over ALL later plates, not just graph neighbors. -/
theorem separable_of_schedule {P : Type*} [DecidableEq P]
    (plates : P → Plate) (path : P → AxisPath) (order : List P)
    (hnodup : order.Nodup) (hne : order ≠ [])
    (hsafe : order.Pairwise (fun p q =>
      ∀ u ∈ (path p).trace, ¬ Collision (plates p) (plates q) u)) :
    Separable plates order.toFinset := by
  classical
  induction order with
  | nil => exact (hne rfl).elim
  | cons p rest ih =>
    by_cases hrest : rest = []
    · subst rest
      simpa using Separable.singleton (plates := plates) p
    · have hnd := List.nodup_cons.mp hnodup
      have hpair := List.pairwise_cons.mp hsafe
      have hnonempty : rest.toFinset.Nonempty := by
        cases rest with
        | nil => exact (hrest rfl).elim
        | cons q tail => exact ⟨q, by simp⟩
      apply Separable.split (S := {p}) (T := rest.toFinset)
      · exact Finset.singleton_nonempty p
      · exact hnonempty
      · simpa only [Finset.disjoint_singleton_left, List.mem_toFinset] using hnd.1
      · simp
      · refine ⟨path p, ?_⟩
        intro a ha q hq u hu
        have hap : a = p := Finset.mem_singleton.mp ha
        subst a
        exact hpair.1 q (List.mem_toFinset.mp hq) u hu
      · exact Separable.singleton p
      · exact ih hnd.2 hrest hpair.2

#print axioms localLock_of_six_strong
#print axioms realJoint_of_singleton
#print axioms separable_of_schedule

end BlockGeom
end Conj1
