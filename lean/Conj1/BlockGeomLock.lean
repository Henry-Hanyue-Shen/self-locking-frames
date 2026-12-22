import Mathlib
import Conj1.Model
import Conj1.LockComb
import Conj1.BlockGeom

/- -/

namespace Conj1
namespace BlockGeom

open LockComb

variable {P : Type*}

/- -/
theorem originalKey_six_strong {E : LockComb.Digraph P} {N : Set P} {K H : P}
    (o : STOrder E N K H) (Fmask : Masks P) (hF : AntisymmetricMasks Fmask)
    (color : P → PanelAxis)
    (hOrd : ∀ a b, o.Ordinary a b → Fmask a b = {ordinaryRay (color a)})
    (hRoot : ∀ a, a ∈ N → a ≠ K → E K a → Fmask K a = {.pz}) :
    ∀ d, TerminalStrong (Blocks Fmask d) (N \ {K}) := by
  classical
  have ox : ∀ a b, o.Ordinary a b → Blocks Fmask .px a b := by
    intro a b hab
    exact (ordinary_arcs hF (color a) (hOrd a b hab)).1
  have oy : ∀ a b, o.Ordinary a b → Blocks Fmask .py b a := by
    intro a b hab
    exact (ordinary_arcs hF (color a) (hOrd a b hab)).2.1
  have oz : ∀ a b, o.Ordinary a b → Blocks Fmask .pz a b := by
    intro a b hab
    exact (ordinary_arcs hF (color a) (hOrd a b hab)).2.2.1
  have ozr : ∀ a b, o.Ordinary a b → Blocks Fmask .pz b a := by
    intro a b hab
    exact (ordinary_arcs hF (color a) (hOrd a b hab)).2.2.2
  have hKH := hRoot H o.host_mem o.distinct o.root_host
  have hx : TerminalStrong (Blocks Fmask .px) (N \ {K}) := by
    apply terminalStrong_of_hub K
    · intro a ha
      have hak : a ≠ K := by simpa only [Set.mem_singleton_iff] using ha.2
      exact .join ((o.to_host a ha.1 hak).map ox)
        (.single (blocks_reverse_singleton hF hKH (by decide)))
    · intro a ha
      have hak : a ≠ K := by simpa only [Set.mem_singleton_iff] using ha.2
      obtain ⟨s, hs, hsk, hks, hp⟩ := o.from_root_neighbor a ha.1 hak
      exact .join (.single (blocks_of_singleton (hRoot s hs hsk hks) (by decide)))
        (hp.map ox)
  have hy : TerminalStrong (Blocks Fmask .py) (N \ {K}) := by
    apply terminalStrong_of_hub K
    · intro a ha
      have hak : a ≠ K := by simpa only [Set.mem_singleton_iff] using ha.2
      obtain ⟨s, hs, hsk, hks, hp⟩ := o.from_root_neighbor a ha.1 hak
      exact .join (hp.reverse_map oy)
        (.single (blocks_reverse_singleton hF (hRoot s hs hsk hks) (by decide)))
    · intro a ha
      have hak : a ≠ K := by simpa only [Set.mem_singleton_iff] using ha.2
      exact .join (.single (blocks_of_singleton hKH (by decide)))
        ((o.to_host a ha.1 hak).reverse_map oy)
  have hz : TerminalStrong (Blocks Fmask .pz) (N \ {K}) := by
    apply terminalStrong_of_hub H
    · intro a ha
      have hak : a ≠ K := by simpa only [Set.mem_singleton_iff] using ha.2
      exact (o.to_host a ha.1 hak).map oz
    · intro a ha
      have hak : a ≠ K := by simpa only [Set.mem_singleton_iff] using ha.2
      exact (o.to_host a ha.1 hak).reverse_map ozr
  exact six_of_positive hF hx hy hz

/-- Exact all-shores lock for a block whose part type contains its originals.
The original key may belong to either shore of the tested cut. -/
theorem originalKey_mask_localLock {E : LockComb.Digraph P} {K H : P}
    (o : STOrder E Set.univ K H) (Fmask : Masks P)
    (hF : AntisymmetricMasks Fmask) (color : P → PanelAxis)
    (hOrd : ∀ a b, o.Ordinary a b → Fmask a b = {ordinaryRay (color a)})
    (hRoot : ∀ a, a ∈ (Set.univ : Set P) → a ≠ K → E K a →
      Fmask K a = {.pz}) :
    LockComb.LocalLock Fmask {K} := by
  apply LockComb.localLock_of_terminalStrong
  have hN : (Set.univ : Set P) \ {K} = {K}ᶜ := by
    ext a
    simp
  simpa only [hN] using originalKey_six_strong o Fmask hF color hOrd hRoot

/-- Translate an exact whole-plate free set to the equivalent LockComb mask. -/
theorem masks_eq_singleton_of_F (plates : P → Plate) {a b : P} {d : Ray}
    (hf : Conj1.F (plates a) (plates b) = {dirOfRay d}) :
    masks plates a b = {d} := by
  classical
  ext e
  simp only [mem_masks, hf, Finset.mem_singleton]
  constructor
  · intro he
    have h := congrArg rayOfDir he
    simpa only [rayOfDir_dirOfRay] using h
  · intro he
    exact congrArg dirOfRay he

/-- Binding Model lock for the actual original plates. This invokes the
already-proved mask-to-Model adapter; it adds no geometric assumptions beyond
the stated exact edge masks and no auxiliary parts. -/
theorem originalKey_localLock [Fintype P] [DecidableEq P]
    {E : LockComb.Digraph P} {K H : P} (o : STOrder E Set.univ K H)
    (plates : P → Plate) (color : P → PanelAxis)
    (hOrd : ∀ a b, o.Ordinary a b →
      Conj1.F (plates a) (plates b) = {dirOfRay (ordinaryRay (color a))})
    (hRoot : ∀ a, a ≠ K → E K a → Conj1.F (plates K) (plates a) = {Dir.posZ}) :
    Conj1.LocalLock plates {K} := by
  apply localLock_of_mask_lock plates {K}
  have hlock := originalKey_mask_localLock o (masks plates) (masks_antisymmetric plates)
    color (fun a b hab => masks_eq_singleton_of_F plates (hOrd a b hab))
    (fun a _ hak hka => masks_eq_singleton_of_F plates (d := .pz) (hRoot a hak hka))
  simpa only [Finset.coe_singleton] using hlock

#print axioms originalKey_six_strong
#print axioms originalKey_mask_localLock
#print axioms masks_eq_singleton_of_F
#print axioms originalKey_localLock

end BlockGeom
end Conj1
