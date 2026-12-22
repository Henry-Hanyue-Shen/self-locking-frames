import Mathlib
import Conj1.UpperBound
import Conj1.GlueStaticJointsCore

/- -/

namespace Conj1
namespace GlueStaticJoints

theorem firstDirection_mem_of_path {p q : Plate} (path : AxisPath)
    (hsafe : ∀ u ∈ path.trace, ¬ Collision p q u) :
    path.firstDirection ∈ F p q := by
  obtain ⟨eta, heta, htrace⟩ := path.firstDirection_trace
  apply (mem_F p q path.firstDirection).mpr
  exact ⟨eta, heta, fun tau ht hte => hsafe _ (htrace tau ht.le hte.le)⟩

theorem mask_nonempty_of_path {p q : Plate} (path : AxisPath)
    (hsafe : ∀ u ∈ path.trace, ¬ Collision p q u) : (F p q).Nonempty :=
  ⟨path.firstDirection, firstDirection_mem_of_path path hsafe⟩

theorem mask_nonempty_reverse {p q : Plate} (H : (F p q).Nonempty) :
    (F q p).Nonempty := by
  obtain ⟨d, hd⟩ := H
  exact ⟨-d, (mem_F_reverse p q d).mp hd⟩

theorem pairwise_either {A : Type*} {R : A → A → Prop} {l : List A}
    (hl : l.Pairwise R) {u v : A} (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) :
    R u v ∨ R v u := by
  induction l with
  | nil => simp at hu
  | cons a xs ih =>
    obtain ⟨ha, hxs⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hu with hua | huTail
    · rcases List.mem_cons.mp hv with hva | hvTail
      · exact (hne (hua.trans hva.symm)).elim
      · exact Or.inl (by simpa only [hua] using ha v hvTail)
    · rcases List.mem_cons.mp hv with hva | hvTail
      · exact Or.inr (by simpa only [hva] using ha u huTail)
      · exact ih hxs huTail hvTail

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {frame : EndpointFrame V}

theorem mask_nonempty_of_panelsMove (a : UpperBound.AssemblyData frame)
    (hm : UpperBound.PanelsMove a) (u v : V) (hne : u ≠ v) :
    (F (a.plate (.inl u)) (a.plate (.inl v))).Nonempty := by
  rcases pairwise_either hm (a.orders.complete u) (a.orders.complete v) hne with H | H
  · exact mask_nonempty_of_path (a.panelPath u) H
  · exact mask_nonempty_reverse (mask_nonempty_of_path (a.panelPath v) H)

theorem eq_singleton_of_nonempty_subset {p q : Plate} {e : Dir}
    (hne : (F p q).Nonempty) (hsub : F p q ⊆ {e}) : F p q = {e} := by
  apply Finset.Subset.antisymm hsub
  obtain ⟨d, hd⟩ := hne
  have he : d = e := Finset.mem_singleton.mp (hsub hd)
  exact Finset.singleton_subset_iff.mpr (he ▸ hd)

theorem firstDirection_eq_of_mask_subset {p q : Plate} (path : AxisPath)
    (hsafe : ∀ u ∈ path.trace, ¬ Collision p q u) {e : Dir}
    (hsub : F p q ⊆ {e}) : path.firstDirection = e :=
  Finset.mem_singleton.mp (hsub (firstDirection_mem_of_path path hsafe))

#print axioms firstDirection_mem_of_path
#print axioms mask_nonempty_of_panelsMove
#print axioms firstDirection_eq_of_mask_subset

end GlueStaticJoints
end Conj1
