import Conj1.LetterAForestAttachment
import Conj1.LetterATraceTerminals

/-! Expose the global tube/terminal trace invariant at the labelled forest
interface.  An individual labelled component cannot identify two sites if
the larger total material has already isolated them. -/

namespace Conj1.LetterA.Trace

theorem isolated_sites_of_global_trace {I : Type*} (S : I → Set ℝ) (M : Set ℝ)
    (site : I → ℝ) (hsite : ∀ i, site i ∈ S i) (hsub : ∀ i, S i ⊆ M)
    (hglobal : Function.Injective (fun i => connectedComponentIn M (site i))) :
    Function.Injective (fun i => connectedComponentIn (S i) (site i)) := by
  intro i k heq
  apply hglobal
  apply connectedComponentIn_eq
  have hk : site k ∈ connectedComponentIn (S i) (site i) := by
    dsimp only at heq
    rw [heq]
    exact mem_connectedComponentIn (hsite k)
  exact connectedComponentIn_mono (site i) (hsub i) hk

end Conj1.LetterA.Trace

namespace Conj1.LetterA.Forest

noncomputable section

def terminalUnion {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) : Set PlanePoint := ⋃ t, (D.terminal t).closed

abbrev CriticalTerminal {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (j : Fin 2) (c : ℝ) := {t : T // D.site t j = c}

instance criticalTerminalFintype {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (j : Fin 2) (c : ℝ) : Fintype (CriticalTerminal D j c) := by
  classical
  unfold CriticalTerminal
  infer_instance

def terminalTraceLo {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (j : Fin 2) (c : ℝ) (t : CriticalTerminal D j c) : ℝ :=
  (D.terminal t.val).lo (Trace.other j)

def terminalTraceHi {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (j : Fin 2) (c : ℝ) (t : CriticalTerminal D j c) : ℝ :=
  (D.terminal t.val).hi (Trace.other j)

theorem critical_terminal_trace {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (j : Fin 2) (c : ℝ) (t : CriticalTerminal D j c) :
    Trace.trace j c (D.terminal t.val).closed =
      Set.Icc (terminalTraceLo D j c t) (terminalTraceHi D j c t) := by
  have hj := (interior_subset (D.site_interior t.val)) j
  rw [t.property] at hj
  ext r
  exact (Trace.mem_trace_rect j c r _).trans (and_iff_right hj)

theorem terminalUnion_trace {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (j : Fin 2) (c : ℝ) (hc : c ∈ D.critical j) :
    Trace.trace j c (terminalUnion D) =
      ⋃ t : CriticalTerminal D j c, Set.Icc (terminalTraceLo D j c t) (terminalTraceHi D j c t) := by
  apply Set.Subset.antisymm
  · intro r hr
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hr
    have hrect := (Trace.mem_trace_rect j c r (D.terminal t)).mp ht
    have hs := D.terminal_line_site t j c hc hrect.1.1 hrect.1.2
    exact Set.mem_iUnion.mpr ⟨⟨t, hs⟩, hrect.2⟩
  · intro r hr
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hr
    apply Set.mem_iUnion.mpr
    refine ⟨t.val, ?_⟩
    change r ∈ Trace.trace j c (D.terminal t.val).closed
    rw [critical_terminal_trace D j c t]
    exact ht

theorem terminalTrace_disjoint {L K T : Type*} [Fintype L] [Fintype K] [Fintype T]
    (D : AttachmentInput L K T) (j : Fin 2) (c : ℝ) :
    ∀ t u : CriticalTerminal D j c, t ≠ u →
      Disjoint (Set.Icc (terminalTraceLo D j c t) (terminalTraceHi D j c t))
        (Set.Icc (terminalTraceLo D j c u) (terminalTraceHi D j c u)) := by
  intro t u htu
  rw [← critical_terminal_trace, ← critical_terminal_trace]
  apply Set.disjoint_left.mpr
  intro r hr ht
  exact Set.disjoint_left.mp (D.terminals_disjoint t.val u.val
    (fun heq => htu (Subtype.ext heq))) hr ht

/-- All terminal-guard premises are derived from AttachmentInput.  A finite
generic route family is the only added geometric material; its crossings do
not need distinct coordinates. -/
theorem input_terminal_trace_isolation {L K T I : Type*}
    [Fintype L] [Fintype K] [Fintype T] [Fintype I]
    (D : AttachmentInput L K T) (x y : I → PlanePoint)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (j : Fin 2) (c : ℝ) (hc : c ∈ D.critical j)
    (hg : ∀ i, c ≠ x i j ∧ c ≠ y i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Function.Injective (fun t : CriticalTerminal D j c =>
        connectedComponentIn (Trace.trace j c (Trace.tubeUnion x y ε hε ∪ terminalUnion D))
          (D.site t.val (Trace.other j))) := by
  have hsite (t : CriticalTerminal D j c) :
      D.site t.val (Trace.other j) ∈
        Set.Icc (terminalTraceLo D j c t) (terminalTraceHi D j c t) :=
    (interior_subset (D.site_interior t.val)) (Trace.other j)
  have hpresent (t : CriticalTerminal D j c) :
      D.site t.val (Trace.other j) ∈ Trace.trace j c (terminalUnion D) := by
    rw [terminalUnion_trace D j c hc]
    exact Set.mem_iUnion.mpr ⟨t, hsite t⟩
  have hcoverage : Trace.trace j c (terminalUnion D) ⊆
      ⋃ t : CriticalTerminal D j c, Set.Icc (terminalTraceLo D j c t) (terminalTraceHi D j c t) := by
    rw [terminalUnion_trace D j c hc]
  simpa only [Trace.trace_union] using Trace.fixed_terminal_sites_isolated x y j c ha hg
    (terminalTraceLo D j c) (terminalTraceHi D j c) (fun t => D.site t.val (Trace.other j))
    (fun t => ((D.terminal t.val).positive (Trace.other j)).le)
    (terminalTrace_disjoint D j c) hsite (Trace.trace j c (terminalUnion D)) hcoverage hpresent

/-- One positive width works for every future support line simultaneously.
There is no nonemptiness requirement on the line, route, or terminal families. -/
theorem input_terminal_trace_isolation_all {L K T I : Type*}
    [Fintype L] [Fintype K] [Fintype T] [Fintype I]
    (D : AttachmentInput L K T) (x y : I → PlanePoint)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ j c, c ∈ D.critical j → ∀ i, c ≠ x i j ∧ c ≠ y i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ → ∀ j c,
      c ∈ D.critical j →
      Function.Injective (fun t : CriticalTerminal D j c =>
        connectedComponentIn (Trace.trace j c (Trace.tubeUnion x y ε hε ∪ terminalUnion D))
          (D.site t.val (Trace.other j))) := by
  classical
  let Line := (j : Fin 2) × {c : ℝ // c ∈ D.critical j}
  have hex (l : Line) := input_terminal_trace_isolation D x y ha
    l.1 l.2.val l.2.property (hg l.1 l.2.val l.2.property)
  choose d hd hiso using hex
  obtain ⟨δ, hδ, hbound⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ j c hc
  exact hiso ⟨j, ⟨c, hc⟩⟩ ε hε (hεδ.trans (hbound _))

theorem isolated_sites_of_global_material {L K T : Type*}
    [Fintype L] [Fintype K] [Fintype T] (D : AttachmentInput L K T)
    (profile : L → Profile) (M : Set PlanePoint)
    (hterminal : ∀ t, (D.terminal t).closed ⊆ (profile (D.terminal_label t)).carrier)
    (hsub : ∀ a, (profile a).carrier ⊆ M)
    (hglobal : ∀ j c, c ∈ D.critical j →
      Function.Injective (fun t : {t : T // D.site t j = c} =>
        connectedComponentIn (Trace.trace j c M) (D.site t.val (Trace.other j)))) :
    ∀ j c, c ∈ D.critical j →
      Function.Injective (fun t : {t : T // D.site t j = c} =>
        connectedComponentIn (Trace.trace j c (profile (D.terminal_label t.val)).carrier)
          (D.site t.val (Trace.other j))) := by
  intro j c hc
  apply Trace.isolated_sites_of_global_trace
    (fun t : {t : T // D.site t j = c} =>
      Trace.trace j c (profile (D.terminal_label t.val)).carrier)
    (Trace.trace j c M) (fun t => D.site t.val (Trace.other j))
  · intro t
    change Trace.linePoint j c (D.site t.val (Trace.other j)) ∈
      (profile (D.terminal_label t.val)).carrier
    have heq : Trace.linePoint j c (D.site t.val (Trace.other j)) = D.site t.val := by
      simpa only [t.property] using Trace.linePoint_coordinates j (D.site t.val)
    rw [heq]
    exact hterminal t.val (interior_subset (D.site_interior t.val))
  · intro t r hr
    exact hsub (D.terminal_label t.val) hr
  · exact hglobal j c hc

/-- The exact `AttachmentOutput.isolated_sites` field follows from the
concrete finite route/terminal envelope.  Profiles may be thinned anywhere
inside that envelope as long as every assigned terminal is retained. -/
theorem input_tube_profiles_isolated {L K T I : Type*}
    [Fintype L] [Fintype K] [Fintype T] [Fintype I]
    (D : AttachmentInput L K T) (x y : I → PlanePoint)
    (ha : ∀ i, Rectilinear.Aligned (x i) (y i))
    (hg : ∀ j c, c ∈ D.critical j → ∀ i, c ≠ x i j ∧ c ≠ y i j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∀ profile : L → Profile,
      (∀ t, (D.terminal t).closed ⊆ (profile (D.terminal_label t)).carrier) →
      (∀ a, (profile a).carrier ⊆ Trace.tubeUnion x y ε hε ∪ terminalUnion D) →
      ∀ j c, c ∈ D.critical j →
        Function.Injective (fun t : {t : T // D.site t j = c} =>
          connectedComponentIn (Trace.trace j c (profile (D.terminal_label t.val)).carrier)
            (D.site t.val (Trace.other j))) := by
  obtain ⟨δ, hδ, hiso⟩ := input_terminal_trace_isolation_all D x y ha hg
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hbound profile hterminal hsub
  exact isolated_sites_of_global_material D profile _ hterminal hsub (hiso ε hε hbound)

#print axioms isolated_sites_of_global_material
#print axioms input_terminal_trace_isolation
#print axioms input_terminal_trace_isolation_all
#print axioms input_tube_profiles_isolated

end

end Conj1.LetterA.Forest
