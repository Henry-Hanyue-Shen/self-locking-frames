import Conj1.LetterARectilinearBridgePort

namespace Conj1.LetterA.Rectilinear

def reverseDest (x : PlanePoint) : List PlanePoint → List PlanePoint
  | [] => []
  | a :: ps => reverseDest a ps ++ [x]

@[simp] theorem reverseDest_length (x : PlanePoint) (ps : List PlanePoint) :
    (reverseDest x ps).length = ps.length := by
  induction ps generalizing x with
  | nil => rfl
  | cons a ps ih => simp [reverseDest, ih]

theorem reverseDest_mem {x z : PlanePoint} {ps : List PlanePoint}
    (hz : z ∈ reverseDest x ps) : z ∈ x :: ps := by
  induction ps generalizing x with
  | nil => simpa [reverseDest] using hz
  | cons a ps ih =>
    simp only [reverseDest, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact List.mem_cons_of_mem _ (ih hz)
    · simp

theorem Chain.reverse {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : Chain U x ps y) : Chain U y (reverseDest x ps) x := by
  induction h with
  | nil hx => exact .nil hx
  | cons hxa hrest ih => exact ih.append_step hxa.symm

theorem GenericChain.reverse {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x y : PlanePoint} {ps : List PlanePoint} (h : GenericChain C U x ps y) :
    GenericChain C U y (reverseDest x ps) x := by
  refine ⟨h.1.reverse, ?_⟩
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact h.2 _ h.1.end_mem_vertices
  · exact h.2 _ (reverseDest_mem hz)

theorem GenericMinimalChain.reverse {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x y : PlanePoint} {ps : List PlanePoint} (h : GenericMinimalChain C U x ps y) :
    GenericMinimalChain C U y (reverseDest x ps) x := by
  refine ⟨h.1.reverse, ?_⟩
  intro qs hq
  have hn := h.2 _ hq.reverse
  simpa using hn

theorem chainTrace_start_mem (x : PlanePoint) (ps : List PlanePoint) : x ∈ chainTrace x ps := by
  cases ps with
  | nil => simp [chainTrace]
  | cons a ps => exact Or.inl (left_mem_segment _ _)

theorem Chain.trace_append {U : Set PlanePoint} {x a : PlanePoint} {pre : List PlanePoint}
    (h : Chain U x pre a) (post : List PlanePoint) :
    chainTrace x (pre ++ post) = chainTrace x pre ∪ chainTrace a post := by
  induction h with
  | nil hx =>
    change chainTrace _ post = {_} ∪ chainTrace _ post
    exact (Set.union_eq_right.mpr (Set.singleton_subset_iff.mpr (chainTrace_start_mem _ post))).symm
  | cons hxa hrest ih =>
    simpa only [List.cons_append, chainTrace, Set.union_assoc] using
      (congrArg (fun S => segment _ _ ∪ S) ih)

theorem Chain.trace_reverse {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : Chain U x ps y) : chainTrace y (reverseDest x ps) = chainTrace x ps := by
  induction h with
  | nil hx => rfl
  | @cons x a y ps hxa hrest ih =>
    change chainTrace y (reverseDest a ps ++ [x]) = segment x a ∪ chainTrace a ps
    rw [hrest.reverse.trace_append, ih]
    have he : chainTrace a [x] = segment a x := by
      exact Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (right_mem_segment _ _))
    rw [he, segment_symm a x, Set.union_comm]

theorem Chain.tubeCarrier_start_square (ε : ℝ) (hε : 0 < ε)
    (x : PlanePoint) (ps : List PlanePoint) :
    (Trace.tubeRect x x ε hε).closed ⊆ tubeCarrier ε hε x ps := by
  cases ps with
  | nil => exact Set.Subset.rfl
  | cons a ps =>
    have hs : (Trace.tubeRect x x ε hε).closed ⊆ (Trace.tubeRect x a ε hε).closed := by
      have hi := endpoint_square_subset_tube a x ε hε
      have he : Trace.tubeRect a x ε hε = Trace.tubeRect x a ε hε := by
        unfold Trace.tubeRect
        congr 1 <;> funext j <;> simp [min_comm, max_comm]
      rwa [he] at hi
    exact hs.trans Set.subset_union_left

theorem Chain.tubeCarrier_append {U : Set PlanePoint} {x a : PlanePoint} {pre : List PlanePoint}
    (h : Chain U x pre a) (post : List PlanePoint) (ε : ℝ) (hε : 0 < ε) :
    tubeCarrier ε hε x (pre ++ post) = tubeCarrier ε hε x pre ∪ tubeCarrier ε hε a post := by
  induction h with
  | nil hx =>
    exact (Set.union_eq_right.mpr (Chain.tubeCarrier_start_square ε hε _ post)).symm
  | cons hxa hrest ih =>
    simpa only [List.cons_append, tubeCarrier, Set.union_assoc] using
      (congrArg (fun S => (Trace.tubeRect _ _ ε hε).closed ∪ S) ih)

theorem Chain.tubeCarrier_reverse {U : Set PlanePoint} {x y : PlanePoint} {ps : List PlanePoint}
    (h : Chain U x ps y) (ε : ℝ) (hε : 0 < ε) :
    tubeCarrier ε hε y (reverseDest x ps) = tubeCarrier ε hε x ps := by
  induction h with
  | nil hx => rfl
  | @cons x a y ps hxa hrest ih =>
    change tubeCarrier ε hε y (reverseDest a ps ++ [x]) =
      (Trace.tubeRect x a ε hε).closed ∪ tubeCarrier ε hε a ps
    rw [hrest.reverse.tubeCarrier_append, ih]
    have he : tubeCarrier ε hε a [x] = (Trace.tubeRect a x ε hε).closed :=
      Set.union_eq_left.mpr (endpoint_square_subset_tube a x ε hε)
    have hs : Trace.tubeRect a x ε hε = Trace.tubeRect x a ε hε := by
      unfold Trace.tubeRect
      congr 1 <;> funext j <;> simp [min_comm, max_comm]
    rw [he, hs, Set.union_comm]

#print axioms GenericMinimalChain.reverse
#print axioms Chain.trace_reverse
#print axioms Chain.tubeCarrier_reverse

end Conj1.LetterA.Rectilinear
