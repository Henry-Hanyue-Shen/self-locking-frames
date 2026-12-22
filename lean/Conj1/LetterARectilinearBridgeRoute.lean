import Conj1.LetterARectilinearConnector

/-! Pinned endpoint pieces for joining distinct forest components. The
interior of each end guard permits only its prescribed straight segment. -/

namespace Conj1.LetterA.Rectilinear

theorem GReach.mono {C : Fin 2 → Finset ℝ} {U W : Set PlanePoint}
    {x y : PlanePoint} (h : GReach C U x y) (hUW : U ⊆ W) : GReach C W x y := by
  induction h with
  | refl hx hg => exact .refl (hUW hx) hg
  | tail hxy hyz hg ih => exact ih.tail ⟨hyz.aligned, hyz.contained.trans hUW⟩ hg

theorem GReach.start_good {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x y : PlanePoint} (h : GReach C U x y) : Good C x := by
  induction h with
  | refl hx hg => exact hg
  | tail hxy hyz hg ih => exact ih

theorem GReach.symm {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    {x y : PlanePoint} (h : GReach C U x y) : GReach C U y x := by
  induction h with
  | refl hx hg => exact .refl hx hg
  | @tail a b hxa hab hgb ih =>
    exact ((GReach.refl (hab.contained (right_mem_segment _ _)) hgb).tail
      hab.symm hxa.end_good).trans ih

def bridgeDomain (U : Set PlanePoint) (x p y q : PlanePoint) : Set PlanePoint :=
  (U ∪ segment x p) ∪ segment y q

theorem bridgeDomain_swap (U : Set PlanePoint) (x p y q : PlanePoint) :
    bridgeDomain U x p y q = bridgeDomain U y q x p := by
  unfold bridgeDomain
  ac_rfl

theorem bridgeDomain_source_material {U E : Set PlanePoint} {r R : Rect}
    {x p y q : PlanePoint} {j : Fin 2}
    (hU : Disjoint U (r.closed ∪ E)) (hsource : Disjoint (segment x p) E)
    (htarget : Disjoint (segment y q) (r.closed ∪ E)) (hhi : r.hi j < R.hi j) :
    bridgeDomain U x p y q ∩ (r.closed ∪ E) ⊆ segment x p ∧
      ∀ z ∈ bridgeDomain U x p y q ∩ (r.closed ∪ E), z j < R.hi j := by
  have hloc : bridgeDomain U x p y q ∩ (r.closed ∪ E) ⊆ segment x p := by
    rintro z ⟨(hzU | hzxp) | hzyq, hzM⟩
    · exact False.elim (Set.disjoint_left.mp hU hzU hzM)
    · exact hzxp
    · exact False.elim (Set.disjoint_left.mp htarget hzyq hzM)
  refine ⟨hloc, ?_⟩
  intro z hz
  rcases hz.2 with hzr | hzE
  · exact (hzr j).2.trans_lt hhi
  · exact False.elim (Set.disjoint_left.mp hsource (hloc hz) hzE)

theorem exists_pinned_bridge_chain {C : Fin 2 → Finset ℝ} {U : Set PlanePoint}
    (hU : IsOpen U) (hc : IsPreconnected U) {x p y q : PlanePoint}
    (hp : p ∈ U) (hq : q ∈ U) (hgx : Good C x) (hgp : Good C p)
    (hgy : Good C y) (hgq : Good C q) (hxp : Aligned x p) (hyq : Aligned y q) :
    ∃ ps, GenericMinimalChain C (bridgeDomain U x p y q) x ps y := by
  let S := bridgeDomain U x p y q
  have hUS : U ⊆ S := fun _ hu => Or.inl (Or.inl hu)
  have hxs : x ∈ S := Or.inl (Or.inr (left_mem_segment _ _))
  have hxpS : Step S x p := ⟨hxp, fun _ hs => Or.inl (Or.inr hs)⟩
  have hyqS : Step S y q := ⟨hyq, fun _ hs => Or.inr hs⟩
  have hroute := (greach_of_isOpen_isPreconnected hU hc hp hq hgp hgq).mono hUS
  have hfull : GReach C S x y :=
    (((GReach.refl hxs hgx).tail hxpS hgp).trans hroute).tail hyqS.symm hgy
  exact exists_generic_minimal_chain hfull

theorem bridgeDomain_guard_left {U A : Set PlanePoint} {x p y q : PlanePoint}
    (hUA : Disjoint U A) (hother : Disjoint (segment y q) A) :
    bridgeDomain U x p y q ∩ A ⊆ segment x p := by
  rintro z ⟨(hzU | hzx) | hzy, hzA⟩
  · exact False.elim (Set.disjoint_left.mp hUA hzU hzA)
  · exact hzx
  · exact False.elim (Set.disjoint_left.mp hother hzy hzA)

theorem bridgeDomain_guard_right {U B : Set PlanePoint} {x p y q : PlanePoint}
    (hUB : Disjoint U B) (hother : Disjoint (segment x p) B) :
    bridgeDomain U x p y q ∩ B ⊆ segment y q := by
  rintro z ⟨(hzU | hzx) | hzy, hzB⟩
  · exact False.elim (Set.disjoint_left.mp hUB hzU hzB)
  · exact False.elim (Set.disjoint_left.mp hother hzx hzB)
  · exact hzy

/-- Construct the bridge in a restricted set with one-dimensional end
pieces, while taking its thin disk neighbourhood in a larger open safe
domain. Thus the chosen path cannot wander into either protected end zone. -/
theorem exists_pinned_bridge_connector {C : Fin 2 → Finset ℝ}
    {U W A B : Set PlanePoint} (hU : IsOpen U) (hc : IsPreconnected U)
    (hW : IsOpen W) {x p y q : PlanePoint}
    (hp : p ∈ U) (hq : q ∈ U) (hgx : Good C x) (hgp : Good C p)
    (hgy : Good C y) (hgq : Good C q) (hxp : Aligned x p) (hyq : Aligned y q)
    (hUW : U ⊆ W) (hxpW : segment x p ⊆ W) (hyqW : segment y q ⊆ W)
    (hUA : Disjoint U A) (hUB : Disjoint U B)
    (hqA : Disjoint (segment y q) A) (hpB : Disjoint (segment x p) B) :
    ∃ ps, GenericMinimalChain C (bridgeDomain U x p y q) x ps y ∧
      chainTrace x ps ∩ A ⊆ segment x p ∧ chainTrace x ps ∩ B ⊆ segment y q ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
        Nonempty (TubeConnector C W x y ps ε hε) := by
  obtain ⟨ps, hmin⟩ := exists_pinned_bridge_chain hU hc hp hq hgx hgp hgy hgq hxp hyq
  have hSW : bridgeDomain U x p y q ⊆ W :=
    Set.union_subset (Set.union_subset hUW hxpW) hyqW
  refine ⟨ps, hmin, ?_, ?_, hmin.exists_connector_in_larger_open hW hSW⟩
  · exact (Set.inter_subset_inter_left A hmin.1.1.trace_subset).trans
      (bridgeDomain_guard_left hUA hqA)
  · exact (Set.inter_subset_inter_left B hmin.1.1.trace_subset).trans
      (bridgeDomain_guard_right hUB hpB)

#print axioms exists_pinned_bridge_chain
#print axioms exists_pinned_bridge_connector

end Conj1.LetterA.Rectilinear
