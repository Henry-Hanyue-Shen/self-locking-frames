import Conj1.LetterAModel

/-! Closed-set geometry used by the static representations. -/

namespace Conj1.LetterA

theorem colourIndex_injective : Function.Injective colourIndex := by
  intro a b h
  cases a <;> cases b <;> simp_all [colourIndex]

theorem ContactSegment.nonempty {a b : Axis} (e : ContactSegment a b) :
    e.box.closed.Nonempty :=
  ⟨e.box.lo, fun c => ⟨le_rfl, e.box.ordered c⟩⟩

theorem OrientedSegmentContact.nonempty {a b : Axis} {s t : ℝ} {p q : Profile}
    (h : OrientedSegmentContact a b s t p q) :
    (polygonSet a s p ∩ polygonSet b t q).Nonempty := by
  obtain ⟨e, he, _, _⟩ := h
  rw [he]
  exact e.nonempty

/-- The directed contact field is sufficient for every undirected edge
because the supplied colouring is proper. -/
theorem ZeroRepresentation.contact_graph {V : Type*} {G : SimpleGraph V}
    {χ : V → Axis} {s : V → ℝ} (r : ZeroRepresentation G χ s)
    (hc : ProperColouring G χ) (u v : V) (hne : u ≠ v) :
    G.Adj u v ↔ (polygonSet (χ u) (s u) (r.profile u) ∩
      polygonSet (χ v) (s v) (r.profile v)).Nonempty := by
  constructor
  · intro he
    have hidx : colourIndex (χ u) ≠ colourIndex (χ v) :=
      fun h => hc u v he (colourIndex_injective h)
    rcases lt_or_gt_of_ne hidx with huv | hvu
    · exact (r.edge u v he huv).nonempty
    · obtain ⟨x, hx, hy⟩ := (r.edge v u he.symm hvu).nonempty
      exact ⟨x, hy, hx⟩
  · rintro ⟨x, hx, hy⟩
    by_contra hnot
    exact Set.disjoint_left.mp (r.nonedge u v hne hnot) hx hy

theorem ThickRepresentation.touching_iff {V : Type*} {G : SimpleGraph V}
    {χ : V → Axis} {s : V → ℝ} (r : ThickRepresentation G χ s)
    (u v : V) (hne : u ≠ v) :
    Touching (r.plate u) (r.plate v) ↔ G.Adj u v := by
  constructor
  · rintro ⟨p, hp, hq⟩
    by_contra hnot
    exact Set.disjoint_left.mp (r.nonedge u v hne hnot).disjoint hp hq
  · intro he
    exact Gadgets.faceContact_touching ((r.contact_graph u v hne).mp he)

/-- A box is compact even when one or two coordinate intervals degenerate. -/
theorem box_compact (b : Box) : IsCompact b.closed := by
  rw [Gadgets.box_closed_pi]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

theorem plate_compact (p : Plate) : IsCompact p.solid := by
  have hlist : ∀ bs : List Box, IsCompact {x : Point | ∃ b ∈ bs, x ∈ b.closed} := by
    intro bs
    induction bs with
    | nil => simpa using (isCompact_empty : IsCompact (∅ : Set Point))
    | cons b bs ih =>
      have he : {x : Point | ∃ c ∈ b :: bs, x ∈ c.closed} =
          b.closed ∪ {x : Point | ∃ c ∈ bs, x ∈ c.closed} := by
        ext x
        simp only [Set.mem_setOf_eq, List.mem_cons, Set.mem_union]
        aesop
      rw [he]
      exact (box_compact b).union ih
  exact hlist p.boxes

/-- Compact disjointness gives a genuine positive distance, also in 3D.
This is the same metric argument as the verified planar clearance lemma. -/
theorem strictlySeparated_of_compact {S T : Set Point}
    (hS : IsCompact S) (hT : IsCompact T) (hd : Disjoint S T) :
    StrictlySeparated S T := by
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hS hT.isClosed hd
  refine ⟨r, by exact_mod_cast hr, ?_⟩
  intro x hx y hy
  have hh := h x hx y hy
  rw [edist_nndist, ENNReal.coe_lt_coe] at hh
  have hh' : (r : ℝ) < dist x y := by
    rw [← coe_nndist]
    exact_mod_cast hh
  exact hh'.le

theorem strictlySeparated_plates_of_not_touching (p q : Plate)
    (h : ¬ Touching p q) : StrictlySeparated p.solid q.solid := by
  apply strictlySeparated_of_compact (plate_compact p) (plate_compact q)
  exact Set.disjoint_left.mpr (fun x hx hy => h ⟨x, hx, hy⟩)

theorem parallel_polygons_disjoint (a : Axis) (s t : ℝ) (p q : Profile)
    (hst : s ≠ t) : Disjoint (polygonSet a s p) (polygonSet a t q) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hst (hx.1.symm.trans hy.1)

/-- This uses the entire solid, including seams and all box boundaries. -/
theorem parallel_plates_not_touching (p q : Plate) (hn : p.normal = q.normal)
    (hgap : p.halfThickness + q.halfThickness < |p.support - q.support|) :
    ¬ Touching p q := by
  rintro ⟨x, hx, hy⟩
  have hp := ((BlockTwoNormalCycle.solid_iff p x).mp hx).1
  have hq := ((BlockTwoNormalCycle.solid_iff q x).mp hy).1
  rw [← hn] at hq
  have habs : |p.support - q.support| ≤ p.halfThickness + q.halfThickness := by
    apply abs_le.mpr
    constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]
  exact (not_le_of_gt hgap) habs

theorem parallel_plates_strictlySeparated (p q : Plate)
    (hn : p.normal = q.normal)
    (hgap : p.halfThickness + q.halfThickness < |p.support - q.support|) :
    StrictlySeparated p.solid q.solid :=
  strictlySeparated_plates_of_not_touching p q (parallel_plates_not_touching p q hn hgap)

/-- Finite nonedge families admit one positive margin. This remains valid
when there are no distinct nonedges or the vertex type is empty. -/
theorem uniform_nonedge_clearance {V : Type*} [Fintype V]
    (G : SimpleGraph V) (P : V → Plate)
    (h : ∀ u v, u ≠ v → ¬ G.Adj u v → ¬ Touching (P u) (P v)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u v, u ≠ v → ¬ G.Adj u v →
      ∀ x ∈ (P u).solid, ∀ y ∈ (P v).solid, ε ≤ dist x y := by
  classical
  let J := {e : V × V // e.1 ≠ e.2 ∧ ¬ G.Adj e.1 e.2}
  have hex (e : J) : StrictlySeparated (P e.val.1).solid (P e.val.2).solid :=
    strictlySeparated_plates_of_not_touching _ _
      (h _ _ e.property.1 e.property.2)
  choose r hr hdist using hex
  obtain ⟨ε, hε, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound r hr
  refine ⟨ε, hε, ?_⟩
  intro u v huv hne x hx y hy
  exact (hmin ⟨(u, v), huv, hne⟩).trans
    (hdist ⟨(u, v), huv, hne⟩ x hx y hy)

#print axioms ZeroRepresentation.contact_graph
#print axioms ThickRepresentation.touching_iff
#print axioms plate_compact
#print axioms strictlySeparated_plates_of_not_touching
#print axioms parallel_plates_strictlySeparated
#print axioms uniform_nonedge_clearance

end Conj1.LetterA
