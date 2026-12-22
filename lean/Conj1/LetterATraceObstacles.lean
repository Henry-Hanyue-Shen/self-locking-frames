import Conj1.LetterATraceFamily
import Conj1.LetterAForestInitial

/-! The computed section intervals are concrete degenerate planar boxes,
so the initial forest complement theorem applies directly to them. -/

noncomputable section

namespace Conj1.LetterA.Trace

def intervalBox (j : Fin 2) (c l u : ℝ) (hlu : l ≤ u) : Detour.ClosedBox where
  lo := linePoint j c l
  hi := linePoint j c u
  ordered k := by simp only [linePoint]; split_ifs <;> first | exact le_rfl | exact hlu

theorem intervalBox_carrier (j : Fin 2) (c l u : ℝ) (hlu : l ≤ u) :
    (intervalBox j c l u hlu).carrier = linePoint j c '' Set.Icc l u := by
  apply Set.Subset.antisymm
  · intro p hp
    have hj := hp j
    have ho := hp (other j)
    simp only [intervalBox, linePoint_fixed] at hj
    simp only [intervalBox, linePoint_other] at ho
    have heq : p j = c := le_antisymm hj.2 hj.1
    refine ⟨p (other j), ho, ?_⟩
    rw [← heq]
    exact linePoint_coordinates j p
  · rintro p ⟨r, hr, rfl⟩ k
    change linePoint j c l k ≤ linePoint j c r k ∧ linePoint j c r k ≤ linePoint j c u k
    simp only [linePoint]
    split_ifs <;> first | exact ⟨le_rfl, le_rfl⟩ | exact hr

def sectionObstacle {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ)
    (C : FamilySectionPiece q normal b t) : Detour.ClosedBox :=
  intervalBox (traceIndex b (normal C.1)) (support C.1) (sInf C.2.val) (sSup C.2.val)
    (tracePieces_positive (q C.1).rectangles (traceIndex (normal C.1) b) t C.2.property).1.le

theorem sectionObstacle_carrier {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (C : FamilySectionPiece q normal b t) :
    (sectionObstacle q normal support b t C).carrier =
      planarFamilyPiece q normal support b t hab C := by
  rw [sectionObstacle, intervalBox_carrier, planarFamilyPiece_interval]
  congr 1
  exact (tracePieces_positive (q C.1).rectangles (traceIndex (normal C.1) b) t C.2.property).2.symm

theorem sectionObstacle_pairwise {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (hsep : Pairwise (fun u v =>
      Disjoint (planeSection (polygonSet (normal u) (support u) (q u)) b t)
        (planeSection (polygonSet (normal v) (support v) (q v)) b t))) :
    Pairwise (fun C D : FamilySectionPiece q normal b t =>
      Disjoint (sectionObstacle q normal support b t C).carrier
        (sectionObstacle q normal support b t D).carrier) := by
  intro C D hne
  rw [sectionObstacle_carrier q normal support b t hab,
    sectionObstacle_carrier q normal support b t hab]
  exact planarFamilyPiece_pairwise q normal support b t hab hsep hne

theorem sectionObstacles_complement_pathConnected {V : Type*} [Fintype V]
    (q : V → Profile) (normal : V → Axis) (support : V → ℝ)
    (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (hsep : Pairwise (fun u v =>
      Disjoint (planeSection (polygonSet (normal u) (support u) (q u)) b t)
        (planeSection (polygonSet (normal v) (support v) (q v)) b t))) :
    IsPathConnected (⋃ C : FamilySectionPiece q normal b t,
      (sectionObstacle q normal support b t C).carrier)ᶜ := by
  exact Detour.closedBoxes_complement_pathConnected (sectionObstacle q normal support b t)
    (fun _ _ h => sectionObstacle_pairwise q normal support b t hab hsep h)

theorem sectionObstacle_union {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b) :
    (⋃ C : FamilySectionPiece q normal b t, (sectionObstacle q normal support b t C).carrier) =
      ⋃ v, b.project '' planeSection (polygonSet (normal v) (support v) (q v)) b t := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨C, hpC⟩ := Set.mem_iUnion.mp hp
    rw [sectionObstacle_carrier q normal support b t hab] at hpC
    obtain ⟨x, hx, hxp⟩ := hpC
    apply Set.mem_iUnion.mpr
    refine ⟨C.1, x, ?_, hxp⟩
    exact sectionPieceSegment_subset (hab C.1) (support C.1) t (q C.1) C.2 hx
  · intro p hp
    obtain ⟨v, x, hx, hxp⟩ := Set.mem_iUnion.mp hp
    change x ∈ polygonSet (normal v) (support v) (q v) ∩ {p : Point | p b = t} at hx
    rw [polygon_section_decomposition (hab v)] at hx
    obtain ⟨C, hxC⟩ := Set.mem_iUnion.mp hx
    apply Set.mem_iUnion.mpr
    refine ⟨⟨v, C⟩, ?_⟩
    rw [sectionObstacle_carrier q normal support b t hab]
    exact ⟨x, hxC, hxp⟩

/-- The complement of all ACTUAL earlier traces is path-connected.  This
is obtained from their canonical interval decomposition, not assumed as a
routing input and not obtained by filling their convex hulls. -/
theorem actual_sections_complement_pathConnected {V : Type*} [Fintype V]
    (q : V → Profile) (normal : V → Axis) (support : V → ℝ)
    (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (hsep : Pairwise (fun u v =>
      Disjoint (planeSection (polygonSet (normal u) (support u) (q u)) b t)
        (planeSection (polygonSet (normal v) (support v) (q v)) b t))) :
    IsPathConnected (⋃ v,
      b.project '' planeSection (polygonSet (normal v) (support v) (q v)) b t)ᶜ := by
  rw [← sectionObstacle_union q normal support b t hab]
  exact sectionObstacles_complement_pathConnected q normal support b t hab hsep

#print axioms sectionObstacle_pairwise
#print axioms actual_sections_complement_pathConnected

end Conj1.LetterA.Trace
