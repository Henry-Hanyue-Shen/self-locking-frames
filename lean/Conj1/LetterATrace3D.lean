import Conj1.LetterATrace

/-! Transfer planar trace components into exact prescribed-plane sections.
The resulting finite family consists of disjoint nondegenerate 3D segments,
with no convex-hull replacement of disconnected traces. -/

noncomputable section

namespace Conj1.LetterA.Trace

def traceIndex (a b : Axis) : Fin 2 := if b = a.tangent 0 then 0 else 1

def remaining (a b : Axis) : Axis :=
  match a, b with
  | .x, .y | .y, .x => .z
  | .x, .z | .z, .x => .y
  | _, _ => .x

def jointPoint (a b : Axis) (s t r : ℝ) : Point :=
  fun d => if d = a then s else if d = b then t else r

theorem remaining_ne_first {a b : Axis} (hab : a ≠ b) : remaining a b ≠ a := by
  cases a <;> cases b <;> simp_all [remaining]

theorem remaining_ne_second {a b : Axis} (hab : a ≠ b) : remaining a b ≠ b := by
  cases a <;> cases b <;> simp_all [remaining]

@[simp] theorem jointPoint_first (a b : Axis) (s t r : ℝ) :
    jointPoint a b s t r a = s := by simp [jointPoint]

theorem jointPoint_second {a b : Axis} (hab : a ≠ b) (s t r : ℝ) :
    jointPoint a b s t r b = t := by simp [jointPoint, Ne.symm hab]

theorem jointPoint_remaining {a b : Axis} (hab : a ≠ b) (s t r : ℝ) :
    jointPoint a b s t r (remaining a b) = r := by
  simp [jointPoint, remaining_ne_first hab, remaining_ne_second hab]

theorem jointPoint_coordinates {a b : Axis} (hab : a ≠ b) (p : Point) :
    jointPoint a b (p a) (p b) (p (remaining a b)) = p := by
  funext d
  cases a <;> cases b <;> cases d <;> simp_all [jointPoint, remaining]

theorem jointPoint_project_first {a b : Axis} (hab : a ≠ b) (s t r : ℝ) :
    a.project (jointPoint a b s t r) = linePoint (traceIndex a b) t r := by
  funext k
  cases a <;> cases b <;> fin_cases k <;>
    simp_all [jointPoint, traceIndex, linePoint, Axis.project, Axis.tangent]

theorem jointPoint_project_second {a b : Axis} (hab : a ≠ b) (s t r : ℝ) :
    b.project (jointPoint a b s t r) = linePoint (traceIndex b a) s r := by
  funext k
  cases a <;> cases b <;> fin_cases k <;>
    simp_all [jointPoint, traceIndex, linePoint, Axis.project, Axis.tangent]

theorem polygon_section {a b : Axis} (hab : a ≠ b) (s t : ℝ) (q : Profile) :
    polygonSet a s q ∩ {p : Point | p b = t} =
      jointPoint a b s t '' trace (traceIndex a b) t q.carrier := by
  apply Set.Subset.antisymm
  · intro p hp
    have heq : jointPoint a b s t (p (remaining a b)) = p := by
      rw [← hp.1.1, ← hp.2]
      exact jointPoint_coordinates hab p
    refine ⟨p (remaining a b), ?_, heq⟩
    change linePoint (traceIndex a b) t (p (remaining a b)) ∈ q.carrier
    rw [← jointPoint_project_first hab s t, heq]
    exact hp.1.2
  · rintro p ⟨r, hr, rfl⟩
    refine ⟨⟨jointPoint_first _ _ _ _ _, ?_⟩, jointPoint_second hab _ _ _⟩
    rw [jointPoint_project_first hab]
    exact hr

def sectionSegment {a b : Axis} (hab : a ≠ b) (s t l u : ℝ) (hlu : l < u) :
    ContactSegment a b where
  box := {
    lo := jointPoint a b s t l
    hi := jointPoint a b s t u
    ordered := fun d => by simp only [jointPoint]; split_ifs <;> linarith }
  transverse := hab
  flat_first := by simp only [jointPoint_first]
  flat_second := by simp only [jointPoint_second hab]
  positive := fun d hda hdb => by simp [jointPoint, hda, hdb, hlu]

theorem sectionSegment_closed {a b : Axis} (hab : a ≠ b)
    (s t l u : ℝ) (hlu : l < u) :
    (sectionSegment hab s t l u hlu).box.closed =
      jointPoint a b s t '' Set.Icc l u := by
  apply Set.Subset.antisymm
  · intro p hp
    have ha : p a = s := by
      have h := hp a
      change jointPoint a b s t l a ≤ p a ∧ p a ≤ jointPoint a b s t u a at h
      simp only [jointPoint_first] at h
      exact le_antisymm h.2 h.1
    have hb : p b = t := by
      have h := hp b
      change jointPoint a b s t l b ≤ p b ∧ p b ≤ jointPoint a b s t u b at h
      simp only [jointPoint_second hab] at h
      exact le_antisymm h.2 h.1
    refine ⟨p (remaining a b), ?_, ?_⟩
    · have h := hp (remaining a b)
      simpa only [sectionSegment, jointPoint_remaining hab] using h
    · rw [← ha, ← hb]
      exact jointPoint_coordinates hab p
  · rintro p ⟨r, hr, rfl⟩ d
    change jointPoint a b s t l d ≤ jointPoint a b s t r d ∧
      jointPoint a b s t r d ≤ jointPoint a b s t u d
    simp only [jointPoint]
    split_ifs <;> exact (by first | exact ⟨le_rfl, le_rfl⟩ | exact hr)

def SectionPiece (q : Profile) (a b : Axis) (t : ℝ) :=
  {C : Set ℝ // C ∈ tracePieces q.rectangles (traceIndex a b) t}

instance sectionPieceFintype (q : Profile) (a b : Axis) (t : ℝ) :
    Fintype (SectionPiece q a b t) := by
  classical
  unfold SectionPiece
  infer_instance

def sectionPieceSegment {a b : Axis} (hab : a ≠ b) (s t : ℝ) (q : Profile)
    (C : SectionPiece q a b t) : ContactSegment a b :=
  sectionSegment hab s t (sInf C.val) (sSup C.val)
    (tracePieces_positive q.rectangles (traceIndex a b) t C.property).1

theorem sectionPieceSegment_closed {a b : Axis} (hab : a ≠ b) (s t : ℝ) (q : Profile)
    (C : SectionPiece q a b t) :
    (sectionPieceSegment hab s t q C).box.closed = jointPoint a b s t '' C.val := by
  rw [sectionPieceSegment, sectionSegment_closed,
    ← (tracePieces_positive q.rectangles (traceIndex a b) t C.property).2]

theorem polygon_section_decomposition {a b : Axis} (hab : a ≠ b)
    (s t : ℝ) (q : Profile) :
    polygonSet a s q ∩ {p : Point | p b = t} =
      ⋃ C : SectionPiece q a b t, (sectionPieceSegment hab s t q C).box.closed := by
  rw [polygon_section hab s t q]
  apply Set.Subset.antisymm
  · rintro p ⟨r, hr, rfl⟩
    have htrace : r ∈ trace (traceIndex a b) t (profileSet q.rectangles) := hr
    rw [← tracePieces_cover] at htrace
    obtain ⟨C, hC, hrC⟩ := Set.mem_iUnion₂.mp htrace
    apply Set.mem_iUnion.mpr
    refine ⟨⟨C, hC⟩, ?_⟩
    rw [sectionPieceSegment_closed]
    exact ⟨r, hrC, rfl⟩
  · intro p hp
    obtain ⟨C, hpC⟩ := Set.mem_iUnion.mp hp
    rw [sectionPieceSegment_closed] at hpC
    obtain ⟨r, hr, rfl⟩ := hpC
    refine ⟨r, ?_, rfl⟩
    change r ∈ trace (traceIndex a b) t (profileSet q.rectangles)
    rw [← tracePieces_cover]
    exact Set.mem_iUnion₂.mpr ⟨C.val, C.property, hr⟩

theorem sectionPieceSegment_pairwise {a b : Axis} (hab : a ≠ b)
    (s t : ℝ) (q : Profile) :
    Pairwise (fun C D : SectionPiece q a b t =>
      Disjoint (sectionPieceSegment hab s t q C).box.closed
        (sectionPieceSegment hab s t q D).box.closed) := by
  intro C D hne
  rw [sectionPieceSegment_closed, sectionPieceSegment_closed]
  apply Set.disjoint_left.mpr
  rintro p ⟨r, hr, hpr⟩ ⟨z, hz, hpz⟩
  have hrz : r = z := by
    have h := congrFun (hpr.trans hpz.symm) (remaining a b)
    simpa only [jointPoint_remaining hab] using h
  subst z
  exact Set.disjoint_left.mp (tracePieces_pairwise q.rectangles (traceIndex a b) t
    C.property D.property (fun h => hne (Subtype.ext h))) hr hz

theorem generic_subsegment_receiver {a b : Axis} (hab : a ≠ b)
    (s t : ℝ) (q : Profile)
    (hg : Generic q.rectangles (traceIndex a b) t)
    (C : SectionPiece q a b t) (l u : ℝ) (hlu : l < u)
    (hl : sInf C.val < l) (hu : u < sSup C.val) :
    (sectionSegment hab s t l u hlu).box.closed ⊆ polygonRelInterior a s q := by
  rw [sectionSegment_closed]
  rintro p ⟨r, hr, rfl⟩
  refine ⟨jointPoint_first _ _ _ _ _, ?_⟩
  rw [jointPoint_project_first hab]
  exact generic_component_interior q.rectangles (traceIndex a b) t r hg C.property
    ⟨hl.trans_le hr.1, hr.2.trans_lt hu⟩

#print axioms polygon_section_decomposition
#print axioms sectionPieceSegment_pairwise
#print axioms generic_subsegment_receiver

end Conj1.LetterA.Trace
