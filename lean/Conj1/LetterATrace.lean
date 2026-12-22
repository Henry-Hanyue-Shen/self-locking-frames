import Conj1.LetterAIntervals
import Conj1.GlueGeomProfiles

/-! Exact one-dimensional traces of finite rectangle profiles.  Normalization
uses actual connected components, so intervals touching at an endpoint are
merged automatically.  Genericity is needed for crossing collars, not for
the finite interval decomposition itself. -/

noncomputable section

namespace Conj1.LetterA.Trace

def other (j : Fin 2) : Fin 2 := if j = 0 then 1 else 0

def linePoint (j : Fin 2) (c t : ℝ) : PlanePoint :=
  fun k => if k = j then c else t

def trace (j : Fin 2) (c : ℝ) (S : Set PlanePoint) : Set ℝ :=
  {t | linePoint j c t ∈ S}

theorem other_ne (j : Fin 2) : other j ≠ j := by
  fin_cases j <;> simp [other]

@[simp] theorem linePoint_fixed (j : Fin 2) (c t : ℝ) : linePoint j c t j = c := by
  simp [linePoint]

@[simp] theorem linePoint_other (j : Fin 2) (c t : ℝ) :
    linePoint j c t (other j) = t := by
  simp [linePoint, other_ne]

theorem eq_fixed_or_other (j k : Fin 2) : k = j ∨ k = other j := by
  fin_cases j <;> fin_cases k <;> simp [other]

theorem mem_trace_rect (j : Fin 2) (c t : ℝ) (r : Rect) :
    t ∈ trace j c r.closed ↔
      (r.lo j ≤ c ∧ c ≤ r.hi j) ∧
        (r.lo (other j) ≤ t ∧ t ≤ r.hi (other j)) := by
  constructor
  · intro h
    exact ⟨by simpa using h j, by simpa using h (other j)⟩
  · rintro ⟨hj, ho⟩ k
    rcases eq_fixed_or_other j k with rfl | rfl
    · simpa using hj
    · simpa using ho

def Active (rs : List Rect) (j : Fin 2) (c : ℝ) :=
  {i : Fin rs.length // (rs.get i).lo j ≤ c ∧ c ≤ (rs.get i).hi j}

instance activeFintype (rs : List Rect) (j : Fin 2) (c : ℝ) :
    Fintype (Active rs j c) := by
  classical
  unfold Active
  infer_instance

def activeLo (rs : List Rect) (j : Fin 2) (c : ℝ) (i : Active rs j c) : ℝ :=
  (rs.get i.val).lo (other j)

def activeHi (rs : List Rect) (j : Fin 2) (c : ℝ) (i : Active rs j c) : ℝ :=
  (rs.get i.val).hi (other j)

theorem active_positive (rs : List Rect) (j : Fin 2) (c : ℝ) (i : Active rs j c) :
    activeLo rs j c i < activeHi rs j c i :=
  (rs.get i.val).positive (other j)

theorem trace_profileSet (rs : List Rect) (j : Fin 2) (c : ℝ) :
    trace j c (profileSet rs) = intervalUnion (activeLo rs j c) (activeHi rs j c) := by
  ext t
  constructor
  · rintro ⟨r, hr, ht⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    have h := (mem_trace_rect j c t (rs.get i)).mp ht
    exact mem_intervalUnion.mpr ⟨⟨i, h.1⟩, h.2⟩
  · intro ht
    obtain ⟨i, hi⟩ := mem_intervalUnion.mp ht
    refine ⟨rs.get i.val, List.get_mem _ _, ?_⟩
    exact (mem_trace_rect j c t _).mpr ⟨i.property, hi⟩

def tracePieces (rs : List Rect) (j : Fin 2) (c : ℝ) : Finset (Set ℝ) :=
  componentPieces (activeLo rs j c) (activeHi rs j c)

theorem tracePieces_cover (rs : List Rect) (j : Fin 2) (c : ℝ) :
    (⋃ C ∈ tracePieces rs j c, C) = trace j c (profileSet rs) := by
  rw [trace_profileSet]
  exact componentPieces_cover _ _ (active_positive rs j c)

theorem tracePieces_positive (rs : List Rect) (j : Fin 2) (c : ℝ)
    {C : Set ℝ} (hC : C ∈ tracePieces rs j c) :
    sInf C < sSup C ∧ C = Set.Icc (sInf C) (sSup C) :=
  componentPieces_positive _ _ (active_positive rs j c) hC

theorem tracePieces_pairwise (rs : List Rect) (j : Fin 2) (c : ℝ) :
    (tracePieces rs j c : Set (Set ℝ)).Pairwise Disjoint :=
  componentPieces_pairwise _ _

theorem trace_component_mem (rs : List Rect) (j : Fin 2) (c t : ℝ)
    (ht : t ∈ trace j c (profileSet rs)) :
    connectedComponentIn (trace j c (profileSet rs)) t ∈ tracePieces rs j c := by
  rw [trace_profileSet] at ht ⊢
  exact component_mem_pieces _ _ ht

def Generic (rs : List Rect) (j : Fin 2) (c : ℝ) : Prop :=
  ∀ r ∈ rs, c ≠ r.lo j ∧ c ≠ r.hi j

theorem generic_active_strict (rs : List Rect) (j : Fin 2) (c : ℝ)
    (hg : Generic rs j c) (i : Active rs j c) :
    (rs.get i.val).lo j < c ∧ c < (rs.get i.val).hi j := by
  have h := hg (rs.get i.val) (List.get_mem rs i.val)
  exact ⟨lt_of_le_of_ne i.property.1 h.1.symm,
    lt_of_le_of_ne i.property.2 h.2⟩

/-- Finitely many rectangles meeting a generic line have one common
positive crossing width.  It is chosen from the input, not assumed. -/
theorem generic_crossing_width (rs : List Rect) (j : Fin 2) (c : ℝ)
    (hg : Generic rs j c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c' t : ℝ, |c' - c| ≤ ε →
      t ∈ trace j c (profileSet rs) → linePoint j c' t ∈ profileSet rs := by
  let d (i : Active rs j c) :=
    min (c - (rs.get i.val).lo j) ((rs.get i.val).hi j - c)
  have hd : ∀ i, 0 < d i := by
    intro i
    have h := generic_active_strict rs j c hg i
    exact lt_min (sub_pos.mpr h.1) (sub_pos.mpr h.2)
  obtain ⟨ε, hε, hbound⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  refine ⟨ε, hε, ?_⟩
  intro c' t hclose ht
  rw [trace_profileSet] at ht
  obtain ⟨i, hi⟩ := mem_intervalUnion.mp ht
  refine ⟨rs.get i.val, List.get_mem _ _, ?_⟩
  apply (mem_trace_rect j c' t _).mpr
  refine ⟨?_, hi⟩
  have hlow := (hbound i).trans (min_le_left _ _)
  have hhigh := (hbound i).trans (min_le_right _ _)
  have hh := abs_le.mp hclose
  change ε ≤ c - (rs.get i.val).lo j at hlow
  change ε ≤ (rs.get i.val).hi j - c at hhigh
  constructor <;> linarith

/-- A witness rectangle gives a genuine relative-interior crossing at a
designated site; the proof concerns the whole profile carrier. -/
theorem generic_site_interior (rs : List Rect) (j : Fin 2) (c t : ℝ)
    (hg : Generic rs j c) (i : Active rs j c)
    (ht : activeLo rs j c i < t ∧ t < activeHi rs j c i) :
    linePoint j c t ∈ interior (profileSet rs) := by
  apply interior_mono (show (rs.get i.val).closed ⊆ profileSet rs from
    fun _ h => ⟨rs.get i.val, List.get_mem _ _, h⟩)
  rw [GlueGeom.rect_interior_eq_pi]
  intro k _
  rcases eq_fixed_or_other j k with hkj | hkj
  · subst k
    simpa using generic_active_strict rs j c hg i
  · subst k
    simpa [activeLo, activeHi] using ht

theorem linePoint_coordinates (j : Fin 2) (p : PlanePoint) :
    linePoint j (p j) (p (other j)) = p := by
  funext k
  rcases eq_fixed_or_other j k with rfl | rfl <;> simp

/-- The common crossing width also handles rectangle seams: every point
in the interior of the normalized trace is in the planar profile interior. -/
theorem generic_trace_interior (rs : List Rect) (j : Fin 2) (c t : ℝ)
    (hg : Generic rs j c) (ht : t ∈ interior (trace j c (profileSet rs))) :
    linePoint j c t ∈ interior (profileSet rs) := by
  obtain ⟨ε, hε, hcross⟩ := generic_crossing_width rs j c hg
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp ht)
  apply mem_interior_iff_mem_nhds.mpr
  apply Metric.mem_nhds_iff.mpr
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro p hp
  have hpj : dist (p j) c < ε := by
    have h := (dist_le_pi_dist p (linePoint j c t) j).trans_lt hp
    simp only [linePoint_fixed] at h
    exact h.trans_le (min_le_left _ _)
  have hpo : dist (p (other j)) t < δ := by
    have h := (dist_le_pi_dist p (linePoint j c t) (other j)).trans_lt hp
    simp only [linePoint_other] at h
    exact h.trans_le (min_le_right _ _)
  rw [← linePoint_coordinates j p]
  apply hcross (p j) (p (other j))
  · simpa [Real.dist_eq] using hpj.le
  · exact hδball hpo

theorem generic_component_interior (rs : List Rect) (j : Fin 2) (c t : ℝ)
    (hg : Generic rs j c) {C : Set ℝ} (hC : C ∈ tracePieces rs j c)
    (ht : sInf C < t ∧ t < sSup C) :
    linePoint j c t ∈ interior (profileSet rs) := by
  apply generic_trace_interior rs j c t hg
  have hsub : C ⊆ trace j c (profileSet rs) := by
    rw [← tracePieces_cover]
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨C, hC, hx⟩
  apply interior_mono hsub
  rw [(tracePieces_positive rs j c hC).2, interior_Icc]
  exact ht

#print axioms tracePieces_cover
#print axioms tracePieces_positive
#print axioms tracePieces_pairwise
#print axioms generic_crossing_width
#print axioms generic_site_interior
#print axioms generic_component_interior

end Conj1.LetterA.Trace
