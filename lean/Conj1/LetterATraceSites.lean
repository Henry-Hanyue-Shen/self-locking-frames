import Conj1.LetterATrace3D
import Conj1.LetterAIntervalsClearance

/-! Select an actual normalized trace component for each contact site, and
choose a strictly interior nonzero contact subinterval without changing the
prescribed support planes. -/

noncomputable section

namespace Conj1.LetterA.Trace

theorem continuous_linePoint (j : Fin 2) (c : ℝ) : Continuous (linePoint j c) := by
  apply continuous_pi
  intro k
  by_cases hkj : k = j
  · simpa only [linePoint, if_pos hkj] using (continuous_const : Continuous (fun _ : ℝ => c))
  · simpa only [linePoint, if_neg hkj] using (continuous_id : Continuous (fun x : ℝ => x))

theorem interior_trace_of_interior {S : Set PlanePoint} (j : Fin 2) (c t : ℝ)
    (ht : linePoint j c t ∈ interior S) : t ∈ interior (trace j c S) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hopen : IsOpen ((linePoint j c) ⁻¹' interior S) :=
    isOpen_interior.preimage (continuous_linePoint j c)
  apply Filter.mem_of_superset (hopen.mem_nhds ht)
  exact fun _ h => interior_subset (s := S) h

theorem interior_component_strict {S : Set ℝ} {x l u : ℝ}
    (hx : x ∈ interior S) (hC : connectedComponentIn S x = Set.Icc l u) :
    l < x ∧ x < u := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hsub : Set.Icc (x - δ / 2) (x + δ / 2) ⊆ S := by
    intro z hz
    apply hball
    change dist z x < δ
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hsubC : Set.Icc (x - δ / 2) (x + δ / 2) ⊆ connectedComponentIn S x :=
    isPreconnected_Icc.subset_connectedComponentIn ⟨by linarith, by linarith⟩ hsub
  have hl := hsubC (show x - δ / 2 ∈ Set.Icc (x - δ / 2) (x + δ / 2)
    from ⟨le_rfl, by linarith⟩)
  have hu := hsubC (show x + δ / 2 ∈ Set.Icc (x - δ / 2) (x + δ / 2)
    from ⟨by linarith, le_rfl⟩)
  rw [hC] at hl hu
  constructor <;> linarith [hl.1, hu.2]

def siteSectionPiece (q : Profile) (a b : Axis) (t r : ℝ)
    (hr : r ∈ trace (traceIndex a b) t q.carrier) : SectionPiece q a b t :=
  ⟨connectedComponentIn (trace (traceIndex a b) t q.carrier) r,
    trace_component_mem q.rectangles (traceIndex a b) t r hr⟩

theorem site_mem_sectionPiece (q : Profile) (a b : Axis) (t r : ℝ)
    (hr : r ∈ trace (traceIndex a b) t q.carrier) :
    r ∈ (siteSectionPiece q a b t r hr).val := mem_connectedComponentIn hr

theorem siteSectionPiece_strict (q : Profile) (a b : Axis) (t r : ℝ)
    (hi : linePoint (traceIndex a b) t r ∈ interior q.carrier) :
    let C := siteSectionPiece q a b t r (interior_subset (s := q.carrier) hi)
    sInf C.val < r ∧ r < sSup C.val := by
  dsimp only
  apply interior_component_strict (interior_trace_of_interior (traceIndex a b) t r hi)
  exact (tracePieces_positive q.rectangles (traceIndex a b) t
    (siteSectionPiece q a b t r (interior_subset (s := q.carrier) hi)).property).2

/-- The chosen nonzero contact interval is strictly inside its dedicated
trace component and its entire 3D lift lies in the receiver relative interior. -/
theorem exists_contact_at_site {a b : Axis} (hab : a ≠ b)
    (s t r : ℝ) (q : Profile)
    (hg : Generic q.rectangles (traceIndex a b) t)
    (hi : linePoint (traceIndex a b) t r ∈ interior q.carrier) :
    let C := siteSectionPiece q a b t r (interior_subset (s := q.carrier) hi)
    ∃ l u : ℝ, ∃ hlu : l < u,
      sInf C.val < l ∧ l < r ∧ r < u ∧ u < sSup C.val ∧
        (sectionSegment hab s t l u hlu).box.closed ⊆ polygonRelInterior a s q := by
  dsimp only
  let C := siteSectionPiece q a b t r (interior_subset (s := q.carrier) hi)
  have hs : sInf C.val < r ∧ r < sSup C.val := siteSectionPiece_strict q a b t r hi
  obtain ⟨l, u, hl, hlr, hru, hu⟩ := exists_contact_subinterval hs
  refine ⟨l, u, hlr.trans hru, hl, hlr, hru, hu, ?_⟩
  exact generic_subsegment_receiver hab s t q hg C l u (hlr.trans hru) hl hu

theorem siteSectionPiece_injective {I : Type*} (q : Profile) (a b : Axis) (t : ℝ)
    (site : I → ℝ) (hsite : ∀ i, site i ∈ trace (traceIndex a b) t q.carrier)
    (hisolated : Function.Injective
      (fun i => connectedComponentIn (trace (traceIndex a b) t q.carrier) (site i))) :
    Function.Injective (fun i => siteSectionPiece q a b t (site i) (hsite i)) := by
  intro i k heq
  apply hisolated
  exact congrArg Subtype.val heq

#print axioms siteSectionPiece_strict
#print axioms exists_contact_at_site
#print axioms siteSectionPiece_injective

end Conj1.LetterA.Trace
