import Conj1.LetterAForestNarrowTube
import Conj1.LetterAForestNeighbourhoods

/-! Literal free-face ports retained by the finite forest construction.
Their guards may be narrow, so they need not enclose an entire terminal or
cross an obstacle attached on the opposite face. -/

noncomputable section

namespace Conj1.LetterA.Forest

structure UpperPort (q : Profile) where
  terminal : Rect
  remainder : Set PlanePoint
  remainder_closed : IsClosed remainder
  carrier : q.carrier = terminal.closed ∪ remainder
  axis : Fin 2
  guard : Rect
  lower_fit : ∀ k, terminal.lo k ≤ guard.lo k
  overlaps : guard.lo axis < terminal.hi axis
  past_face : terminal.hi axis < guard.hi axis
  transverse_fit : ∀ k, k ≠ axis → guard.hi k ≤ terminal.hi k
  free : Disjoint guard.closed remainder

namespace UpperPort

variable {q : Profile} (P : UpperPort q)

def reprofile (p : Profile) (he : p.carrier = q.carrier) : UpperPort p where
  terminal := P.terminal
  remainder := P.remainder
  remainder_closed := P.remainder_closed
  carrier := he.trans P.carrier
  axis := P.axis
  guard := P.guard
  lower_fit := P.lower_fit
  overlaps := P.overlaps
  past_face := P.past_face
  transverse_fit := P.transverse_fit
  free := P.free

def collar : Rect := Leaf.intervalReplace P.guard P.axis (P.guard.lo P.axis)
  (P.terminal.hi P.axis) P.overlaps

theorem collar_in_terminal : P.collar.closed ⊆ P.terminal.closed := by
  intro x hx k
  obtain ⟨hn, ht⟩ := (Leaf.mem_intervalReplace _ _ _ _ _ x).mp hx
  by_cases hk : k = P.axis
  · subst k
    exact ⟨(P.lower_fit _).trans hn.1, hn.2⟩
  · exact ⟨(P.lower_fit _).trans (ht k hk).1, (ht k hk).2.trans (P.transverse_fit k hk)⟩

theorem collar_in_guard : P.collar.closed ⊆ P.guard.closed := by
  intro x hx k
  obtain ⟨hn, ht⟩ := (Leaf.mem_intervalReplace _ _ _ _ _ x).mp hx
  by_cases hk : k = P.axis
  · subst k
    exact ⟨hn.1, hn.2.trans P.past_face.le⟩
  · exact ht k hk

theorem collar_in_profile : P.collar.closed ⊆ q.carrier := by
  rw [P.carrier]
  exact P.collar_in_terminal.trans Set.subset_union_left

theorem collar_top : P.terminal.hi P.axis = P.collar.hi P.axis := by
  simp [collar, Leaf.intervalReplace]

theorem collar_free : Disjoint P.collar.closed P.remainder := P.free.mono_left P.collar_in_guard

theorem inflate :
    ∃ (p : Profile) (H : PlanePoint ≃ₜ PlanePoint),
      H '' q.carrier = p.carrier ∧ p.carrier = q.carrier ∪ P.guard.closed := by
  let o : PlanePoint := fun k => (P.collar.lo k + P.collar.hi k) / 2
  have hoc : o ∈ interior P.collar.closed := by
    rw [GlueGeom.rect_interior_eq_pi]
    intro k _
    change P.collar.lo k < (P.collar.lo k + P.collar.hi k) / 2 ∧
      (P.collar.lo k + P.collar.hi k) / 2 < P.collar.hi k
    constructor <;> linarith [P.collar.positive k]
  have hog : o ∈ interior P.guard.closed := interior_mono P.collar_in_guard hoc
  have hlo : ∀ k, P.collar.lo k ≤ P.guard.lo k := by
    intro k
    by_cases hk : k = P.axis <;> simp [collar, Leaf.intervalReplace, hk]
  have hhi : ∀ k, k ≠ P.axis → P.guard.hi k ≤ P.collar.hi k := by
    intro k hk
    simp [collar, Leaf.intervalReplace, hk]
  obtain ⟨H, him, _⟩ := narrow_upper_ambient_extension P.terminal P.collar P.guard P.remainder
    P.axis P.collar_in_terminal P.collar_top.le hlo hhi o hoc hog
    P.remainder_closed P.collar_free P.free
  rw [← P.carrier] at him
  let s := GlueGeom.rectangleProfile P.guard
  have hs : s.carrier = P.guard.closed := GlueGeom.rectangleProfile_carrier _
  have hov : (interior q.carrier ∩ interior s.carrier).Nonempty := by
    rw [hs]
    exact ⟨o, interior_mono P.collar_in_profile hoc, hog⟩
  let p := GlueGeom.mergeProfiles q s hov
  have hp : p.carrier = q.carrier ∪ P.guard.closed := by rw [GlueGeom.mergeProfiles_carrier, hs]
  exact ⟨p, H, him.trans hp.symm, hp⟩

theorem grow {C : Fin 2 → Finset ℝ} {S : Set PlanePoint}
    (x a y : PlanePoint) (ps : List PlanePoint)
    (hx : x ∈ interior P.collar.closed) (hxa : x P.axis ≤ a P.axis)
    (hother : ∀ k, k ≠ P.axis → a k = x k)
    (hseg : Disjoint (Rectilinear.segment x a) P.remainder)
    (h : Rectilinear.GenericMinimalChain C S x (a :: ps) y)
    (htail : Disjoint (Rectilinear.chainTrace a ps) q.carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      ∃ H : PlanePoint ≃ₜ PlanePoint,
        H '' q.carrier = q.carrier ∪ Rectilinear.tubeCarrier ε hε x (a :: ps) := by
  have ht := htail
  rw [P.carrier] at ht
  have hh := narrow_source_route_growth P.terminal P.collar P.remainder P.remainder_closed
    P.axis P.collar_in_terminal P.collar_top.le x a y ps hx hxa hother P.collar_free hseg h ht
  rwa [← P.carrier] at hh

end UpperPort

theorem simple_of_ambient_image (q p : Profile) (H : PlanePoint ≃ₜ PlanePoint)
    (him : H '' q.carrier = p.carrier) (hq : IsSimpleProfile q) : IsSimpleProfile p := by
  obtain ⟨e⟩ := hq
  exact ⟨(((H.image q.carrier).trans (Homeomorph.setCongr him)).symm).trans e⟩

theorem ambient_chart_of_image (q p : Profile) (e H : PlanePoint ≃ₜ PlanePoint)
    (he : q.carrier = Detour.ambientBall e 1) (him : H '' q.carrier = p.carrier) :
    p.carrier = Detour.ambientBall (H.symm.trans e) 1 := by
  rw [ambientBall_image, ← he, him]

theorem simple_of_ambient_chart (q : Profile) (e : PlanePoint ≃ₜ PlanePoint)
    (he : q.carrier = Detour.ambientBall e 1) : IsSimpleProfile q := by
  let r : Rect := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩
  let H := e.trans (Detour.rectChart r).symm
  have him : H '' q.carrier = r.closed := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      apply (Detour.rectChart_norm_le_iff r _).mp
      change ‖Detour.rectChart r ((Detour.rectChart r).symm (e z))‖ ≤ 1
      rw [(Detour.rectChart r).apply_symm_apply]
      rw [he] at hz
      exact hz
    · intro hx
      refine ⟨H.symm x, ?_, H.apply_symm_apply x⟩
      rw [he]
      change ‖e (e.symm (Detour.rectChart r x))‖ ≤ 1
      rw [e.apply_symm_apply]
      exact (Detour.rectChart_norm_le_iff r x).mpr hx
  exact ⟨((H.image q.carrier).trans (Homeomorph.setCongr him)).trans (rectangleHomeomorphUnitSquare r)⟩

#print axioms UpperPort.inflate
#print axioms UpperPort.grow
#print axioms simple_of_ambient_image
#print axioms simple_of_ambient_chart

end Conj1.LetterA.Forest

end
