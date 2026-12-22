import Conj1.LetterAForestPorts
import Conj1.LetterATrace

/-! Keep an exact finite rectangle list while transporting already-proved
geometry by equality of actual carriers. List genericity is explicit data;
it is never inferred from an arbitrary carrier-equal decomposition. -/
noncomputable section
namespace Conj1.LetterA

def profileWithRectangles (q : Profile) (rs : List Rect) (he : profileSet rs = q.carrier) : Profile where
  rectangles := rs
  connected_interior := by rw [he]; exact q.connected_interior
  regular := by rw [he]; exact q.regular

@[simp] theorem profileWithRectangles_rectangles (q : Profile) (rs : List Rect)
    (he : profileSet rs = q.carrier) : (profileWithRectangles q rs he).rectangles = rs := rfl

theorem profileWithRectangles_carrier (q : Profile) (rs : List Rect)
    (he : profileSet rs = q.carrier) : (profileWithRectangles q rs he).carrier = q.carrier := he

theorem profileWithRectangles_simple (q : Profile) (rs : List Rect)
    (he : profileSet rs = q.carrier) (hs : IsSimpleProfile q) :
    IsSimpleProfile (profileWithRectangles q rs he) := by
  change Nonempty ((profileWithRectangles q rs he).carrier ≃ₜ unitSquare)
  rw [profileWithRectangles_carrier]
  exact hs

def profileWithRectangles_port {q : Profile} (P : Forest.UpperPort q)
    (rs : List Rect) (he : profileSet rs = q.carrier) :
    Forest.UpperPort (profileWithRectangles q rs he) :=
  P.reprofile _ (profileWithRectangles_carrier q rs he)

namespace Forest.LeafTipZone
variable {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}

def reprofile_exact (Z : LeafTipZone q I J) (p : Profile) (he : p.carrier = q.carrier) :
    LeafTipZone p I J where
  depth := Z.depth
  margin := Z.margin
  depth_pos := Z.depth_pos
  margin_pos := Z.margin_pos
  local_picture x hn hl hu := by
    rw [he]
    exact Z.local_picture x hn hl hu

@[simp] theorem reprofile_exact_window (Z : LeafTipZone q I J) (p : Profile)
    (he : p.carrier = q.carrier) : (Z.reprofile_exact p he).window = Z.window := rfl

end Forest.LeafTipZone

namespace Trace

theorem generic_append {rs ss : List Rect} {j : Fin 2} {c : ℝ}
    (hr : Generic rs j c) (hs : Generic ss j c) : Generic (rs ++ ss) j c := by
  intro r hm
  exact (List.mem_append.mp hm).elim (hr r) (hs r)

theorem generic_append_iff {rs ss : List Rect} {j : Fin 2} {c : ℝ} :
    Generic (rs ++ ss) j c ↔ Generic rs j c ∧ Generic ss j c := by
  constructor
  · intro h
    exact ⟨fun r hr => h r (List.mem_append.mpr (Or.inl hr)),
      fun r hr => h r (List.mem_append.mpr (Or.inr hr))⟩
  · rintro ⟨hr, hs⟩
    exact generic_append hr hs

end Trace

#print axioms profileWithRectangles_simple
#print axioms profileWithRectangles_port
#print axioms Forest.LeafTipZone.reprofile_exact
#print axioms Trace.generic_append
end Conj1.LetterA
end
