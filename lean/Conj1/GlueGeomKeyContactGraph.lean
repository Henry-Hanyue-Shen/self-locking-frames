import Mathlib
import Conj1.GlueGeomKeyCover
import Conj1.GlueStaticJointsLocality
import Conj1.GlueKeyFront

/-!
# Each actual wedge has precisely its two assigned original hosts

The two positive-area contacts follow from the placed genuine plugin and
the proved closed-solid inclusions. J's independently proved raw-window
locality excludes every other complete part. StaticRealized, key freedom
and front exclusion are not hypotheses of this result.
-/

namespace Conj1
namespace GlueGeom
namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores)

theorem key_first_face (i : Fin (numBlocks frame.graph)) :
    FaceContact (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) :=
  faceContact_of_solid_subset (fun _ hx => hx) (r.keyFirst_solid_subset i)
    (GlueKeyFront.key_localKey t i).faceA

theorem key_second_face (i : Fin (numBlocks frame.graph)) :
    FaceContact (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) :=
  faceContact_of_solid_subset (fun _ hx => hx) (r.keySecond_solid_subset i)
    (GlueKeyFront.key_localKey t i).faceB

theorem key_touching_iff (hR : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) (p : V ⊕ Fin (numBlocks frame.graph))
    (hp : p ≠ Sum.inr i) :
    Touching (t.keyPlate i) (r.allPlates p) ↔
      p = Sum.inl (t.keyHosts i).first ∨ p = Sum.inl (t.keyHosts i).second := by
  constructor
  · exact GlueStaticJoints.assembly_auxiliary_contact r hR i p hp
  · rintro (rfl | rfl)
    · exact touching_of_faceContact (r.key_first_face i)
    · exact touching_of_faceContact (r.key_second_face i)

theorem key_faceContact_iff (hR : t.RouteWindows r.reference)
    (i : Fin (numBlocks frame.graph)) (p : V ⊕ Fin (numBlocks frame.graph))
    (hp : p ≠ Sum.inr i) :
    FaceContact (t.keyPlate i) (r.allPlates p) ↔
      p = Sum.inl (t.keyHosts i).first ∨ p = Sum.inl (t.keyHosts i).second := by
  constructor
  · intro hf
    exact (r.key_touching_iff hR i p hp).mp (touching_of_faceContact hf)
  · rintro (rfl | rfl)
    · exact r.key_first_face i
    · exact r.key_second_face i

#print axioms key_first_face
#print axioms key_second_face
#print axioms key_touching_iff
#print axioms key_faceContact_iff

end XYLayout.RoutedCores
end GlueGeom
end Conj1
