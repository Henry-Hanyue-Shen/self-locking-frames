import Mathlib
import Conj1.GlueGeomKeyCoverXY
import Conj1.GlueGeomKeyMenuIndexed

/- -/

namespace Conj1
namespace GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

namespace XYLayout.RoutedCores

variable (r : t.RoutedCores)

theorem keyParts_retained (i : Fin (numBlocks frame.graph)) :
    KeyCover.Retained (t.keyFirst i) (r.originalPlate (t.keyHosts i).first) ∧
      KeyCover.Retained (t.keySecond i) (r.originalPlate (t.keyHosts i).second) := by
  cases hk : (t.keyHosts i).kind with
  | rootZX =>
    obtain ⟨_, hp, hf⟩ := t.key_rootZX_menu i hk
    exact ⟨KeyCover.rootZX_first r _ hk hp, KeyCover.rootZX_second r _ hk hp hf⟩
  | rootZY =>
    obtain ⟨_, hp, hf⟩ := t.key_rootZY_menu i hk
    exact ⟨KeyCover.rootZY_first r _ hk hp, KeyCover.rootZY_second r _ hk hp hf⟩
  | rootYX =>
    obtain ⟨_, hf, hr, _⟩ := t.key_rootYX_menu i hk
    exact ⟨KeyCover.rootYX_first r _ hk hr, KeyCover.rootYX_second r _ hk hr hf⟩
  | rootYZ =>
    obtain ⟨_, hp⟩ := t.key_rootYZ_menu i hk
    exact ⟨KeyCover.rootYZ_first r _ hk hp, KeyCover.rootYZ_second r _ hk hp⟩
  | bridgeXY =>
    obtain ⟨_, hr, _⟩ := t.key_bridgeXY_menu i hk
    exact ⟨KeyCover.bridgeXY_first r _ hk hr, KeyCover.bridgeXY_second r _ hk hr⟩
  | bridgeXZ =>
    obtain ⟨_, hp⟩ := t.key_bridgeXZ_menu i hk
    exact ⟨KeyCover.bridgeXZ_first r _ hk hp, KeyCover.bridgeXZ_second r _ hk hp⟩
  | bridgeYZ =>
    obtain ⟨_, hp⟩ := t.key_bridgeYZ_menu i hk
    exact ⟨KeyCover.bridgeYZ_first r _ hk hp, KeyCover.bridgeYZ_second r _ hk hp⟩

theorem keyFirst_openCover (i : Fin (numBlocks frame.graph)) :
    OpenBoxesCover (t.keyFirst i) (r.originalPlate (t.keyHosts i).first) :=
  (r.keyParts_retained i).1.1

theorem keySecond_openCover (i : Fin (numBlocks frame.graph)) :
    OpenBoxesCover (t.keySecond i) (r.originalPlate (t.keyHosts i).second) :=
  (r.keyParts_retained i).2.1

theorem keyFirst_solid_subset (i : Fin (numBlocks frame.graph)) :
    (t.keyFirst i).solid ⊆ (r.originalPlate (t.keyHosts i).first).solid :=
  (r.keyParts_retained i).1.2

theorem keySecond_solid_subset (i : Fin (numBlocks frame.graph)) :
    (t.keySecond i).solid ⊆ (r.originalPlate (t.keyHosts i).second).solid :=
  (r.keyParts_retained i).2.2

end XYLayout.RoutedCores

#print axioms XYLayout.RoutedCores.keyFirst_openCover
#print axioms XYLayout.RoutedCores.keySecond_openCover
#print axioms XYLayout.RoutedCores.keyFirst_solid_subset
#print axioms XYLayout.RoutedCores.keySecond_solid_subset

end
end GlueGeom
end Conj1
