import Mathlib
import Conj1.GlueInitialSlabs
import Conj1.GlueInitialXY
import Conj1.GlueInitialCaps
import Conj1.GlueInitialHosts
import Conj1.UpperBoundFamily

/-!
# Independent initial safety of every actual key against its own hosts

All seven literal indexed menus use the same actual family, actual order
and common thickness. Raw RouteWindows is the only extra input. This result
precedes StaticRealized and the global key-free-ray consumer, breaking their
otherwise circular initial-safety dependency. U owns the all-part initial
split and final static conjunction in GlueGeomStatic.
-/

namespace Conj1
namespace GlueInitial
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem key_host_initial (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) 0 ∧
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0 := by
  cases hk : (t.keyHosts i).kind with
  | rootZX =>
    exact ⟨root_first_initial t r i (Or.inl hk), rootZX_host_initial t r hw i hk⟩
  | rootZY =>
    exact ⟨root_first_initial t r i (Or.inr (Or.inl hk)), rootZY_host_initial t r hw i hk⟩
  | rootYX =>
    exact ⟨root_first_initial t r i (Or.inr (Or.inr (Or.inl hk))),
      rootYX_second_initial t r hw i hk⟩
  | rootYZ =>
    exact ⟨root_first_initial t r i (Or.inr (Or.inr (Or.inr hk))),
      rootYZ_second_initial t r i hk⟩
  | bridgeXY =>
    exact ⟨bridgeXY_first_initial t r hw i hk, bridgeXY_second_initial t r i hk⟩
  | bridgeXZ =>
    exact ⟨bridgeXZ_host_initial t r hw i hk, bridgeXZ_second_initial t r i hk⟩
  | bridgeYZ =>
    exact ⟨bridgeYZ_first_initial t r i hk, bridgeYZ_host_initial t r hw i hk⟩

/-- The contract uses precisely the hosts and plates of U's AssemblyData. -/
theorem assembly_key_host_initial (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) :
    ¬ Collision (r.assemblyData.plate (.inr i))
        (r.assemblyData.plate (.inl (r.assemblyData.hosts i).first)) 0 ∧
    ¬ Collision (r.assemblyData.plate (.inr i))
        (r.assemblyData.plate (.inl (r.assemblyData.hosts i).second)) 0 :=
  key_host_initial t r hw i

/-- After routes-first/thickness-second retuning, all fourteen initial host
sides follow on the rebuilt actual material without any additional input. -/
theorem retuned_key_host_initial {t : XYLayout s} {r : t.RoutedCores}
    (q : UpperBoundFamily.Retuned r) (i : Fin (numBlocks frame.graph)) :
    ¬ Collision (q.assemblyData.plate (.inr i))
        (q.assemblyData.plate (.inl (q.assemblyData.hosts i).first)) 0 ∧
    ¬ Collision (q.assemblyData.plate (.inr i))
        (q.assemblyData.plate (.inl (q.assemblyData.hosts i).second)) 0 :=
  assembly_key_host_initial _ q.routes q.windows i

#print axioms key_host_initial
#print axioms assembly_key_host_initial
#print axioms retuned_key_host_initial

end
end GlueInitial
end Conj1
