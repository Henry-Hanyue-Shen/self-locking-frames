import Mathlib
import Conj1.GlueInitialLocal
import Conj1.GlueInitialXYWindows

/-! Initial safety against the actual whole X host of each low XY key.
All routed cores, other cap patches and other low ports remain in the host.
The reverse localization theorem excludes them at a hypothetical collision
point, leaving precisely the genuine local plugin whose safety is proved. -/

namespace Conj1
namespace GlueInitial
open GlueGeom

/-- Closed-solid localization suffices because every actual Plate is the
closure of its constituent open boxes. No reverse open-box cover is needed. -/
theorem initial_of_solid_localization {key host localHost : Plate}
    (hlocal : ¬ Collision key localHost 0)
    (hloc : ∀ x ∈ key.solid, x ∈ host.solid → x ∈ localHost.solid) :
    ¬ Collision key host 0 := by
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  have hx' : x ∈ a.openSet := by simpa using hx
  have hxsolid : x ∈ key.solid := ⟨a, ha, fun i => ⟨(hx' i).1.le, (hx' i).2.le⟩⟩
  have hysolid : x ∈ host.solid := ⟨b, hb, fun i => ⟨(hy i).1.le, (hy i).2.le⟩⟩
  have hreverse : ¬ Collision localHost key 0 :=
    fun hc => hlocal ((collision_symm key localHost).mpr hc)
  exact Plate.not_solid_of_mem_openBox_of_not_collision hreverse ha hx'
    (hloc x hxsolid hysolid)

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem rootYX_second_initial (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYX) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).second) 0 := by
  apply initial_of_solid_localization (rootYX_patch_initial t i hk)
  intro x hx hy
  exact low_key_host_localization t r hw i _ _ (Or.inl ⟨hk, rfl, rfl⟩) hx hy

theorem bridgeXY_first_initial (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .bridgeXY) :
    ¬ Collision (t.keyPlate i) (r.originalPlate (t.keyHosts i).first) 0 := by
  apply initial_of_solid_localization (bridgeXY_patch_initial t i hk)
  intro x hx hy
  exact low_key_host_localization t r hw i _ _ (Or.inr ⟨hk, rfl, rfl⟩) hx hy

#print axioms rootYX_second_initial
#print axioms bridgeXY_first_initial

end
end GlueInitial
end Conj1
