import Mathlib
import Conj1.GlueKeyOtherCore
import Conj1.GlueStaticJointsKeys

/- -/
namespace Conj1
namespace GlueKeyOther

open GlueGeom GlueStaticJoints GlueMotion

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

private theorem posX_front_source {p : Plate} {x : Point}
    (hx : x ∈ FrontRegion p .posX) :
    ∃ y ∈ p.solid, y .x ≤ x .x ∧ Axis.x.project x = Axis.x.project y := by
  obtain ⟨y, hy, τ, hτ, rfl⟩ := front_has_source hx
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [Pi.add_apply, Dir.displacement_apply, Dir.axis, Dir.sign] using hτ
  · funext k
    fin_cases k <;>
      simp [Axis.project, Axis.tangent, Pi.add_apply,
        Dir.displacement_apply, Dir.axis, Dir.sign, Gadgets.xyz]

theorem row_front_other_key (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} (hne : i ≠ j)
    {z v : V} (hi : RowSite t i z v) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (t.keyPlate j).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hi with ⟨hk, _, _⟩ | ⟨hk, _, _⟩ <;>
      simp [hk, PluginKind.wedgeFree]
  apply Set.disjoint_left.mpr
  intro x hx hxj
  rw [hd] at hx
  obtain ⟨y, hy, hforward, hproject⟩ := posX_front_source hx
  have hwindow := row_key_projects_capBox t i z v hi hy
  rw [← hproject] at hwindow
  rcases key_site_cases t j with ⟨w, u, hj⟩ | ⟨w, u, hj⟩ | ⟨w, u, hj⟩
  · have hjwindow := row_key_projects_capBox t j w u hj hxj
    obtain ⟨hz, hv⟩ := capBox_owner_eq_of_common hwindow hjwindow
    subst w
    subst u
    exact hne (key_index_eq_of_same_site (rowSite_endpoints hi) (rowSite_endpoints hj))
  · have hleft := column_key_x_upper t j hj hxj
    have hright := row_key_x_lower t i z v hi hy
    linarith
  · have hjwindow := low_key_projects_xyBox t j w u hj hxj
    exact xy_reference_cap_different_height t w u z v hjwindow hwindow rfl

theorem low_front_other_key (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} (hne : i ≠ j)
    {z v : V} (hi : LowSite t i z v) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (t.keyPlate j).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hi with ⟨hk, _, _⟩ | ⟨hk, _, _⟩ <;>
      simp [hk, PluginKind.wedgeFree]
  apply Set.disjoint_left.mpr
  intro x hx hxj
  rw [hd] at hx
  obtain ⟨y, hy, hforward, hproject⟩ := posX_front_source hx
  have hwindow := low_key_projects_xyBox t i z v hi hy
  rw [← hproject] at hwindow
  rcases key_site_cases t j with ⟨w, u, hj⟩ | ⟨w, u, hj⟩ | ⟨w, u, hj⟩
  · have hjwindow := row_key_projects_capBox t j w u hj hxj
    exact xy_reference_cap_different_height t z v w u hwindow hjwindow rfl
  · have hleft := column_key_x_upper t j hj hxj
    have hright := low_key_x_lower t i z v hi hy
    linarith
  · have hjwindow := low_key_projects_xyBox t j w u hj hxj
    obtain ⟨hz, hv⟩ := xyBox_owner_eq_of_common t hwindow hjwindow
    subst w
    subst u
    exact hne (key_index_eq_of_same_site (lowSite_endpoints hi) (lowSite_endpoints hj))

#print axioms row_front_other_key
#print axioms low_front_other_key
end
end GlueKeyOther
end Conj1
