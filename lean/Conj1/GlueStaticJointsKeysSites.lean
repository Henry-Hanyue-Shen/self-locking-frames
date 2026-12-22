import Mathlib
import Conj1.GlueStaticJointsAuxIndex
import Conj1.GlueStaticJointsAuxThird
import Conj1.GlueStaticJointsKeysWindows

/-! Exhaustive actual key-site classes and their indexed host edges. -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom GlueKeyFront GlueMotion BlockGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

abbrev RowSite (t : XYLayout s) (i : Fin (numBlocks frame.graph)) (z host : V) : Prop :=
  ((t.keyHosts i).kind = .rootZX ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
  ((t.keyHosts i).kind = .bridgeXZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first)

abbrev ColumnSite (t : XYLayout s) (i : Fin (numBlocks frame.graph)) (z host : V) : Prop :=
  ((t.keyHosts i).kind = .rootZY ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
  ((t.keyHosts i).kind = .rootYZ ∧ z = (t.keyHosts i).second ∧ host = (t.keyHosts i).first) ∨
  ((t.keyHosts i).kind = .bridgeYZ ∧ z = (t.keyHosts i).first ∧ host = (t.keyHosts i).second)

abbrev LowSite (t : XYLayout s) (i : Fin (numBlocks frame.graph)) (y host : V) : Prop :=
  ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
  ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ host = (t.keyHosts i).first)

abbrev SiteEndpoints (t : XYLayout s) (i : Fin (numBlocks frame.graph)) (a b : V) : Prop :=
  ((t.keyHosts i).first = a ∧ (t.keyHosts i).second = b) ∨
  ((t.keyHosts i).first = b ∧ (t.keyHosts i).second = a)

theorem rowSite_endpoints {t : XYLayout s} {i : Fin (numBlocks frame.graph)} {z host : V}
    (H : RowSite t i z host) : SiteEndpoints t i z host := by
  rcases H with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem columnSite_endpoints {t : XYLayout s} {i : Fin (numBlocks frame.graph)} {z host : V}
    (H : ColumnSite t i z host) : SiteEndpoints t i z host := by
  rcases H with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩

theorem lowSite_endpoints {t : XYLayout s} {i : Fin (numBlocks frame.graph)} {y host : V}
    (H : LowSite t i y host) : SiteEndpoints t i y host := by
  rcases H with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩

theorem key_index_eq_of_same_site {t : XYLayout s} {i j : Fin (numBlocks frame.graph)}
    {a b : V} (hi : SiteEndpoints t i a b) (hj : SiteEndpoints t j a b) : i = j := by
  apply key_index_eq_of_host_edges s.orderData.roots i j
  change ((t.keyHosts i).first = (t.keyHosts j).first ∧
      (t.keyHosts i).second = (t.keyHosts j).second) ∨
    ((t.keyHosts i).first = (t.keyHosts j).second ∧
      (t.keyHosts i).second = (t.keyHosts j).first)
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hj with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
  · exact Or.inr ⟨h1.trans h4.symm, h2.trans h3.symm⟩
  · exact Or.inl ⟨h1.trans h3.symm, h2.trans h4.symm⟩

theorem key_site_cases (t : XYLayout s) (i : Fin (numBlocks frame.graph)) :
    (∃ z host, RowSite t i z host) ∨ (∃ z host, ColumnSite t i z host) ∨
      (∃ y host, LowSite t i y host) := by
  cases hk : (t.keyHosts i).kind with
  | rootZX => exact Or.inl ⟨_, _, Or.inl ⟨hk, rfl, rfl⟩⟩
  | rootZY => exact Or.inr (Or.inl ⟨_, _, Or.inl ⟨hk, rfl, rfl⟩⟩)
  | rootYX => exact Or.inr (Or.inr ⟨_, _, Or.inl ⟨hk, rfl, rfl⟩⟩)
  | rootYZ => exact Or.inr (Or.inl ⟨_, _, Or.inr (Or.inl ⟨hk, rfl, rfl⟩)⟩)
  | bridgeXY => exact Or.inr (Or.inr ⟨_, _, Or.inr ⟨hk, rfl, rfl⟩⟩)
  | bridgeXZ => exact Or.inl ⟨_, _, Or.inr ⟨hk, rfl, rfl⟩⟩
  | bridgeYZ => exact Or.inr (Or.inl ⟨_, _, Or.inr (Or.inr ⟨hk, rfl, rfl⟩)⟩)

theorem low_key_x_lower (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    (y host : V) (hk : LowSite t i y host) {x : Point}
    (hx : x ∈ (t.keyPlate i).solid) : globalSupportMin frame - 1 < x .x := by
  have hb := ((key_frontShape t i).bounds hx .x).1
  change (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ≤ x .x at hb
  rw [placedPluginWedge_shape_envelope] at hb
  have hmin := globalSupportMin_le frame host
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, xStretchAxes,
      leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz] at hb
    rw [leftStretch_of_ge (by dsimp [globalCut]; linarith [s.hsmall])] at hb
    linarith [s.hsmall]

#print axioms key_index_eq_of_same_site
#print axioms key_site_cases
#print axioms low_key_x_lower
end
end GlueStaticJoints
end Conj1
