import Mathlib
import Conj1.GlueStaticJointsKeysSites

/-! Every pair of distinct actual auxiliaries is closed-disjoint.
Rows, stretched columns and low XY slots are exhaustive. Within a class,
intersection identifies the exact two graph endpoints and hence the block
index; across classes, literal x or z coordinate bounds separate the keys.
No RouteWindows, front-emptiness, or assumed key separation is needed. -/
namespace Conj1
namespace GlueStaticJoints
open GlueGeom GlueKeyFront GlueMotion BlockGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem row_keys_not_touching (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} (hne : i ≠ j)
    {z v w u : V} (hi : RowSite t i z v) (hj : RowSite t j w u) :
    ¬ Touching (t.keyPlate i) (t.keyPlate j) := by
  rintro ⟨x, hx, hy⟩
  have h1 := row_key_projects_capBox t i z v hi hx
  have h2 := row_key_projects_capBox t j w u hj hy
  obtain ⟨hz, hv⟩ := capBox_owner_eq_of_common h1 h2
  subst w
  subst u
  exact hne (key_index_eq_of_same_site (rowSite_endpoints hi) (rowSite_endpoints hj))

theorem column_keys_not_touching (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} (hne : i ≠ j)
    {z v w u : V} (hi : ColumnSite t i z v) (hj : ColumnSite t j w u) :
    ¬ Touching (t.keyPlate i) (t.keyPlate j) := by
  rintro ⟨x, hx, hy⟩
  obtain ⟨a, ha, hea⟩ := column_key_projects_capBox t i z v hi hx
  obtain ⟨b, hb, heb⟩ := column_key_projects_capBox t j w u hj hy
  have he : a = b := (realizationPhi s).injective (hea.trans heb.symm)
  subst b
  obtain ⟨hz, hv⟩ := capBox_owner_eq_of_common ha hb
  subst w
  subst u
  exact hne (key_index_eq_of_same_site (columnSite_endpoints hi) (columnSite_endpoints hj))

theorem low_keys_not_touching (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} (hne : i ≠ j)
    {z v w u : V} (hi : LowSite t i z v) (hj : LowSite t j w u) :
    ¬ Touching (t.keyPlate i) (t.keyPlate j) := by
  rintro ⟨x, hx, hy⟩
  have h1 := low_key_projects_xyBox t i z v hi hx
  have h2 := low_key_projects_xyBox t j w u hj hy
  obtain ⟨hz, hv⟩ := xyBox_owner_eq_of_common t h1 h2
  subst w
  subst u
  exact hne (key_index_eq_of_same_site (lowSite_endpoints hi) (lowSite_endpoints hj))

theorem column_key_x_upper (t : XYLayout s) (i : Fin (numBlocks frame.graph))
    {z host : V} (hk : ColumnSite t i z host) {x : Point}
    (hx : x ∈ (t.keyPlate i).solid) : x .x < globalSupportMin frame - 90 := by
  obtain ⟨a, ha, hea⟩ := column_key_projects_capBox t i z host hk hx
  have he : x .x = leftStretch (globalCut frame) (globalScale frame s.h) (a 0) := by
    simpa [Axis.project, Axis.tangent] using (congrFun hea 0).symm
  rw [he]
  exact (leftStretch_le_self (L := globalCut frame)
    (globalScale_gt_one frame s.hpos s.hsmall).le).trans_lt (cap_reference_x_far ha)

theorem row_column_keys_not_touching (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} {z v w u : V}
    (hi : RowSite t i z v) (hj : ColumnSite t j w u) :
    ¬ Touching (t.keyPlate i) (t.keyPlate j) := by
  rintro ⟨x, hx, hy⟩
  have h1 := row_key_x_lower t i z v hi hx
  have h2 := column_key_x_upper t j hj hy
  linarith

theorem low_column_keys_not_touching (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} {z v w u : V}
    (hi : LowSite t i z v) (hj : ColumnSite t j w u) :
    ¬ Touching (t.keyPlate i) (t.keyPlate j) := by
  rintro ⟨x, hx, hy⟩
  have h1 := low_key_x_lower t i z v hi hx
  have h2 := column_key_x_upper t j hj hy
  linarith

theorem low_row_keys_not_touching (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} {y v z u : V}
    (hi : LowSite t i y v) (hj : RowSite t j z u) :
    ¬ Touching (t.keyPlate i) (t.keyPlate j) := by
  rintro ⟨x, hx, hy⟩
  have h1 := (low_key_projects_xyBox t i y v hi hx) 1
  have h2 := (row_key_projects_capBox t j z u hj hy) 1
  change (t.port y v).placement.height - 1 ≤ x .z ∧
    x .z ≤ (t.port y v).placement.height + 1 at h1
  change (frame.rectangle z).support - 1 ≤ x .z ∧
    x .z ≤ (frame.rectangle z).support + 1 at h2
  have hb := (t.port y v).placement.height_bounds
  have hu : (t.port y v).placement.height ≤ (t.bandData y).B+10*Fintype.card V := hb.2
  have hg := t.band_below_all_caps y z
  linarith [h1.2, h2.1]

theorem keys_not_touching (t : XYLayout s)
    (i j : Fin (numBlocks frame.graph)) (hne : i ≠ j) :
    ¬ Touching (t.keyPlate i) (t.keyPlate j) := by
  rcases key_site_cases t i with ⟨z, v, hi⟩ | ⟨z, v, hi⟩ | ⟨z, v, hi⟩
  · rcases key_site_cases t j with ⟨w, u, hj⟩ | ⟨w, u, hj⟩ | ⟨w, u, hj⟩
    · exact row_keys_not_touching t hne hi hj
    · exact row_column_keys_not_touching t hi hj
    · rintro ⟨x, hx, hy⟩
      exact low_row_keys_not_touching t hj hi ⟨x, hy, hx⟩
  · rcases key_site_cases t j with ⟨w, u, hj⟩ | ⟨w, u, hj⟩ | ⟨w, u, hj⟩
    · rintro ⟨x, hx, hy⟩
      exact row_column_keys_not_touching t hj hi ⟨x, hy, hx⟩
    · exact column_keys_not_touching t hne hi hj
    · rintro ⟨x, hx, hy⟩
      exact low_column_keys_not_touching t hj hi ⟨x, hy, hx⟩
  · rcases key_site_cases t j with ⟨w, u, hj⟩ | ⟨w, u, hj⟩ | ⟨w, u, hj⟩
    · exact low_row_keys_not_touching t hi hj
    · exact low_column_keys_not_touching t hi hj
    · exact low_keys_not_touching t hne hi hj

#print axioms row_keys_not_touching
#print axioms column_keys_not_touching
#print axioms low_keys_not_touching
#print axioms keys_not_touching
end
end GlueStaticJoints
end Conj1
