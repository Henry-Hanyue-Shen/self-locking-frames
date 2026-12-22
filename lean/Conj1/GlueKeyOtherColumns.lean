import Mathlib
import Conj1.GlueKeyOtherCore
import Conj1.GlueStaticJointsKeys

/-! The whole closed front of a column key avoids every other actual key.
All three column menus preserve x along the free ray. The private x interval
alone identifies another column's cap and neighbour; no z preservation is
used for the root-YZ key whose free ray is +z. -/

namespace Conj1
namespace GlueKeyOther
open GlueGeom GlueStaticJoints GlueMotion BlockGeom
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

private theorem column_key_index_eq_of_x (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} {z host w other : V}
    (hi : ColumnSite t i z host) (hj : ColumnSite t j w other)
    {x y : Point} (hx : x ∈ (t.keyPlate i).solid)
    (hy : y ∈ (t.keyPlate j).solid) (hxy : x .x = y .x) : i = j := by
  obtain ⟨a, ha, hea⟩ := column_key_projects_capBox t i z host hi hx
  obtain ⟨b, hb, heb⟩ := column_key_projects_capBox t j w other hj hy
  have hax : leftStretch (globalCut frame) (globalScale frame s.h) (a 0) = x .x := by
    simpa [Axis.project, Axis.tangent] using congrFun hea 0
  have hbx : leftStretch (globalCut frame) (globalScale frame s.h) (b 0) = y .x := by
    simpa [Axis.project, Axis.tangent] using congrFun heb 0
  have hab : a 0 = b 0 :=
    (leftStretch_strictMono (L := globalCut frame)
      (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))).injective
        (hax.trans (hxy.trans hbx.symm))
  have ha0 := ha 0
  have hb0 := hb 0
  change globalPrivateSlot frame (s.depth z).val (s.index host) - 1 ≤ a 0 ∧
    a 0 ≤ globalPrivateSlot frame (s.depth z).val (s.index host) + 1 at ha0
  change globalPrivateSlot frame (s.depth w).val (s.index other) - 1 ≤ b 0 ∧
    b 0 ≤ globalPrivateSlot frame (s.depth w).val (s.index other) + 1 at hb0
  rw [← hab] at hb0
  obtain ⟨hd, hs⟩ := privateSlot_eq_of_common_unit ha0 hb0
  have hz : z = w := s.depth_injective hd
  have hh : host = other := s.index.injective hs
  subst w
  subst other
  exact key_index_eq_of_same_site (columnSite_endpoints hi) (columnSite_endpoints hj)

theorem column_front_other_key (t : XYLayout s)
    {i j : Fin (numBlocks frame.graph)} (hne : i ≠ j)
    {z host : V} (hi : ColumnSite t i z host) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (t.keyPlate j).solid := by
  apply Set.disjoint_left.mpr
  intro x hx hxj
  obtain ⟨y, hy, htrans⟩ := front_transverse_source hx
  have haxis : Axis.x ≠ (t.keyHosts i).kind.wedgeFree.axis := by
    rcases hi with ⟨hk, _, _⟩ | ⟨hk, _, _⟩ | ⟨hk, _, _⟩
    all_goals simp [hk, PluginKind.wedgeFree, Dir.axis]
  have hxy : x .x = y .x := htrans .x haxis
  rcases key_site_cases t j with ⟨w, other, hj⟩ | ⟨w, other, hj⟩ | ⟨w, other, hj⟩
  · have hu := column_key_x_upper t i hi hy
    have hl := row_key_x_lower t j w other hj hxj
    rw [hxy] at hl
    linarith
  · exact hne (column_key_index_eq_of_x t hi hj hy hxj hxy.symm)
  · have hu := column_key_x_upper t i hi hy
    have hl := low_key_x_lower t j w other hj hxj
    rw [hxy] at hl
    linarith

#print axioms column_front_other_key
end
end GlueKeyOther
end Conj1
