import Mathlib
import Conj1.BlockGeomMasks
import Conj1.BlockGeomKeyInterfaces
import Conj1.BlockMotionComplete

/- -/

namespace Conj1
namespace BlockGeom

def ordinaryDirection : Axis → Dir
  | .x => .posY
  | .y => .negX
  | .z => .negX

def axisColor : Axis → LockComb.PanelAxis
  | .x => .X
  | .y => .Y
  | .z => .Z

theorem ordinaryDirection_eq_ray (a : Axis) :
    ordinaryDirection a = dirOfRay (LockComb.ordinaryRay (axisColor a)) := by
  cases a <;> rfl

/-- Common reversal adapters for both upper bounds and exact masks. -/
theorem singleton_mask_subset_reverse {p q : Plate} {d : Dir}
    (h : F p q ⊆ {d}) : F q p ⊆ {-d} := by
  intro e he
  have hn : -e = d := Finset.mem_singleton.mp (h ((mem_F_reverse q p e).mp he))
  apply Finset.mem_singleton.mpr
  simpa only [Dir.neg_neg] using congrArg (fun k : Dir => -k) hn

theorem singleton_mask_reverse {p q : Plate} {d : Dir}
    (h : F p q = {d}) : F q p = {-d} := by
  rw [F_reverse p q, h, Finset.image_singleton]

namespace CapAssembly

open BlockMotion

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/- -/
theorem Setup.final_ordinary_direction_mem (s : Setup frame) (routes : HostRoutes s)
    (rho : ℝ) (cross : CrossRouteGeometry s routes)
    (margins : RouteFibreMargins s routes rho)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (p q : V) (hpk : p ≠ s.key) (hqk : q ≠ s.key) (hr : s.rank p < s.rank q) :
    ordinaryDirection (frame.rectangle p).normal ∈
      F (s.finalPlate routes p) (s.finalPlate routes q) := by
  let d := actualScheduleParameters s routes cross.y_upper hgap
  have H := actual_ordinary_paths_from_routes s routes rho cross margins hgap p q hpk hqk hr
  cases hp : (frame.rectangle p).normal with
  | x =>
    change Dir.posY ∈ F (s.finalPlate routes p) (s.finalPlate routes q)
    apply (mem_F _ _ _).mpr
    refine ⟨12*s.h, by linarith [s.hpos], ?_⟩
    intro t ht htop
    apply H _
    change Dir.posY.displacement t ∈ (d.path p).trace
    rw [d.path_x p hpk (by simpa using hp)]
    exact twoStep_first_mem _ _ _ t ht.le htop.le
  | y =>
    change Dir.negX ∈ F (s.finalPlate routes p) (s.finalPlate routes q)
    apply (mem_F _ _ _).mpr
    refine ⟨s.Delta, s.Delta_pos, ?_⟩
    intro t ht htop
    apply H _
    change Dir.negX.displacement t ∈ (d.path p).trace
    rw [d.path_y p hpk (by simpa using hp)]
    exact twoStep_first_mem _ _ _ t ht.le htop.le
  | z =>
    change Dir.negX ∈ F (s.finalPlate routes p) (s.finalPlate routes q)
    apply (mem_F _ _ _).mpr
    refine ⟨s.Delta, s.Delta_pos, ?_⟩
    intro t ht htop
    apply H _
    change Dir.negX.displacement t ∈ (d.path p).trace
    rw [d.path_z p hpk (by simpa using hp)]
    exact twoStep_first_mem _ _ _ t ht.le htop.le

/-- All six cross-normal ordinary orientations in increasing rank order.
Equal-normal edges are excluded by the actual EndpointFrame definition. -/
theorem Setup.final_ordinary_edge_mask_subset (s : Setup frame) (routes : HostRoutes s)
    (p q : V) (hpk : p ≠ s.key) (hqk : q ≠ s.key)
    (ha : frame.graph.Adj p q) (hr : s.rank p < s.rank q) :
    F (s.finalPlate routes p) (s.finalPlate routes q) ⊆
      {ordinaryDirection (frame.rectangle p).normal} := by
  have hne := ((frame.adjacency p q).mp ha).1
  have hnot : ¬ s.rank q < s.rank p := by omega
  cases hp : (frame.rectangle p).normal with
  | x =>
    change F (s.finalPlate routes p) (s.finalPlate routes q) ⊆ {Dir.posY}
    cases hq : (frame.rectangle q).normal with
    | x => exact False.elim (hne (hp.trans hq.symm))
    | y => exact s.final_x_early_y_mask_subset routes p q hp hq ha hr
    | z =>
      exact singleton_mask_subset_reverse
        (s.final_x_early_z_mask_subset routes q p hq hp hqk ha.symm hr)
  | y =>
    change F (s.finalPlate routes p) (s.finalPlate routes q) ⊆ {Dir.negX}
    cases hq : (frame.rectangle q).normal with
    | x => exact s.final_y_early_x_mask_subset routes q p hq hp ha.symm hnot
    | y => exact False.elim (hne (hp.trans hq.symm))
    | z =>
      exact singleton_mask_subset_reverse
        (s.final_y_early_z_mask_subset routes q p hq hp hqk ha.symm hr)
  | z =>
    change F (s.finalPlate routes p) (s.finalPlate routes q) ⊆ {Dir.negX}
    cases hq : (frame.rectangle q).normal with
    | x => exact s.final_z_early_x_mask_subset routes p q hp hq hpk ha hnot
    | y => exact s.final_z_early_y_mask_subset routes p q hp hq hpk ha hnot
    | z => exact False.elim (hne (hp.trans hq.symm))

theorem Setup.final_ordinary_edge_mask (s : Setup frame) (routes : HostRoutes s)
    (rho : ℝ) (cross : CrossRouteGeometry s routes)
    (margins : RouteFibreMargins s routes rho)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (p q : V) (hpk : p ≠ s.key) (hqk : q ≠ s.key)
    (ha : frame.graph.Adj p q) (hr : s.rank p < s.rank q) :
    F (s.finalPlate routes p) (s.finalPlate routes q) =
      {ordinaryDirection (frame.rectangle p).normal} := by
  apply Finset.Subset.antisymm (s.final_ordinary_edge_mask_subset routes p q hpk hqk ha hr)
  exact Finset.singleton_subset_iff.mpr
    (s.final_ordinary_direction_mem routes rho cross margins hgap p q hpk hqk hr)

/- -/
theorem Setup.final_key_direction_mem (s : Setup frame) (routes : HostRoutes s)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (hXL : KeyXRouteLow s routes) (hYL : KeyYRouteLow s routes)
    (q : V) (hqk : q ≠ s.key) :
    Dir.posZ ∈ F (s.finalPlate routes s.key) (s.finalPlate routes q) := by
  apply (mem_F _ _ _).mpr
  refine ⟨1, by norm_num, ?_⟩
  intro t ht _
  exact actual_final_key_ray s routes hX hY
    (s.final_key_initial_noCollision routes hXL hYL) q hqk t ht.le

theorem Setup.final_key_edge_mask (s : Setup frame) (routes : HostRoutes s)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (hXL : KeyXRouteLow s routes) (hYL : KeyYRouteLow s routes)
    (q : V) (ha : frame.graph.Adj s.key q) :
    F (s.finalPlate routes s.key) (s.finalPlate routes q) = {Dir.posZ} := by
  have hne := ((frame.adjacency s.key q).mp ha).1
  have hqk : q ≠ s.key := by
    intro he
    exact hne (congrArg (fun v => (frame.rectangle v).normal) he.symm)
  have hsub : F (s.finalPlate routes s.key) (s.finalPlate routes q) ⊆ {Dir.posZ} := by
    cases hq : (frame.rectangle q).normal with
    | x => exact s.final_key_x_mask_subset routes q hq ha
    | y => exact s.final_key_y_mask_subset routes q hq ha
    | z => exact False.elim (hne (s.key_normal.trans hq.symm))
  apply Finset.Subset.antisymm hsub
  exact Finset.singleton_subset_iff.mpr (s.final_key_direction_mem routes hX hY hXL hYL q hqk)

/-- Ordered from the first argument's motion; key orientation precedes rank. -/
def Setup.edgeDirection (s : Setup frame) (p q : V) : Dir :=
  if p = s.key then .posZ else if q = s.key then .negZ else
    if s.rank p < s.rank q then ordinaryDirection (frame.rectangle p).normal
    else -(ordinaryDirection (frame.rectangle q).normal)

/-- Every actual graph edge has its correct exact singleton in final coordinates.
All free-direction membership comes from the actual construction's paths. -/
theorem Setup.final_edge_mask (s : Setup frame) (routes : HostRoutes s)
    (rho : ℝ) (cross : CrossRouteGeometry s routes)
    (margins : RouteFibreMargins s routes rho)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (hXL : KeyXRouteLow s routes) (hYL : KeyYRouteLow s routes)
    (hinj : Function.Injective s.rank)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (p q : V) (ha : frame.graph.Adj p q) :
    F (s.finalPlate routes p) (s.finalPlate routes q) = {s.edgeDirection p q} := by
  by_cases hpk : p = s.key
  · subst p
    simpa only [Setup.edgeDirection, if_pos rfl] using
      s.final_key_edge_mask routes hX hY hXL hYL q ha
  · by_cases hqk : q = s.key
    · subst q
      have H : F (s.finalPlate routes p) (s.finalPlate routes s.key) = {Dir.negZ} :=
        singleton_mask_reverse (s.final_key_edge_mask routes hX hY hXL hYL p ha.symm)
      simpa only [Setup.edgeDirection, if_neg hpk, if_pos rfl] using H
    · by_cases hr : s.rank p < s.rank q
      · simpa only [Setup.edgeDirection, if_neg hpk, if_neg hqk, if_pos hr] using
          s.final_ordinary_edge_mask routes rho cross margins hgap p q hpk hqk ha hr
      · have hpq : p ≠ q := by
          intro he
          exact ((frame.adjacency p q).mp ha).1
            (congrArg (fun v => (frame.rectangle v).normal) he)
        have hneq : s.rank p ≠ s.rank q := fun he => hpq (hinj he)
        have hqr : s.rank q < s.rank p := by omega
        simpa only [Setup.edgeDirection, if_neg hpk, if_neg hqk, if_neg hr] using
          singleton_mask_reverse
            (s.final_ordinary_edge_mask routes rho cross margins hgap q p hqk hpk ha.symm hqr)

theorem Setup.final_edge_realJoint (s : Setup frame) (routes : HostRoutes s)
    (rho : ℝ) (cross : CrossRouteGeometry s routes)
    (margins : RouteFibreMargins s routes rho)
    (hX : KeyXRouteClear s routes) (hY : KeyYRouteClear s routes)
    (hXL : KeyXRouteLow s routes) (hYL : KeyYRouteLow s routes)
    (hinj : Function.Injective s.rank)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)
    (p q : V) (ha : frame.graph.Adj p q) :
    RealJoint (s.finalPlate routes p) (s.finalPlate routes q) :=
  Gadgets.realJoint_of_singleton
    (s.final_edge_mask routes rho cross margins hX hY hXL hYL hinj hgap p q ha)

#print axioms Setup.final_ordinary_direction_mem
#print axioms Setup.final_ordinary_edge_mask
#print axioms Setup.final_key_direction_mem
#print axioms Setup.final_key_edge_mask
#print axioms Setup.final_edge_mask
#print axioms Setup.final_edge_realJoint

end CapAssembly
end BlockGeom
end Conj1

