import Conj1.LetterACombXY
import Conj1.LetterASeparation

/-!
# Exact thick XY contacts of the actual comb assembly

The entire solids, including all constituent-box seams, are considered.
XY edge heights are unchanged by extrusion. The three specified tip
shortenings produce one exact face and no interior intersection.
-/

noncomputable section

namespace Conj1.LetterA

/-- An intersection contained in a coordinate plane has no common
three-dimensional interior points. -/
theorem interiors_disjoint_of_flat_intersection (S T : Set Point) (a : Axis) (c : ℝ)
    (hflat : ∀ w ∈ S, w ∈ T → w a = c) : Disjoint (interior S) (interior T) := by
  apply Set.disjoint_left.mpr
  intro w hwS hwT
  have hopen : IsOpen (interior S ∩ interior T) := isOpen_interior.inter isOpen_interior
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hwS, hwT⟩)
  let r : Point := fun j => if j = a then w a + ε / 2 else w j
  have hdist : dist r w ≤ ε / 2 := by
    apply (dist_pi_le_iff (by linarith : 0 ≤ ε / 2)).mpr
    intro j
    by_cases hj : j = a
    · subst j
      simp only [r, if_pos rfl, Real.dist_eq]
      change |w a + ε / 2 - w a| ≤ ε / 2
      rw [show w a + ε / 2 - w a = ε / 2 by ring,
        abs_of_nonneg (by linarith : 0 ≤ ε / 2)]
    · simp [r, hj]
      linarith
  have hr : r ∈ Metric.ball w ε := lt_of_le_of_lt hdist (by linarith)
  have hrS := interior_subset (hb hr).1
  have hrT := interior_subset (hb hr).2
  have he := hflat r hrS hrT
  have hew := hflat w (interior_subset hwS) (interior_subset hwT)
  simp only [r, if_pos rfl] at he
  linarith

namespace GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

theorem mem_thickProfile_iff (u : V) (w : PlanePoint) :
    w ∈ (D.thickProfile u).carrier ↔ w ∈ (D.core u).closed ∨
      ∃ v, ∃ huv : G.Adj u v, w ∈ (D.thickTooth u v huv).closed := by
  change (∃ r ∈ D.core u :: D.thickTeeth u, w ∈ r.closed) ↔ _
  constructor
  · rintro ⟨r, hr, hw⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl hw
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact Or.inr ⟨v.val, (G.mem_neighborFinset u v.val).mp v.property, hw⟩
  · rintro (hw | ⟨v, huv, hw⟩)
    · exact ⟨D.core u, List.mem_cons_self, hw⟩
    · refine ⟨D.thickTooth u v huv, List.mem_cons_of_mem _ ?_, hw⟩
      apply List.mem_map.mpr
      refine ⟨⟨v, (G.mem_neighborFinset u v).mpr huv⟩, ?_, rfl⟩
      simp

theorem thickTooth_subset_profile (u v : V) (huv : G.Adj u v) :
    (D.thickTooth u v huv).closed ⊆ (D.thickProfile u).carrier := by
  intro w hw
  exact (D.mem_thickProfile_iff u w).mpr (Or.inr ⟨v, huv, hw⟩)

theorem mem_thickPlate_solid (u : V) (w : Point) :
    w ∈ (D.thickPlate u).solid ↔
      ((D.support u).val - p.halfThickness ≤ w (color u) ∧
        w (color u) ≤ (D.support u).val + p.halfThickness) ∧
      (color u).project w ∈ (D.thickProfile u).carrier :=
  BlockTwoNormalCycle.solid_iff (D.thickPlate u) w

theorem x_thick_trace_tooth (u : V) (hu : color u = .x) (w : PlanePoint)
    (hw : w ∈ (D.thickProfile u).carrier) (hcoord : -2 * p.R < w 0) :
    ∃ v, ∃ huv : G.Adj u v, ∃ hv : color v = .y,
      w ∈ (p.xXY (D.support v).val (D.support v).property
        (D.index ⟨(u, v), huv, hu, hv⟩)).closed := by
  rcases (D.mem_thickProfile_iff u w).mp hw with hw | ⟨v, huv, hw⟩
  · have hw' : w ∈ p.xCore.closed := by simpa [core, hu] using hw
    have hhi := (hw' 0).2
    change w 0 ≤ -4 * p.R + p.rho at hhi
    linarith [p.radius, p.width_le]
  · cases hv : color v
    · exact False.elim (D.proper u v huv (hu.trans hv.symm))
    · exact ⟨v, huv, hv, by simpa [thickTooth, hu, hv] using hw⟩
    · have hw' : w ∈ (p.xXZ (D.support u).val (D.support v).val
          (D.support u).property).closed := by simpa [thickTooth, hu, hv] using hw
      have hhi := (hw' 0).2
      change w 0 ≤ -4 * p.R + p.rho at hhi
      linarith [p.radius, p.width_le]

theorem y_thick_trace_tooth (v : V) (hv : color v = .y) (w : PlanePoint)
    (hw : w ∈ (D.thickProfile v).carrier) (hcoord : w 0 < 2 * p.R) :
    ∃ u, ∃ hvu : G.Adj v u, ∃ hu : color u = .x,
      w ∈ (p.yXYThick (D.support u).val (D.support u).property
        (D.index ⟨(u, v), hvu.symm, hu, hv⟩)).closed := by
  rcases (D.mem_thickProfile_iff v w).mp hw with hw | ⟨u, hvu, hw⟩
  · have hw' : w ∈ p.yCore.closed := by simpa [core, hv] using hw
    have hlo := (hw' 0).1
    change 4 * p.R - p.rho ≤ w 0 at hlo
    linarith [p.radius, p.width_le]
  · cases hu : color u
    · exact ⟨u, hvu, hu, by simpa [thickTooth, hu, hv] using hw⟩
    · exact False.elim (D.proper v u hvu (hv.trans hu.symm))
    · have hw' : w ∈ (p.yYZ (D.support v).val (D.support u).val
          (D.support v).property).closed := by simpa [thickTooth, hu, hv] using hw
      have hlo := (hw' 0).1
      change 4 * p.R - p.rho ≤ w 0 at hlo
      linarith [p.radius, p.width_le]

theorem xy_thick_mem_inter_iff (u v : V) (hu : color u = .x) (hv : color v = .y)
    (w : Point) :
    w ∈ (D.thickPlate u).solid ∩ (D.thickPlate v).solid ↔
    ∃ huv : G.Adj u v,
      w .x = (D.support u).val + p.halfThickness ∧
      ((D.support v).val - p.halfThickness ≤ w .y ∧
        w .y ≤ (D.support v).val + p.halfThickness) ∧
      p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2 ≤ w .z ∧
      w .z ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2 := by
  simp only [Set.mem_inter_iff, D.mem_thickPlate_solid u w,
    D.mem_thickPlate_solid v w, hu, hv]
  constructor
  · rintro ⟨⟨hxslab, hx⟩, ⟨hyslab, hy⟩⟩
    have huB := p.support_bounds (D.support u).property
    have hvB := p.support_bounds (D.support v).property
    have hlo : -2 * p.R < Axis.x.project w 0 := by
      change -2 * p.R < w .y
      linarith [p.radius, p.width_le, p.halfThickness_le_width, hyslab.1]
    have hhi : Axis.y.project w 0 < 2 * p.R := by
      change w .x < 2 * p.R
      linarith [p.radius, p.width_le, p.halfThickness_le_width, hxslab.2]
    obtain ⟨v', huv', hv', hxt⟩ := D.x_thick_trace_tooth u hu (Axis.x.project w) hx hlo
    obtain ⟨u', hvu', hu', hyt⟩ := D.y_thick_trace_tooth v hv (Axis.y.project w) hy hhi
    have hzx := hxt 1
    have hzy := hyt 1
    change (p.height (D.index ⟨(u, v'), huv', hu, hv'⟩) - p.rho ≤ w .z ∧
      w .z ≤ p.height (D.index ⟨(u, v'), huv', hu, hv'⟩) + p.rho) at hzx
    change (p.height (D.index ⟨(u', v), hvu'.symm, hu', hv⟩) - p.rho / 2 ≤ w .z ∧
      w .z ≤ p.height (D.index ⟨(u', v), hvu'.symm, hu', hv⟩) + p.rho / 2) at hzy
    have he := D.index_injective (p.height_unique_of_overlap _ _ (w .z) hzx hzy)
    have hp : (u, v') = (u', v) := congrArg Subtype.val he
    have heu : u = u' := congrArg Prod.fst hp
    have hev : v' = v := congrArg Prod.snd hp
    subst u'
    subst v'
    have htip := (hyt 0).1
    change (D.support u).val + p.halfThickness ≤ w .x at htip
    exact ⟨huv', le_antisymm hxslab.2 htip, hyslab, hzy⟩
  · rintro ⟨huv, hxp, hyslab, hlo, hhi⟩
    have huB := p.support_bounds (D.support u).property
    have hvB := p.support_bounds (D.support v).property
    refine ⟨⟨?_, D.thickTooth_subset_profile u v huv ?_⟩,
      ⟨hyslab, D.thickTooth_subset_profile v u huv.symm ?_⟩⟩
    · rw [hxp]
      constructor <;> linarith [p.halfThickness_pos]
    · simp only [thickTooth, hu, hv, dite_true]
      rw [CombParameters.xXY, mem_combRect_closed]
      change ((-4 * p.R - p.rho ≤ w .y ∧ w .y ≤ (D.support v).val + p.rho) ∧
        (p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho ≤ w .z ∧
        w .z ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho))
      constructor <;> constructor <;>
        linarith [p.radius, p.width_pos, p.halfThickness_le_width, hyslab.1, hyslab.2]
    · simp [thickTooth, hv, hu]
      rw [CombParameters.yXYThick, mem_combRect_closed]
      change (((D.support u).val + p.halfThickness ≤ w .x ∧
        w .x ≤ 4 * p.R + p.rho) ∧
        (p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2 ≤ w .z ∧
        w .z ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2))
      rw [hxp]
      exact ⟨⟨le_rfl, by linarith [p.radius, p.width_pos, p.halfThickness_le_width]⟩,
        hlo, hhi⟩

theorem xy_thick_nonedge_disjoint (u v : V) (hu : color u = .x) (hv : color v = .y)
    (hn : ¬ G.Adj u v) : Disjoint (D.thickPlate u).solid (D.thickPlate v).solid := by
  apply Set.disjoint_left.mpr
  intro w hw hw'
  exact hn ((D.xy_thick_mem_inter_iff u v hu hv w).mp ⟨hw, hw'⟩).choose

theorem xy_thick_nonedge_strictlySeparated (u v : V)
    (hu : color u = .x) (hv : color v = .y) (hn : ¬ G.Adj u v) :
    StrictlySeparated (D.thickPlate u).solid (D.thickPlate v).solid :=
  strictlySeparated_of_compact (plate_compact _) (plate_compact _)
    (D.xy_thick_nonedge_disjoint u v hu hv hn)

theorem xy_thick_interiors_disjoint (u v : V)
    (hu : color u = .x) (hv : color v = .y) :
    Disjoint (interior (D.thickPlate u).solid) (interior (D.thickPlate v).solid) := by
  apply interiors_disjoint_of_flat_intersection _ _ .x ((D.support u).val + p.halfThickness)
  intro w hw hw'
  exact ((D.xy_thick_mem_inter_iff u v hu hv w).mp ⟨hw, hw'⟩).choose_spec.1

/-- The positive-area shared face, with area (2h)rho. -/
def xyFacePatch (u v : V) (huv : G.Adj u v) (hu : color u = .x) (hv : color v = .y) :
    FacePatch .x where
  box := {
    lo := fun a => match a with
      | .x => (D.support u).val + p.halfThickness
      | .y => (D.support v).val - p.halfThickness
      | .z => p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2
    hi := fun a => match a with
      | .x => (D.support u).val + p.halfThickness
      | .y => (D.support v).val + p.halfThickness
      | .z => p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2
    ordered := by intro a; cases a <;> dsimp <;> linarith [p.width_pos, p.halfThickness_pos] }
  flat := rfl
  positive := by
    intro a ha
    cases a
    · exact (ha rfl).elim
    · dsimp
      linarith [p.halfThickness_pos]
    · dsimp
      linarith [p.width_pos]

theorem mem_xyFacePatch (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) (w : Point) :
    w ∈ (D.xyFacePatch u v huv hu hv).box.closed ↔
      w .x = (D.support u).val + p.halfThickness ∧
      ((D.support v).val - p.halfThickness ≤ w .y ∧
        w .y ≤ (D.support v).val + p.halfThickness) ∧
      p.height (D.index ⟨(u, v), huv, hu, hv⟩) - p.rho / 2 ≤ w .z ∧
      w .z ≤ p.height (D.index ⟨(u, v), huv, hu, hv⟩) + p.rho / 2 := by
  constructor
  · intro hw
    exact ⟨le_antisymm (hw .x).2 (hw .x).1, hw .y, hw .z⟩
  · rintro ⟨hx, hy, hz⟩ a
    cases a
    · change (D.support u).val + p.halfThickness ≤ w .x ∧
        w .x ≤ (D.support u).val + p.halfThickness
      simp [hx]
    · exact hy
    · exact hz

theorem xy_thick_intersection_eq_face (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) :
    (D.thickPlate u).solid ∩ (D.thickPlate v).solid =
      (D.xyFacePatch u v huv hu hv).box.closed := by
  ext w
  rw [D.xy_thick_mem_inter_iff u v hu hv w, D.mem_xyFacePatch u v huv hu hv w]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨huv, h⟩

theorem xy_thick_faceContact (u v : V) (huv : G.Adj u v)
    (hu : color u = .x) (hv : color v = .y) :
    FaceContact (D.thickPlate u) (D.thickPlate v) := by
  refine ⟨.x, D.xyFacePatch u v huv hu hv, ?_⟩
  rw [D.xy_thick_intersection_eq_face u v huv hu hv]

theorem xy_thick_contact_iff (u v : V) (hu : color u = .x) (hv : color v = .y) :
    G.Adj u v ↔ FaceContact (D.thickPlate u) (D.thickPlate v) := by
  constructor
  · intro huv
    exact D.xy_thick_faceContact u v huv hu hv
  · intro hc
    obtain ⟨w, hw, hw'⟩ := Gadgets.faceContact_touching hc
    exact ((D.xy_thick_mem_inter_iff u v hu hv w).mp ⟨hw, hw'⟩).choose

end GraphCombData

#print axioms interiors_disjoint_of_flat_intersection
#print axioms GraphCombData.mem_thickProfile_iff
#print axioms GraphCombData.xy_thick_mem_inter_iff
#print axioms GraphCombData.xy_thick_nonedge_strictlySeparated
#print axioms GraphCombData.xy_thick_interiors_disjoint
#print axioms GraphCombData.xy_thick_intersection_eq_face
#print axioms GraphCombData.xy_thick_contact_iff

end Conj1.LetterA

end
