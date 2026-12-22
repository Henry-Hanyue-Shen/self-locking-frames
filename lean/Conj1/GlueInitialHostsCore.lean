import Mathlib
import Conj1.GlueStaticJointsKeysWindows
import Conj1.GlueMotionRealizeEnvelopesMaterial

/- -/
namespace Conj1
namespace GlueInitial

open GlueGeom GlueMotion GlueStaticJoints BlockGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

theorem cap_gate_height (z : V) (p : GlobalLayout.CapPort (s.capData z))
    {a : PlanePoint} (ha : a ∈ (s.capHostReferenceGate z p).closed) :
    a 1 ≤ (frame.rectangle z).support - 1/25 := by
  have hh := (ha 1).2
  cases p with
  | ordinary p =>
    cases p <;>
      simpa [GlobalLayout.capHostReferenceGate, ordinaryHostGate, rectangle] using hh
  | rootZ p =>
    cases p <;>
      change a 1 ≤ (frame.rectangle z).support - 99/100 at hh <;>
      linarith
  | rootY p =>
    change a 1 ≤ (frame.rectangle z).support - 99/100 at hh
    linarith
  | bridgeX p =>
    simpa [GlobalLayout.capHostReferenceGate, ordinaryHostGate, rectangle] using hh
  | bridgeY p =>
    simpa [GlobalLayout.capHostReferenceGate, ordinaryHostGate, rectangle] using hh

theorem originalX_cap_localize (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (z v : V)
    (hz : (frame.rectangle z).normal = .z) (hv : (frame.rectangle v).normal = .x)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z v = some p)
    {x : Point} (hbox : Axis.x.project x ∈ (s.capReferenceBox z v).closed)
    (hhigh : (frame.rectangle z).support - 1/25 < x .z)
    (hx : x ∈ (r.originalPlate v).solid) :
    x ∈ ((s.capHostPatch z v p).plate s.hpos).solid := by
  classical
  obtain ⟨hlo, hhi, hm⟩ := (mem_solid_iff (r.originalPlate v) x).mp hx
  rw [r.originalPlate_normal, hv] at hlo hhi hm
  rw [r.originalPlate_support, r.originalPlate_thickness] at hlo hhi
  rw [r.originalPlate_profile v (by simp [hv])] at hm
  obtain ⟨q, hq, hxq⟩ := hm
  have hadj : frame.graph.Adj z v := (s.capChoice_present z v hz).mp (by simp [hp])
  have hpatch : Axis.x.project x ∈ (s.capHostPatch z v p).profile.carrier := by
    rcases (r.mem_hostProfile_rectangles v q).mp hq with hroute | ⟨a, ha, hqa⟩
    · have hr : Axis.x.project x ∈ (r.reference v).carrier := by
        simpa [XYLayout.RoutedCores.finalRoute, hv] using
          (show Axis.x.project x ∈ (r.finalRoute v).carrier from ⟨q, hroute, hxq⟩)
      have hg := (hw.cap z v v hz hadj rfl p hp _ hr
        (cap_box_subset_reference_window z v hbox)).2
      have hl := cap_gate_height z p hg
      change x .z ≤ (frame.rectangle z).support - 1/25 at hl
      exact (not_lt_of_ge hl hhigh).elim
    · have ha' : a ∈ s.capHostPatches v ∨ a ∈ t.xHostPatches v := by
        simpa [XYLayout.fixedPatches, hv] using ha
      rcases ha' with hcap | hlow
      · obtain ⟨w, hwz, b, hb, rfl⟩ := (s.mem_capHostPatches v a).mp hcap
        have hpoint : Axis.x.project x ∈ (s.capHostPatch w v b).profile.carrier :=
          ⟨q, hqa, hxq⟩
        have hbwin : Axis.x.project x ∈ (s.capReferenceBox w v).closed := by
          simpa only [hv, if_true] using s.capChoice_patch_in_referenceBox w v hb hpoint
        have he := (capBox_owner_eq_of_common hbox hbwin).1
        subst w
        have hpb : p = b := Option.some.inj (hp.symm.trans hb)
        subst b
        exact hpoint
      · obtain ⟨y, hy, he, rfl⟩ := (t.mem_xHostPatches v a).mp hlow
        have hlowbox := actual_xy_host_in_reference_box t y v
          (show Axis.x.project x ∈ (t.xHostPatch y v).profile.carrier from ⟨q, hqa, hxq⟩)
        exact (xy_reference_cap_different_height t y v z v hlowbox hbox rfl).elim
  apply (mem_solid_iff ((s.capHostPatch z v p).plate s.hpos) x).mpr
  have hn := (s.capChoice_host_data z v hp).1
  have hs := (s.capChoice_host_data z v hp).2
  simpa only [CapHosts.Patch.plate_normal, CapHosts.Patch.plate_support,
    CapHosts.Patch.plate_halfThickness, s.capHostPatch_normal, s.capHostPatch_support,
    hn, hs, hv] using And.intro hlo (And.intro hhi hpatch)

theorem originalY_cap_localize (t : XYLayout s) (r : t.RoutedCores)
    (hw : t.RouteWindows r.reference) (z v : V)
    (hz : (frame.rectangle z).normal = .z) (hv : (frame.rectangle v).normal = .y)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z v = some p)
    {x : Point} (hbox : Axis.y.project x ∈ realizationPhi s '' (s.capReferenceBox z v).closed)
    (hhigh : (frame.rectangle z).support - 1/25 < x .z)
    (hx : x ∈ (r.originalPlate v).solid) :
    x ∈ ((s.capHostPatch z v p).plate s.hpos).solid := by
  classical
  obtain ⟨a, ha, hea⟩ := hbox
  have ha1 : a 1 = x .z := by
    have he := congrArg (fun f : PlanePoint => f 1) hea
    simpa only [realizationPhi_one, Axis.project, Axis.tangent] using he
  obtain ⟨hlo, hhi, hm⟩ := (mem_solid_iff (r.originalPlate v) x).mp hx
  rw [r.originalPlate_normal, hv] at hlo hhi hm
  rw [r.originalPlate_support, r.originalPlate_thickness] at hlo hhi
  rw [r.originalPlate_profile v (by simp [hv])] at hm
  obtain ⟨q, hq, hxq⟩ := hm
  have hadj : frame.graph.Adj z v := (s.capChoice_present z v hz).mp (by simp [hp])
  have hpatch : Axis.y.project x ∈ (s.capHostPatch z v p).profile.carrier := by
    rcases (r.mem_hostProfile_rectangles v q).mp hq with hroute | ⟨b, hb, hqb⟩
    · have hr : Axis.y.project x ∈ realizationPhi s '' (r.reference v).carrier := by
        simpa [XYLayout.RoutedCores.finalRoute, hv, stretchProfile,
          mapProfile_carrier, realizationPhi] using
          (show Axis.y.project x ∈ (r.finalRoute v).carrier from ⟨q, hroute, hxq⟩)
      obtain ⟨c, hc, hec⟩ := hr
      have he : c = a := (realizationPhi s).injective (hec.trans hea.symm)
      subst c
      have hg := (hw.cap z v v hz hadj rfl p hp a hc
        (cap_box_subset_reference_window z v ha)).2
      have hl := cap_gate_height z p hg
      rw [ha1] at hl
      exact (not_lt_of_ge hl hhigh).elim
    · have hcases : b ∈ s.capHostPatches v ∨ b = t.macroPatch v := by
        by_cases hh : t.hasMacro v
        · simpa [XYLayout.fixedPatches, hv, hh] using hb
        · exact Or.inl (by simpa [XYLayout.fixedPatches, hv, hh] using hb)
      rcases hcases with hcap | rfl
      · obtain ⟨w, hwz, c, hc, rfl⟩ := (s.mem_capHostPatches v b).mp hcap
        have hpoint : Axis.y.project x ∈ (s.capHostPatch w v c).profile.carrier :=
          ⟨q, hqb, hxq⟩
        have hcw : Axis.y.project x ∈ realizationPhi s '' (s.capReferenceBox w v).closed := by
          have hh := s.capChoice_patch_in_referenceBox w v hc hpoint
          simpa [hv, mapRect_closed, realizationPhi] using hh
        obtain ⟨d, hd, hed⟩ := hcw
        have he : d = a := (realizationPhi s).injective (hed.trans hea.symm)
        subst d
        have hew := (capBox_owner_eq_of_common ha hd).1
        subst w
        have hpc : p = c := Option.some.inj (hp.symm.trans hc)
        subst c
        exact hpoint
      · have hpoint : Axis.y.project x ∈ (t.macroPatch v).profile.carrier := ⟨q, hqb, hxq⟩
        have he : (t.macroPatch v).profile.carrier =
            realizationPhi s '' (t.referenceProfile v).carrier := mapProfile_carrier _ _
        rw [he] at hpoint
        obtain ⟨c, hc, hec⟩ := hpoint
        have heca : c = a := (realizationPhi s).injective (hec.trans hea.symm)
        subst c
        exact (macro_reference_cap_different_height t v z v
          (actual_macro_in_reference_box t v hc) ha rfl).elim
  apply (mem_solid_iff ((s.capHostPatch z v p).plate s.hpos) x).mpr
  have hn := (s.capChoice_host_data z v hp).1
  have hs := (s.capChoice_host_data z v hp).2
  simpa only [CapHosts.Patch.plate_normal, CapHosts.Patch.plate_support,
    CapHosts.Patch.plate_halfThickness, s.capHostPatch_normal, s.capHostPatch_support,
    hn, hs, hv] using And.intro hlo (And.intro hhi hpatch)

/-- Closed localization of the host suffices because the colliding point is
in an OPEN constituent of the key. -/
theorem not_collision_of_solid_localization {key host localHost : Plate}
    (hlocal : ¬ Collision key localHost 0)
    (hloc : ∀ x ∈ key.solid, x ∈ host.solid → x ∈ localHost.solid) :
    ¬ Collision key host 0 := by
  rintro ⟨a, ha, b, hb, x, hx, hy⟩
  have hxa : x ∈ a.openSet := by
    simpa only [sub_zero] using (a.mem_open_translate 0 x).mp hx
  have hxkey : x ∈ key.solid := ⟨a, ha, Box.openSet_subset_closed a hxa⟩
  have hxhost : x ∈ host.solid := ⟨b, hb, Box.openSet_subset_closed b hy⟩
  have hn : ¬ Collision localHost key 0 := by
    intro hc
    apply hlocal
    simpa only [neg_zero] using (collision_reverse localHost key 0).mp hc
  exact Plate.not_solid_of_mem_openBox_of_not_collision hn ha hxa (hloc x hxkey hxhost)

#print axioms originalX_cap_localize
#print axioms originalY_cap_localize
#print axioms not_collision_of_solid_localization
end
end GlueInitial
end Conj1
