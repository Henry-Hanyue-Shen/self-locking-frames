import Mathlib
import Conj1.GlueMotionRealizeHostWindows
import Conj1.GlueMotionRealizeCoordinates
import Conj1.GlueMotionGlobal

/-! Actual fixed/fixed same-normal comparisons. These statements consume
the real graph-selected host lists, not arbitrary disjoint initial profiles.
Every permanent cap patch of a different label has a separate private slot.
Routes and XY counterparts remain separate material classes. -/
namespace Conj1
namespace GlueMotion
open GlueGeom

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} (s : GlobalLayout frame)

theorem xPath_y_displacement {h : ℝ} (hh : 0 < h) :
    ∀ u ∈ (xPath h hh).trace, 0 ≤ u .y ∧ u .y ≤ 12*h := by
  apply path_safe
  · constructor
    · exact le_rfl
    · change 0 ≤ 12*h
      positivity
  · change SegmentsSafe (fun u => 0 ≤ u .y ∧ u .y ≤ 12*h) 0
      [⟨.posY, 12*h, by positivity⟩]
    refine ⟨?_, trivial⟩
    intro t ht htop
    dsimp only at htop
    simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using And.intro ht htop
  · intro t ht
    simp [xPath, prefixEnd, AxisSegment.offset, Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;>
      positivity

theorem actual_X_cap_patches_separate (v w : V)
    (hv : (frame.rectangle v).normal = .x) (hw : (frame.rectangle w).normal = .x)
    (hne : v ≠ w) (p q : CapHosts.Patch s.h)
    (hp : p ∈ s.capHostPatches v) (hq : q ∈ s.capHostPatches w)
    {u : Point} (hu0 : 0 ≤ u .y) (hu1 : u .y ≤ 12*s.h) :
    ¬ Collision (p.plate s.hpos) (q.plate s.hpos) u := by
  intro hc
  obtain ⟨x, hxp, hxq⟩ := collision_gives_solid_intersection hc
  have hpp := ((mem_solid_iff (p.plate s.hpos) (x-u)).mp hxp).2.2
  have hqp := ((mem_solid_iff (q.plate s.hpos) x).mp hxq).2.2
  have hpn : p.normal = .x := (s.capHostPatches_original_data v p hp).1.trans hv
  have hqn : q.normal = .x := (s.capHostPatches_original_data w q hq).1.trans hw
  change p.normal.project (x-u) ∈ p.profile.carrier at hpp
  change q.normal.project x ∈ q.profile.carrier at hqp
  rw [hpn] at hpp
  rw [hqn] at hqp
  obtain ⟨a, ha, hxa⟩ := hpp
  obtain ⟨b, hb, hxb⟩ := hqp
  obtain ⟨z, _, hza⟩ := actual_cap_host_list_window s v p hp ha
  obtain ⟨t, _, htb⟩ := actual_cap_host_list_window s w q hq hb
  rw [hv] at hza
  rw [hw] at htb
  change HostRectWindow a (globalPrivateSlot frame (s.depth z).val (s.index v))
    (frame.rectangle z).support at hza
  change HostRectWindow b (globalPrivateSlot frame (s.depth t).val (s.index w))
    (frame.rectangle t).support at htb
  have hpa := hxa 0
  have hqb := hxb 0
  change a.lo 0 ≤ x .y-u .y ∧ x .y-u .y ≤ a.hi 0 at hpa
  change b.lo 0 ≤ x .y ∧ x .y ≤ b.hi 0 at hqb
  have hg := actual_private_slot_gap frame
    (k := (s.depth z).val) (l := (s.depth t).val)
    (i := s.index v) (j := s.index w)
    (Or.inr (fun he => hne (s.index.injective he)))
  rcases hg with hg | hg
  · linarith [hza.1, hza.2.1, htb.1, htb.2.1, hpa.1, hpa.2, hqb.1, hqb.2, s.hsmall]
  · linarith [hza.1, hza.2.1, htb.1, htb.2.1, hpa.1, hpa.2, hqb.1, hqb.2, s.hsmall]

theorem actual_Y_cap_patches_separate (v w : V)
    (hv : (frame.rectangle v).normal = .y) (hw : (frame.rectangle w).normal = .y)
    (hne : v ≠ w) (p q : CapHosts.Patch s.h)
    (hp : p ∈ s.capHostPatches v) (hq : q ∈ s.capHostPatches w)
    {u : Point} (hu0 : -(globalDelta frame) ≤ u .x) (hu1 : u .x ≤ 0) :
    ¬ Collision (p.plate s.hpos) (q.plate s.hpos) u := by
  intro hc
  obtain ⟨x, hxp, hxq⟩ := collision_gives_solid_intersection hc
  have hpp := ((mem_solid_iff (p.plate s.hpos) (x-u)).mp hxp).2.2
  have hqp := ((mem_solid_iff (q.plate s.hpos) x).mp hxq).2.2
  have hpn : p.normal = .y := (s.capHostPatches_original_data v p hp).1.trans hv
  have hqn : q.normal = .y := (s.capHostPatches_original_data w q hq).1.trans hw
  change p.normal.project (x-u) ∈ p.profile.carrier at hpp
  change q.normal.project x ∈ q.profile.carrier at hqp
  rw [hpn] at hpp
  rw [hqn] at hqp
  obtain ⟨a, ha, hxa⟩ := hpp
  obtain ⟨b, hb, hxb⟩ := hqp
  obtain ⟨z, _, hza⟩ := actual_cap_host_list_window s v p hp ha
  obtain ⟨t, _, htb⟩ := actual_cap_host_list_window s w q hq hb
  rw [hv] at hza
  rw [hw] at htb
  change MappedHostRectWindow (globalCut frame) (globalScale frame s.h)
    a (globalPrivateSlot frame (s.depth z).val (s.index v)) (frame.rectangle z).support at hza
  change MappedHostRectWindow (globalCut frame) (globalScale frame s.h)
    b (globalPrivateSlot frame (s.depth t).val (s.index w)) (frame.rectangle t).support at htb
  have hpa := hxa 0
  have hqb := hxb 0
  change a.lo 0 ≤ x .x-u .x ∧ x .x-u .x ≤ a.hi 0 at hpa
  change b.lo 0 ≤ x .x ∧ x .x ≤ b.hi 0 at hqb
  have hg := actual_stretched_slot_gap frame s.hpos s.hsmall
    (k := (s.depth z).val) (l := (s.depth t).val)
    (i := s.index v) (j := s.index w)
    (Or.inr (fun he => hne (s.index.injective he)))
  rcases hg with hg | hg
  · linarith [hza.1, hza.2.1, htb.1, htb.2.1, hpa.1, hpa.2, hqb.1, hqb.2,
      globalDelta_pos frame]
  · linarith [hza.1, hza.2.1, htb.1, htb.2.1, hpa.1, hpa.2, hqb.1, hqb.2]

theorem actual_X_cap_patches_complete_path (v w : V)
    (hv : (frame.rectangle v).normal = .x) (hw : (frame.rectangle w).normal = .x)
    (hne : v ≠ w) (p q : CapHosts.Patch s.h)
    (hp : p ∈ s.capHostPatches v) (hq : q ∈ s.capHostPatches w) :
    ∀ u ∈ (xPath s.h s.hpos).trace, ¬ Collision (p.plate s.hpos) (q.plate s.hpos) u := by
  intro u hu
  have hd := xPath_y_displacement s.hpos u hu
  exact actual_X_cap_patches_separate s v w hv hw hne p q hp hq hd.1 hd.2

theorem actual_Y_cap_patches_complete_path (v w : V)
    (hv : (frame.rectangle v).normal = .y) (hw : (frame.rectangle w).normal = .y)
    (hne : v ≠ w) (p q : CapHosts.Patch s.h)
    (hp : p ∈ s.capHostPatches v) (hq : q ∈ s.capHostPatches w) :
    ∀ u ∈ (yPath (globalDelta frame) (globalDelta_pos frame)).trace,
      ¬ Collision (p.plate s.hpos) (q.plate s.hpos) u := by
  intro u hu
  have hd := yPath_displacement (globalDelta_pos frame) u hu
  exact actual_Y_cap_patches_separate s v w hv hw hne p q hp hq hd.1 hd.2.1

theorem actual_rootY_cap_patches_complete_path (v w : V)
    (hv : (frame.rectangle v).normal = .y) (hw : (frame.rectangle w).normal = .y)
    (hne : v ≠ w) (p q : CapHosts.Patch s.h)
    (hp : p ∈ s.capHostPatches v) (hq : q ∈ s.capHostPatches w) :
    ∀ u ∈ rootYPath.trace, ¬ Collision (p.plate s.hpos) (q.plate s.hpos) u := by
  intro u hu
  change u ∈ (rayPath .posY).trace at hu
  obtain ⟨t, ht, rfl⟩ := (mem_rayPath_trace .posY u).mp hu
  apply actual_Y_cap_patches_separate s v w hv hw hne p q hp hq
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using
      (show -(globalDelta frame) ≤ 0 by linarith [globalDelta_pos frame])
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]

#print axioms actual_X_cap_patches_separate
#print axioms actual_X_cap_patches_complete_path
#print axioms actual_Y_cap_patches_separate
#print axioms actual_Y_cap_patches_complete_path
#print axioms actual_rootY_cap_patches_complete_path
end
end GlueMotion
end Conj1
