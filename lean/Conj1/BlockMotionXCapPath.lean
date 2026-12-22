import Mathlib
import Conj1.BlockMotionHostX
import Conj1.BlockMotionXCapBasic
import Conj1.BlockMotionXYFinal

/-! Actual X--Z and Z--X motions. Foreign-row hypotheses concern only the
route. All permanent local pieces, including removed-neighbour receivers,
are derived from the actual graph-selected patch and cap lists. -/

namespace Conj1
namespace BlockMotion

open BlockGeom

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

structure XCapRouteWindows (s : CapAssembly.Setup frame) (z x : V)
    (hx : (frame.rectangle x).normal = .x) (route : Profile) : Prop where
  foreign : ∀ v, ∀ hv : (frame.rectangle v).normal = .x, v ≠ x →
    Disjoint route.carrier (motionWindow (s.xPort z v hv).eta (frame.rectangle z).support).closed
  own : ∀ q ∈ route.carrier,
    q ∈ (motionWindow (s.xPort z x hx).eta (frame.rectangle z).support).closed →
      (s.xPort z x hx).eta+1/2 ≤ q 0

theorem xEarlier_choice_source (s : CapAssembly.Setup frame) (z v : V)
    (p : Caps.XPort (s.data z))
    (hc : s.ordinaryChoice z v = some (.xEarlier p)) :
    ∃ hx : (frame.rectangle v).normal = .x,
      frame.graph.Adj z v ∧ s.rank v < s.rank z ∧ s.xPort z v hx = p := by
  classical
  by_cases ha : frame.graph.Adj z v
  · by_cases hx : (frame.rectangle v).normal = .x
    · by_cases hr : s.rank v < s.rank z
      · exact ⟨hx, ha, hr, by simpa [CapAssembly.Setup.ordinaryChoice, ha, hx, hr] using hc⟩
      · simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hr] at hc
    · by_cases hy : (frame.rectangle v).normal = .y <;>
        by_cases hr : s.rank v < s.rank z <;>
        simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hy, hr] at hc
  · simp [CapAssembly.Setup.ordinaryChoice, ha] at hc

theorem zEarlierX_choice_source (s : CapAssembly.Setup frame) (z v : V)
    (p : Caps.XPort (s.data z))
    (hc : s.ordinaryChoice z v = some (.zEarlierX p)) :
    ∃ hx : (frame.rectangle v).normal = .x,
      frame.graph.Adj z v ∧ s.rank z ≤ s.rank v ∧ s.xPort z v hx = p := by
  classical
  by_cases ha : frame.graph.Adj z v
  · by_cases hx : (frame.rectangle v).normal = .x
    · by_cases hr : s.rank v < s.rank z
      · simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hr] at hc
      · exact ⟨hx, ha, Nat.le_of_not_gt hr,
          by simpa [CapAssembly.Setup.ordinaryChoice, ha, hx, hr] using hc⟩
    · by_cases hy : (frame.rectangle v).normal = .y <;>
        by_cases hr : s.rank v < s.rank z <;>
        simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hy, hr] at hc
  · simp [CapAssembly.Setup.ordinaryChoice, ha] at hc

theorem whole_x_right_of_cap_core (s : CapAssembly.Setup frame) (z x : V)
    (hx : (frame.rectangle x).normal = .x) (route : Profile)
    (hg : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier) :
    LowerBound (s.xPlate x hx route hg) .x (s.data z).rx := by
  intro b hb
  have he := box_normal_lo (s.xPlate x hx route hg) b hb
  change b.lo .x = (frame.rectangle x).support-s.h at he
  rw [he]
  have hfar := capOrigin_far_left (base := s.axisMin .x)
    (macroWidth_pos (Fintype.card V))
    (show (0:ℝ) ≤ ((s.index z).val:ℝ) by positivity)
  have hmin := s.min_le_support .x x hx
  change capOrigin (s.axisMin .x) (macroWidth (Fintype.card V)) (s.index z).val +
    macroWidth (Fintype.card V) ≤ (frame.rectangle x).support-s.h
  linarith [s.hsmall]

theorem actual_x_cap_row_inputs (s : CapAssembly.Setup frame) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hx : (frame.rectangle x).normal = .x) (hrank : s.rank x < s.rank z)
    (route : Profile) (hg : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (hw : XCapRouteWindows s z x hx route) :
    (∀ p : Caps.XPort (s.data z), Caps.OrdinaryPort.xEarlier p ∈ s.ordinaryPorts z →
      ∀ a ∈ (s.xPlate x hx route hg).boxes,
        RowObstacle (s.data z) p (frame.rectangle z).support .xBeforeZ a) ∧
    (∀ p : Caps.XPort (s.data z), Caps.OrdinaryPort.zEarlierX p ∈ s.ordinaryPorts z →
      ∀ a ∈ (s.xPlate x hx route hg).boxes,
        OutsideRow a p.eta (frame.rectangle z).support) := by
  constructor
  · intro p hp a ha
    obtain ⟨v, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
    obtain ⟨hv, _, _, he⟩ := xEarlier_choice_source s z v p hc
    rw [← he]
    by_cases heq : v = x
    · subst v
      simpa only [hrank, ↓reduceIte] using whole_x_own_row s z x hz hzk hx route hg hw.own a ha
    · exact Or.inl (whole_x_foreign_row s z v x hz hzk hv hx heq route hg
        (hw.foreign v hv heq) a ha)
  · intro p hp a ha
    obtain ⟨v, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
    obtain ⟨hv, _, hvorder, he⟩ := zEarlierX_choice_source s z v p hc
    have hne : v ≠ x := by intro he; subst v; omega
    rw [← he]
    exact whole_x_foreign_row s z v x hz hzk hv hx hne route hg
      (hw.foreign v hv hne) a ha

theorem actual_cap_x_row_inputs (s : CapAssembly.Setup frame) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hx : (frame.rectangle x).normal = .x) (hrank : s.rank z < s.rank x)
    (route : Profile) (hg : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (hw : XCapRouteWindows s z x hx route) :
    (∀ p : Caps.XPort (s.data z), Caps.OrdinaryPort.xEarlier p ∈ s.ordinaryPorts z →
      ∀ a ∈ (s.xPlate x hx route hg).boxes,
        OutsideRow a p.eta (frame.rectangle z).support) ∧
    (∀ p : Caps.XPort (s.data z), Caps.OrdinaryPort.zEarlierX p ∈ s.ordinaryPorts z →
      ∀ a ∈ (s.xPlate x hx route hg).boxes,
        RowObstacle (s.data z) p (frame.rectangle z).support .zBeforeX a) := by
  constructor
  · intro p hp a ha
    obtain ⟨v, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
    obtain ⟨hv, _, hvorder, he⟩ := xEarlier_choice_source s z v p hc
    have hne : v ≠ x := by intro he; subst v; omega
    rw [← he]
    exact whole_x_foreign_row s z v x hz hzk hv hx hne route hg
      (hw.foreign v hv hne) a ha
  · intro p hp a ha
    obtain ⟨v, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
    obtain ⟨hv, _, _, he⟩ := zEarlierX_choice_source s z v p hc
    rw [← he]
    by_cases heq : v = x
    · subst v
      have hn : ¬ s.rank x < s.rank z := by omega
      simpa only [hn, ↓reduceIte] using whole_x_own_row s z x hz hzk hx route hg hw.own a ha
    · exact Or.inl (whole_x_foreign_row s z v x hz hzk hv hx heq route hg
        (hw.foreign v hv heq) a ha)

theorem reference_ordinary_cap_eq (s : CapAssembly.Setup frame)
    (routes : CapAssembly.HostRoutes s) (z : V)
    (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key) :
    s.referencePlate routes z =
      Caps.ordinaryPlate (s.data z) (s.ordinaryPorts z) (frame.rectangle z).support := by
  rw [s.referencePlate_z routes z hz]
  simp [CapAssembly.Setup.plate, CapAssembly.Setup.profile, hzk, Caps.ordinaryPlate] <;> rfl

theorem final_x_z_short_free (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s)
    (x z : V) (hx : (frame.rectangle x).normal = .x)
    (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hrank : s.rank x < s.rank z)
    (hw : XCapRouteWindows s z x hx (routes.xRoute x hx))
    (t : ℝ) (ht : 0 ≤ t) (htop : t ≤ 12*s.h) :
    ¬ Collision (s.finalPlate routes x) (s.finalPlate routes z) (Dir.posY.displacement t) := by
  rw [final_x_motion_iff_reference s routes x z hx _
    (by simp [Dir.displacement, Dir.vec, Dir.axis])]
  rw [s.referencePlate_x routes x hx, reference_ordinary_cap_eq s routes z hz hzk]
  obtain ⟨hr, hf⟩ := actual_x_cap_row_inputs s z x hz hzk hx hrank
    (routes.xRoute x hx) (routes.xGates x hx) hw
  exact reference_x_cap_short _ _ _ _ t ht htop
    (whole_x_right_of_cap_core s z x hx _ _) hr hf

theorem final_x_z_long_free (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s)
    (x z : V) (hx : (frame.rectangle x).normal = .x)
    (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hrank : s.rank x < s.rank z)
    (hw : XCapRouteWindows s z x hx (routes.xRoute x hx))
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (s.finalPlate routes x) (s.finalPlate routes z)
      (Dir.posY.displacement (12*s.h)+Dir.posX.displacement t) := by
  rw [final_x_motion_iff_reference s routes x z hx _
    (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht)]
  rw [s.referencePlate_x routes x hx, reference_ordinary_cap_eq s routes z hz hzk]
  obtain ⟨hr, hf⟩ := actual_x_cap_row_inputs s z x hz hzk hx hrank
    (routes.xRoute x hx) (routes.xGates x hx) hw
  exact reference_x_cap_long _ _ _ _ t ht
    (whole_x_right_of_cap_core s z x hx _ _) hr hf

theorem final_z_x_long_free (s : CapAssembly.Setup frame) (routes : CapAssembly.HostRoutes s)
    (z x : V) (hz : (frame.rectangle z).normal = .z) (hzk : z ≠ s.key)
    (hx : (frame.rectangle x).normal = .x) (hrank : s.rank z < s.rank x)
    (hw : XCapRouteWindows s z x hx (routes.xRoute x hx))
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (s.finalPlate routes z) (s.finalPlate routes x) (Dir.negX.displacement t) := by
  rw [final_motion_against_x_iff_reference s routes z x hx _
    (by simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using neg_nonpos.mpr ht)]
  rw [s.referencePlate_x routes x hx, reference_ordinary_cap_eq s routes z hz hzk]
  obtain ⟨hf, hr⟩ := actual_cap_x_row_inputs s z x hz hzk hx hrank
    (routes.xRoute x hx) (routes.xGates x hx) hw
  exact reference_cap_x_long _ _ _ _ t ht
    (whole_x_right_of_cap_core s z x hx _ _) hf hr

#print axioms actual_x_cap_row_inputs
#print axioms actual_cap_x_row_inputs
#print axioms final_x_z_short_free
#print axioms final_x_z_long_free
#print axioms final_z_x_long_free

end BlockMotion
end Conj1
