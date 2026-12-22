import Mathlib
import Conj1.GlueStaticNonedgesCapBounds
import Conj1.GlueStaticNonedgesSource
import Conj1.GlueMotionRealizeEnvelopesMaterial

/-! All actual cap material in an original host slab belongs to a real
neighbour's private window. Strict nonedges follow from the SAME envelopes. -/

namespace Conj1
namespace GlueGeom

open BlockGeom BlockGeom.Caps

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

namespace GlobalLayout

variable (s : GlobalLayout frame)

theorem cap_x_slab_window (z : V) (hz : (frame.rectangle z).normal = .z)
    {u : Point} (hu : u ∈ (s.capPlate z).solid)
    (hx : globalSupportMin frame-s.h ≤ u .x) :
    ∃ v, (frame.rectangle v).normal = .x ∧ frame.graph.Adj z v ∧
      Axis.x.project u ∈ (s.capReferenceBox z v).closed := by
  have hs := (mem_solid_iff (s.capPlate z) u).mp hu
  obtain ⟨a, ha, hua⟩ := hs.2.2
  rcases s.cap_rect_source z ha with rfl | ⟨v, p, hp, hap⟩
  · have hup := (hua 0).2
    change u .x ≤ leftStretch (globalCut frame) (globalScale frame s.h) (s.capData z).rx at hup
    have hls : leftStretch (globalCut frame) (globalScale frame s.h) (s.capData z).rx ≤
        (s.capData z).rx := leftStretch_le_self (globalScale_gt_one frame s.hpos s.hsmall).le
    have hfar := globalCapOrigin_far frame (s.depth z).val
    change (s.capData z).rx < globalSupportMin frame-90 at hfar
    exact (by linarith [s.hsmall] : False).elim
  · obtain ⟨hn, hlo, hhi⟩ := s.capPort_x_entry z p hap hua hx
    rw [s.capChoice_hostSlot z v hp] at hlo hhi
    have hv := (s.capChoice_host_data z v hp).1.symm.trans hn
    have he := (s.capChoice_present z v hz).mp (by simp [hp])
    refine ⟨v, hv, he, ?_⟩
    intro i
    fin_cases i
    · exact ⟨hlo, hhi⟩
    · have hsl : (frame.rectangle z).support-s.h ≤ u .z := hs.1
      have hsu : u .z ≤ (frame.rectangle z).support+s.h := hs.2.1
      change (frame.rectangle z).support-1 ≤ u .z ∧ u .z ≤ (frame.rectangle z).support+1
      constructor <;> linarith [s.hsmall]

theorem cap_y_slab_window (z : V) (hz : (frame.rectangle z).normal = .z)
    {u : Point} (hu : u ∈ (s.capPlate z).solid)
    (hy : globalSupportMin frame-s.h ≤ u .y) :
    ∃ v, (frame.rectangle v).normal = .y ∧ frame.graph.Adj z v ∧
      Axis.y.project u ∈ GlueMotion.realizationPhi s '' (s.capReferenceBox z v).closed := by
  have hs := (mem_solid_iff (s.capPlate z) u).mp hu
  obtain ⟨a, ha, hua⟩ := hs.2.2
  rcases s.cap_rect_source z ha with rfl | ⟨v, p, hp, hap⟩
  · have hup : u .y ≤ (s.capData z).ry := (hua 1).2
    have hfar := globalCapOrigin_far frame (s.depth z).val
    change (s.capData z).ry < globalSupportMin frame-90 at hfar
    exact (by linarith [s.hsmall] : False).elim
  · obtain ⟨hn, hlo, hhi⟩ := s.capPort_y_entry z p hap hua hy
    rw [s.capChoice_hostSlot z v hp] at hlo hhi
    have hv := (s.capChoice_host_data z v hp).1.symm.trans hn
    have he := (s.capChoice_present z v hz).mp (by simp [hp])
    refine ⟨v, hv, he, ?_⟩
    change Axis.y.project u ∈ coordinateHomeomorph
      (xStretchPlaneAxes (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))) '' _
    rw [← mapRect_closed]
    intro i
    fin_cases i
    · exact ⟨hlo, hhi⟩
    · have hsl : (frame.rectangle z).support-s.h ≤ u .z := hs.1
      have hsu : u .z ≤ (frame.rectangle z).support+s.h := hs.2.1
      change (frame.rectangle z).support-1 ≤ u .z ∧ u .z ≤ (frame.rectangle z).support+1
      constructor <;> linarith [s.hsmall]

end GlobalLayout

namespace XYLayout.RoutedCores

variable {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores) (hR : t.RouteWindows r.reference)

include hR

theorem zx_nonedge_not_touching (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hne : ¬ frame.graph.Adj z x) : ¬ Touching (r.originalPlate z) (r.originalPlate x) := by
  rintro ⟨u, huz, hux⟩
  rw [r.originalPlate_eq_cap z hz] at huz
  have hp := (mem_solid_iff (r.originalPlate x) u).mp hux
  have hl : (frame.rectangle x).support-s.h ≤ u .x := by
    simpa only [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness, hx] using hp.1
  obtain ⟨v, hv, he, hbox⟩ := s.cap_x_slab_window z hz huz
    (by linarith [globalSupportMin_le frame x])
  have hxv : x ≠ v := by rintro rfl; exact hne he
  have hxp : Axis.x.project u ∈ (r.originalPlate x).profile.carrier := by
    simpa only [r.originalPlate_normal, hx] using hp.2.2
  have henv := GlueMotion.actual_X_original_in_envelope t r x hx hxp
  have hvEnv := GlueMotion.reference_cap_box_subset t r.reference z v hz he hbox
  exact Set.disjoint_left.mp (GlueMotion.actual_reference_envelopes_disjoint t r.reference hR
    hxv (hx.trans hv.symm) (by simp [hx])) henv hvEnv

theorem zy_nonedge_not_touching (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hne : ¬ frame.graph.Adj z y) : ¬ Touching (r.originalPlate z) (r.originalPlate y) := by
  rintro ⟨u, huz, huy⟩
  rw [r.originalPlate_eq_cap z hz] at huz
  have hp := (mem_solid_iff (r.originalPlate y) u).mp huy
  have hl : (frame.rectangle y).support-s.h ≤ u .y := by
    simpa only [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness, hy] using hp.1
  obtain ⟨v, hv, he, hbox⟩ := s.cap_y_slab_window z hz huz
    (by linarith [globalSupportMin_le frame y])
  have hyv : y ≠ v := by rintro rfl; exact hne he
  have hyp : Axis.y.project u ∈ (r.originalPlate y).profile.carrier := by
    simpa only [r.originalPlate_normal, hy] using hp.2.2
  obtain ⟨a, ha, hea⟩ := GlueMotion.actual_Y_original_in_envelope t r y hy hyp
  obtain ⟨b, hb, heb⟩ := hbox
  have hab : a = b := (GlueMotion.realizationPhi s).injective (hea.trans heb.symm)
  subst b
  have hvEnv := GlueMotion.reference_cap_box_subset t r.reference z v hz he hb
  exact Set.disjoint_left.mp (GlueMotion.actual_reference_envelopes_disjoint t r.reference hR
    hyv (hy.trans hv.symm) (by simp [hy])) ha hvEnv

end XYLayout.RoutedCores

#print axioms GlobalLayout.cap_x_slab_window
#print axioms GlobalLayout.cap_y_slab_window
#print axioms XYLayout.RoutedCores.zx_nonedge_not_touching
#print axioms XYLayout.RoutedCores.zy_nonedge_not_touching

end
end GlueGeom
end Conj1
