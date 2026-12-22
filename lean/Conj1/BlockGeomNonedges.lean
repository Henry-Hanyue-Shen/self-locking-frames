import Mathlib
import Conj1.BlockGeomHostDisjoint
import Conj1.BlockGeomCapFootprints
import Conj1.BlockGeomXYFootprints

/-!
# Strict nonedges from the complete actual material

Slab footprints return genuine neighbours of each cap. A nonedge therefore
meets only a foreign label's fixed window, which the actual host patches
already avoid. Only the route's foreign-window exclusion is an input.
-/

namespace Conj1
namespace BlockGeom

theorem fullHostProfile_mem_route_or_set {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (route : Profile) (patches : List (HostPatch h))
    (gates : ∀ p ∈ patches, p.gate.closed ⊆ route.carrier) (S : Set PlanePoint)
    (hpatch : ∀ p ∈ patches, (p.profile hh hs).carrier ⊆ S) {u : PlanePoint}
    (hu : u ∈ (fullHostProfile hh hs route patches gates).carrier) :
    u ∈ route.carrier ∨ u ∈ S := by
  obtain ⟨r, hr, hur⟩ := hu
  rcases (fullHostProfile_mem_rectangles hh hs route patches gates r).mp hr with hr | hr
  · exact Or.inl ⟨r, hr, hur⟩
  · obtain ⟨p, hp, hr⟩ := hr
    exact Or.inr (hpatch p hp ⟨r, hr, hur⟩)

namespace CapAssembly

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem Setup.xz_not_touching (s : Setup frame) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hne : ¬ frame.graph.Adj z x) (route : Profile)
    (gates : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ v (hv : (frame.rectangle v).normal = .x), x ≠ v →
      Disjoint route.carrier (s.xFixedRegion v hv)) :
    ¬ Touching (s.plate z) (s.xPlate x hx route gates) := by
  rintro ⟨u, huz, hux⟩
  have hc := (GlueGeom.mem_solid_iff (s.plate z) u).mp huz
  have hh := (GlueGeom.mem_solid_iff (s.xPlate x hx route gates) u).mp hux
  have hxentry : s.axisMin .x-s.h ≤ (Axis.z.project u) 0 := by
    have hslab := hh.1
    change (frame.rectangle x).support-s.h ≤ u .x at hslab
    change s.axisMin .x-s.h ≤ u .x
    linarith [s.min_le_support .x x hx]
  obtain ⟨v, hv, hav, hlo, hhi⟩ := s.x_slab_rows z hz hc.2.2 hxentry
  have hxv : x ≠ v := by
    intro he
    apply hne
    simpa [← he] using hav
  have hbuf : Axis.x.project u ∈
      (privateBuffer (s.xPort z v hv).eta (frame.rectangle z).support).closed := by
    intro i
    fin_cases i
    · change (s.xPort z v hv).eta-2 ≤ u .y ∧ u .y ≤ (s.xPort z v hv).eta+2
      change (s.xPort z v hv).eta-1 ≤ u .y at hlo
      change u .y ≤ (s.xPort z v hv).eta+1 at hhi
      constructor <;> linarith
    · change (frame.rectangle z).support-2 ≤ u .z ∧
        u .z ≤ (frame.rectangle z).support+2
      have hlow := hc.1
      have hupp := hc.2.1
      change (frame.rectangle z).support-s.h ≤ u .z at hlow
      change u .z ≤ (frame.rectangle z).support+s.h at hupp
      constructor <;> linarith [s.hsmall]
  have hforeign : Axis.x.project u ∈ s.xFixedRegion v hv := Or.inl ⟨z, hz, hbuf⟩
  have hparts := fullHostProfile_mem_route_or_set s.hpos s.hsmall route
    (s.xPatches x hx) gates (s.xFixedRegion x hx)
    (fun p hp => s.xPatch_in_fixedRegion x hx p hp) hh.2.2
  rcases hparts with hrt | hfixed
  · exact Set.disjoint_left.mp (hroute v hv hxv) hrt hforeign
  · exact Set.disjoint_left.mp (s.xFixedRegions_disjoint x v hx hv hxv) hfixed hforeign

theorem Setup.yz_not_touching (s : Setup frame) (z y : V)
    (hz : (frame.rectangle z).normal = .z) (hy : (frame.rectangle y).normal = .y)
    (hne : ¬ frame.graph.Adj z y) (route : Profile)
    (gates : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ v (hv : (frame.rectangle v).normal = .y), y ≠ v →
      Disjoint route.carrier (s.yFixedRegion v hv)) :
    ¬ Touching (s.plate z) (s.yPlate y hy route gates) := by
  rintro ⟨u, huz, huy⟩
  have hc := (GlueGeom.mem_solid_iff (s.plate z) u).mp huz
  have hh := (GlueGeom.mem_solid_iff (s.yPlate y hy route gates) u).mp huy
  have hyentry : s.axisMin .y-s.h ≤ (Axis.z.project u) 1 := by
    have hslab := hh.1
    change (frame.rectangle y).support-s.h ≤ u .y at hslab
    change s.axisMin .y-s.h ≤ u .y
    linarith [s.min_le_support .y y hy]
  obtain ⟨v, hv, hav, hlo, hhi⟩ := s.y_slab_columns z hz hc.2.2 hyentry
  have hyv : y ≠ v := by
    intro he
    apply hne
    simpa [← he] using hav
  have hbuf : Axis.y.project u ∈
      (privateBuffer (s.yPort z v hv).xi (frame.rectangle z).support).closed := by
    intro i
    fin_cases i
    · change (s.yPort z v hv).xi-2 ≤ u .x ∧ u .x ≤ (s.yPort z v hv).xi+2
      change (s.yPort z v hv).xi-1 ≤ u .x at hlo
      change u .x ≤ (s.yPort z v hv).xi+1 at hhi
      constructor <;> linarith
    · change (frame.rectangle z).support-2 ≤ u .z ∧
        u .z ≤ (frame.rectangle z).support+2
      have hlow := hc.1
      have hupp := hc.2.1
      change (frame.rectangle z).support-s.h ≤ u .z at hlow
      change u .z ≤ (frame.rectangle z).support+s.h at hupp
      constructor <;> linarith [s.hsmall]
  have hforeign : Axis.y.project u ∈ s.yFixedRegion v hv := Or.inl ⟨z, hz, hbuf⟩
  have hparts := fullHostProfile_mem_route_or_set s.hpos s.hsmall route
    (s.yPatches y hy) gates (s.yFixedRegion y hy)
    (fun p hp => s.yPatch_in_fixedRegion y hy p hp) hh.2.2
  rcases hparts with hrt | hfixed
  · exact Set.disjoint_left.mp (hroute v hv hyv) hrt hforeign
  · exact Set.disjoint_left.mp (s.yFixedRegions_disjoint y v hy hv hyv) hfixed hforeign

theorem Setup.xy_not_touching (s : Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hne : ¬ frame.graph.Adj x y) (rx ry : Profile)
    (gx : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ rx.carrier)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ry.carrier)
    (hxr : ∀ v (hv : (frame.rectangle v).normal = .x), x ≠ v →
      Disjoint rx.carrier (s.xFixedRegion v hv))
    (hyr : ∀ u ∈ ry.carrier, u 0 ≤ s.axisMin .x-1) :
    ¬ Touching (s.xPlate x hx rx gx) (s.yPlate y hy ry gy) := by
  rintro ⟨u, hux, huy⟩
  have hxp := (GlueGeom.mem_solid_iff (s.xPlate x hx rx gx) u).mp hux
  have hyp := (GlueGeom.mem_solid_iff (s.yPlate y hy ry gy) u).mp huy
  have hxentry : s.axisMin .x-s.h ≤ u .x := by
    have hslab := hxp.1
    change (frame.rectangle x).support-s.h ≤ u .x at hslab
    linarith [s.min_le_support .x x hx]
  obtain ⟨v, hv, hav, hlo, hhi⟩ :=
    s.yPlate_x_slab_heights y hy ry gy hyr huy hxentry
  have hxv : x ≠ v := by
    intro he
    apply hne
    simpa [← he] using hav
  have hbuf : Axis.x.project u ∈
      (privateBuffer (frame.rectangle y).support (s.xyHeight v y)).closed := by
    intro i
    fin_cases i
    · change (frame.rectangle y).support-2 ≤ u .y ∧
        u .y ≤ (frame.rectangle y).support+2
      have hlow := hyp.1
      have hupp := hyp.2.1
      change (frame.rectangle y).support-s.h ≤ u .y at hlow
      change u .y ≤ (frame.rectangle y).support+s.h at hupp
      constructor <;> linarith [s.hsmall]
    · change s.xyHeight v y-2 ≤ u .z ∧ u .z ≤ s.xyHeight v y+2
      constructor <;> linarith
  have hforeign : Axis.x.project u ∈ s.xFixedRegion v hv := Or.inr ⟨y, hbuf⟩
  have hparts := fullHostProfile_mem_route_or_set s.hpos s.hsmall rx
    (s.xPatches x hx) gx (s.xFixedRegion x hx)
    (fun p hp => s.xPatch_in_fixedRegion x hx p hp) hxp.2.2
  rcases hparts with hrt | hfixed
  · exact Set.disjoint_left.mp (hxr v hv hxv) hrt hforeign
  · exact Set.disjoint_left.mp (s.xFixedRegions_disjoint x v hx hv hxv) hfixed hforeign

#print axioms Setup.xz_not_touching
#print axioms Setup.yz_not_touching
#print axioms Setup.xy_not_touching

end CapAssembly
end BlockGeom
end Conj1
