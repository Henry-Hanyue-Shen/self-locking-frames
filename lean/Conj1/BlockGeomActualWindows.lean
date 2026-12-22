import Mathlib
import Conj1.BlockGeomContactGraph

/-!
# Actual X fixed windows, filtered by the input normals

These are protection regions, never added material. The cap branch already
ranges over Z normals; the XY branch now ranges only over Y normals.
Actual fixed patches remain completely covered. This removes ghost XY
exclusions while strengthening the static contact theorems' hypotheses.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

def Setup.xActualFixedRegion (s : Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) : Set PlanePoint :=
  {u | (∃ z, (frame.rectangle z).normal = .z ∧
    u ∈ (privateBuffer (s.xPort z x hx).eta (frame.rectangle z).support).closed) ∨
    ∃ y, (frame.rectangle y).normal = .y ∧
      u ∈ (privateBuffer (frame.rectangle y).support (s.xyHeight x y)).closed}

theorem Setup.xActualFixedRegion_subset (s : Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) :
    s.xActualFixedRegion x hx ⊆ s.xFixedRegion x hx := by
  intro u hu
  rcases hu with hu | ⟨y, _, hu⟩
  · exact Or.inl hu
  · exact Or.inr ⟨y, hu⟩

theorem Setup.xPrivateBuffer_subset_actualFixedRegion (s : Setup frame)
    (x : V) (hx : (frame.rectangle x).normal = .x) (z : V)
    (hz : (frame.rectangle z).normal = .z) :
    (privateBuffer (s.xPort z x hx).eta (frame.rectangle z).support).closed ⊆
      s.xActualFixedRegion x hx := fun _ hu => Or.inl ⟨z, hz, hu⟩

theorem Setup.xXYBuffer_subset_actualFixedRegion (s : Setup frame)
    (x : V) (hx : (frame.rectangle x).normal = .x) (y : V)
    (hy : (frame.rectangle y).normal = .y) :
    (privateBuffer (frame.rectangle y).support (s.xyHeight x y)).closed ⊆
      s.xActualFixedRegion x hx := fun _ hu => Or.inr ⟨y, hy, hu⟩

/-- A literal finite list for the protection set; it is not a new Profile. -/
def Setup.xActualWindowRectangles (s : Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) : List Rect :=
  ((s.labels.filter (fun z => decide ((frame.rectangle z).normal = .z))).map
    (fun z => privateBuffer (s.xPort z x hx).eta (frame.rectangle z).support)) ++
  ((s.labels.filter (fun y => decide ((frame.rectangle y).normal = .y))).map
    (fun y => privateBuffer (frame.rectangle y).support (s.xyHeight x y)))

theorem Setup.xActualWindowRectangles_set (s : Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) :
    profileSet (s.xActualWindowRectangles x hx) = s.xActualFixedRegion x hx := by
  ext u
  constructor
  · rintro ⟨r, hr, hu⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
      exact Or.inl ⟨z, of_decide_eq_true (List.mem_filter.mp hz).2, hu⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
      exact Or.inr ⟨y, of_decide_eq_true (List.mem_filter.mp hy).2, hu⟩
  · rintro (⟨z, hz, hu⟩ | ⟨y, hy, hu⟩)
    · refine ⟨privateBuffer (s.xPort z x hx).eta (frame.rectangle z).support,
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨z, ?_, rfl⟩)), hu⟩
      exact List.mem_filter.mpr ⟨s.mem_labels z, by simp [hz]⟩
    · refine ⟨privateBuffer (frame.rectangle y).support (s.xyHeight x y),
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨y, ?_, rfl⟩)), hu⟩
      exact List.mem_filter.mpr ⟨s.mem_labels y, by simp [hy]⟩

theorem Setup.xPatch_in_actualFixedRegion (s : CapAssembly.Setup frame)
    (x : V) (hx : (frame.rectangle x).normal = .x) (p : HostPatch s.h)
    (hp : p ∈ s.xPatches x hx) :
    (p.profile s.hpos s.hsmall).carrier ⊆ s.xActualFixedRegion x hx := by
  classical
  simp only [CapAssembly.Setup.xPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · intro u hu
    left
    refine ⟨s.key, s.key_normal, ?_⟩
    exact rootPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hu
  · obtain ⟨z, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xCapChoice at hchoice
    split at hchoice
    · rename_i hz
      have heq := Option.some.inj hchoice
      subst p
      intro u hu
      exact Or.inl ⟨z, hz.2.1, capPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hu⟩
    · simp at hchoice
  · obtain ⟨y, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xXYChoice at hchoice
    split at hchoice
    · rename_i hy
      have heq := Option.some.inj hchoice
      subst p
      intro u hu
      exact Or.inr ⟨y, hy.2, xyXPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hu⟩
    · simp at hchoice

theorem Setup.xActualFixedRegions_disjoint (s : Setup frame)
    (x w : V) (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x) (hne : x ≠ w) :
    Disjoint (s.xActualFixedRegion x hx) (s.xActualFixedRegion w hw) :=
  (s.xFixedRegions_disjoint x w hx hw hne).mono
    (s.xActualFixedRegion_subset x hx) (s.xActualFixedRegion_subset w hw)

theorem Setup.xPlate_not_touching_actual (s : CapAssembly.Setup frame)
    (x w : V) (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x) (hne : x ≠ w)
    (ra rb : Profile)
    (ga : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ ra.carrier)
    (gb : ∀ p ∈ s.xPatches w hw, p.gate.closed ⊆ rb.carrier)
    (hrr : Disjoint ra.carrier rb.carrier)
    (har : Disjoint ra.carrier (s.xActualFixedRegion w hw))
    (hbr : Disjoint rb.carrier (s.xActualFixedRegion x hx)) :
    ¬ Touching (s.xPlate x hx ra ga) (s.xPlate w hw rb gb) := by
  have hprofiles := fullHostProfiles_disjoint s.hpos s.hsmall ra rb
    (s.xPatches x hx) (s.xPatches w hw) ga gb hrr
    (fun p hp => har.mono Set.Subset.rfl (s.xPatch_in_actualFixedRegion w hw p hp))
    (fun p hp => hbr.symm.mono (s.xPatch_in_actualFixedRegion x hx p hp) Set.Subset.rfl)
    (fun p hp q hq => s.xPatches_disjoint x w hx hw hne p q hp hq)
  rintro ⟨u, hu, hv⟩
  have hpu := ((GlueGeom.mem_solid_iff (s.xPlate x hx ra ga) u).mp hu).2.2
  have hpv := ((GlueGeom.mem_solid_iff (s.xPlate w hw rb gb) u).mp hv).2.2
  exact Set.disjoint_left.mp hprofiles hpu hpv

structure ActualRouteSeparation (s : Setup frame) (routes : HostRoutes s) : Prop where
  x_disjoint : ∀ x w (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x), x ≠ w →
      Disjoint (routes.xRoute x hx).carrier (routes.xRoute w hw).carrier
  y_disjoint : ∀ y w (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y), y ≠ w →
      Disjoint (routes.yRoute y hy).carrier (routes.yRoute w hw).carrier
  x_foreign : ∀ x w (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x), x ≠ w →
      Disjoint (routes.xRoute x hx).carrier (s.xActualFixedRegion w hw)
  y_foreign : ∀ y w (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y), y ≠ w →
      Disjoint (routes.yRoute y hy).carrier (s.yFixedRegion w hw)
  y_left : ∀ y (hy : (frame.rectangle y).normal = .y),
    ∀ u ∈ (routes.yRoute y hy).carrier, u 0 ≤ s.axisMin .x-1


/-- The older stronger route separation implies the filtered condition. -/
theorem RouteSeparation.toActual {s : Setup frame} {routes : HostRoutes s}
    (hr : RouteSeparation s routes) : ActualRouteSeparation s routes where
  x_disjoint := hr.x_disjoint
  y_disjoint := hr.y_disjoint
  x_foreign x w hx hw hne :=
    (hr.x_foreign x w hx hw hne).mono Set.Subset.rfl (s.xActualFixedRegion_subset w hw)
  y_foreign := hr.y_foreign
  y_left := hr.y_left

theorem Setup.xz_not_touching_actual (s : Setup frame) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hne : ¬ frame.graph.Adj z x) (route : Profile)
    (gates : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ v (hv : (frame.rectangle v).normal = .x), x ≠ v →
      Disjoint route.carrier (s.xActualFixedRegion v hv)) :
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
  have hforeign : Axis.x.project u ∈ s.xActualFixedRegion v hv := Or.inl ⟨z, hz, hbuf⟩
  have hparts := fullHostProfile_mem_route_or_set s.hpos s.hsmall route
    (s.xPatches x hx) gates (s.xActualFixedRegion x hx)
    (fun p hp => s.xPatch_in_actualFixedRegion x hx p hp) hh.2.2
  rcases hparts with hrt | hfixed
  · exact Set.disjoint_left.mp (hroute v hv hxv) hrt hforeign
  · exact Set.disjoint_left.mp (s.xActualFixedRegions_disjoint x v hx hv hxv) hfixed hforeign

theorem Setup.xy_not_touching_actual (s : Setup frame) (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (hne : ¬ frame.graph.Adj x y) (rx ry : Profile)
    (gx : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ rx.carrier)
    (gy : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ry.carrier)
    (hxr : ∀ v (hv : (frame.rectangle v).normal = .x), x ≠ v →
      Disjoint rx.carrier (s.xActualFixedRegion v hv))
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
  have hforeign : Axis.x.project u ∈ s.xActualFixedRegion v hv := Or.inr ⟨y, hy, hbuf⟩
  have hparts := fullHostProfile_mem_route_or_set s.hpos s.hsmall rx
    (s.xPatches x hx) gx (s.xActualFixedRegion x hx)
    (fun p hp => s.xPatch_in_actualFixedRegion x hx p hp) hxp.2.2
  rcases hparts with hrt | hfixed
  · exact Set.disjoint_left.mp (hxr v hv hxv) hrt hforeign
  · exact Set.disjoint_left.mp (s.xActualFixedRegions_disjoint x v hx hv hxv) hfixed hforeign

theorem Setup.referencePlate_nonedge_actual (s : Setup frame) (routes : HostRoutes s)
    (hr : ActualRouteSeparation s routes) (u v : V) (hne : u ≠ v)
    (ha : ¬ frame.graph.Adj u v) :
    ¬ Touching (s.referencePlate routes u) (s.referencePlate routes v) := by
  have har : ¬ frame.graph.Adj v u := fun h => ha h.symm
  cases hu : (frame.rectangle u).normal <;> cases hv : (frame.rectangle v).normal
  · rw [s.referencePlate_x routes u hu, s.referencePlate_x routes v hv]
    exact s.xPlate_not_touching_actual u v hu hv hne _ _ _ _
      (hr.x_disjoint u v hu hv hne) (hr.x_foreign u v hu hv hne)
      (hr.x_foreign v u hv hu hne.symm)
  · rw [s.referencePlate_x routes u hu, s.referencePlate_y routes v hv]
    exact s.xy_not_touching_actual u v hu hv ha _ _ _ _
      (fun w hw hne => hr.x_foreign u w hu hw hne) (hr.y_left v hv)
  · rw [s.referencePlate_x routes u hu, s.referencePlate_z routes v hv]
    intro ht
    exact s.xz_not_touching_actual v u hv hu har _ _
      (fun w hw hne => hr.x_foreign u w hu hw hne) (touching_symm.mp ht)
  · rw [s.referencePlate_y routes u hu, s.referencePlate_x routes v hv]
    intro ht
    exact s.xy_not_touching_actual v u hv hu har _ _ _ _
      (fun w hw hne => hr.x_foreign v w hv hw hne) (hr.y_left u hu) (touching_symm.mp ht)
  · rw [s.referencePlate_y routes u hu, s.referencePlate_y routes v hv]
    exact s.yPlate_not_touching u v hu hv hne _ _ _ _
      (hr.y_disjoint u v hu hv hne) (hr.y_foreign u v hu hv hne)
      (hr.y_foreign v u hv hu hne.symm)
  · rw [s.referencePlate_y routes u hu, s.referencePlate_z routes v hv]
    intro ht
    exact s.yz_not_touching v u hv hu har _ _
      (fun w hw hne => hr.y_foreign u w hu hw hne) (touching_symm.mp ht)
  · rw [s.referencePlate_z routes u hu, s.referencePlate_x routes v hv]
    exact s.xz_not_touching_actual u v hu hv ha _ _
      (fun w hw hne => hr.x_foreign v w hv hw hne)
  · rw [s.referencePlate_z routes u hu, s.referencePlate_y routes v hv]
    exact s.yz_not_touching u v hu hv ha _ _
      (fun w hw hne => hr.y_foreign v w hv hw hne)
  · rw [s.referencePlate_z routes u hu, s.referencePlate_z routes v hv]
    exact s.caps_not_touching hne

private theorem actual_touching_of_face {p q : Plate} (h : FaceContact p q) : Touching p q := by
  obtain ⟨a, f, hf⟩ := h
  have hlo : f.box.lo ∈ f.box.closed := fun i => ⟨le_rfl, f.box.ordered i⟩
  exact ⟨f.box.lo, (hf hlo).1, (hf hlo).2⟩

theorem Setup.referencePlate_contact_iff_actual (s : Setup frame) (routes : HostRoutes s)
    (hr : ActualRouteSeparation s routes) (u v : V) (hne : u ≠ v) :
    frame.graph.Adj u v ↔ FaceContact (s.referencePlate routes u) (s.referencePlate routes v) := by
  constructor
  · exact s.referencePlate_face_of_adj routes u v
  · intro hf
    by_contra ha
    exact s.referencePlate_nonedge_actual routes hr u v hne ha (actual_touching_of_face hf)

theorem Setup.finalPlate_nonedge_actual (s : Setup frame) (routes : HostRoutes s)
    (hr : ActualRouteSeparation s routes) (u v : V) (hne : u ≠ v)
    (ha : ¬ frame.graph.Adj u v) :
    ¬ Touching (s.finalPlate routes u) (s.finalPlate routes v) := by
  intro ht
  exact s.referencePlate_nonedge_actual routes hr u v hne ha
    ((s.finalPlate_touching_iff routes u v).mp ht)

theorem Setup.finalPlate_contact_iff_actual (s : Setup frame) (routes : HostRoutes s)
    (hr : ActualRouteSeparation s routes) (u v : V) (hne : u ≠ v) :
    frame.graph.Adj u v ↔ FaceContact (s.finalPlate routes u) (s.finalPlate routes v) :=
  (s.referencePlate_contact_iff_actual routes hr u v hne).trans
    (s.finalPlate_faceContact_iff routes u v).symm

#print axioms Setup.xActualWindowRectangles_set
#print axioms Setup.xPatch_in_actualFixedRegion
#print axioms RouteSeparation.toActual
#print axioms Setup.xPlate_not_touching_actual
#print axioms Setup.xz_not_touching_actual
#print axioms Setup.xy_not_touching_actual
#print axioms Setup.finalPlate_nonedge_actual
#print axioms Setup.finalPlate_contact_iff_actual

end
end CapAssembly
end BlockGeom
end Conj1

