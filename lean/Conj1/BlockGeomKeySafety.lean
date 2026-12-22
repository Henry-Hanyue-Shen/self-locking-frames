import Mathlib
import Conj1.GadgetsCore
import Conj1.BlockGeomHostDisjoint
import Conj1.GlueGeomMaterial

/-!
# Initial safety of the complete original key against actual X/Y hosts

The route has an explicit upper height bound inside each real key-neighbor
window. All retained fixed patches are checked from their literal lists.
Only zero displacement is proved here; no mask or final key property is assumed.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

private theorem keySafety_forall_axis (P : Axis → Prop) :
    (∀ a, P a) ↔ P .x ∧ P .y ∧ P .z := by
  constructor
  · intro h; exact ⟨h .x, h .y, h .z⟩
  · rintro ⟨hx, hy, hz⟩ a; cases a <;> assumption

private theorem keySafety_forall_fin (P : Fin 2 → Prop) :
    (∀ j, P j) ↔ P 0 ∧ P 1 := by
  constructor
  · intro h; exact ⟨h 0, h 1⟩
  · rintro ⟨h0, h1⟩ j; fin_cases j <;> assumption

theorem keySafety_mem_extrude_open (r : Rect) (a : Axis) (s h : ℝ)
    (hh : 0 ≤ h) (u : Point) :
    u ∈ (r.extrude a s h hh).openSet ↔
      s-h < u a ∧ u a < s+h ∧
      ∀ j, r.lo j < a.project u j ∧ a.project u j < r.hi j := by
  cases a <;>
    simp only [Box.openSet, Rect.extrude, Set.mem_setOf_eq, Axis.project,
      keySafety_forall_axis, keySafety_forall_fin, Axis.tangent] <;> simp <;> tauto

theorem keySafety_rect_closed {r : Rect} {u : PlanePoint}
    (hu : ∀ j, r.lo j < u j ∧ u j < r.hi j) : u ∈ r.closed :=
  fun j => ⟨(hu j).1.le, (hu j).2.le⟩

/-- Complete local key-X port versus the complete root receiver.
The arm/rails are outside the host slab; the bar lies in the slot opening;
the receiver bottom, stem, and pad are below the cap's open slab. -/
theorem keyX_root_initial_clear (d : Caps.Data) (port : Caps.XPort d) (c : ℝ)
    {r : Rect} (hr : r ∈ Caps.keyX d port) (i : Fin 5) {u : Point}
    (hc : u ∈ (r.extrude .z c d.h d.hpos.le).openSet)
    (hq : u ∈ ((keyHostRect port.eta c d.h d.hpos d.hsmall i).extrude
      .x port.a d.h d.hpos.le).openSet) : False := by
  obtain ⟨cx0, cx1⟩ := hc .x
  obtain ⟨cy0, cy1⟩ := hc .y
  obtain ⟨cz0, cz1⟩ := hc .z
  obtain ⟨qx0, qx1⟩ := hq .x
  obtain ⟨qy0, qy1⟩ := hq .y
  obtain ⟨qz0, qz1⟩ := hq .z
  simp only [Caps.keyX, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [Caps.keyXArm, Caps.keyXBar, Caps.keyXLeft, Caps.keyXRight,
      keyHostRect, keyHostCoordinates, rectangle, Rect.extrude, Axis.tangent]
      at cx0 cx1 cy0 cy1 cz0 cz1 qx0 qx1 qy0 qy1 qz0 qz1 <;>
    linarith [d.hpos, d.hsmall]

/-- Complete local key-Y port versus the complete root receiver.
The arm/rails are outside the host slab; the bar lies in the slot opening;
the receiver bottom, stem, and pad are below the cap's open slab. -/
theorem keyY_root_initial_clear (d : Caps.Data) (port : Caps.YPort d) (c : ℝ)
    {r : Rect} (hr : r ∈ Caps.keyY d port) (i : Fin 5) {u : Point}
    (hc : u ∈ (r.extrude .z c d.h d.hpos.le).openSet)
    (hq : u ∈ ((keyHostRect port.xi c d.h d.hpos d.hsmall i).extrude
      .y port.b d.h d.hpos.le).openSet) : False := by
  obtain ⟨cx0, cx1⟩ := hc .x
  obtain ⟨cy0, cy1⟩ := hc .y
  obtain ⟨cz0, cz1⟩ := hc .z
  obtain ⟨qx0, qx1⟩ := hq .x
  obtain ⟨qy0, qy1⟩ := hq .y
  obtain ⟨qz0, qz1⟩ := hq .z
  simp only [Caps.keyY, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    norm_num [Caps.keyYArm, Caps.keyYBar, Caps.keyYLow, Caps.keyYHigh,
      keyHostRect, keyHostCoordinates, rectangle, Rect.extrude, Axis.tangent]
      at cx0 cx1 cy0 cy1 cz0 cz1 qx0 qx1 qy0 qy1 qz0 qz1 <;>
    linarith [d.hpos, d.hsmall]

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- The stored key rectangle itself, not only its footprint, comes from a
real X neighbor if it enters an X slab. -/
theorem CapAssembly.Setup.key_rect_x_source (s : CapAssembly.Setup frame)
    {r : Rect} (hr : r ∈ (s.profile s.key).rectangles) {u : PlanePoint}
    (hu : u ∈ r.closed) (ha : s.axisMin .x-s.h ≤ u 0) :
    ∃ v, ∃ hv : (frame.rectangle v).normal = .x,
      frame.graph.Adj s.key v ∧ r ∈ Caps.keyX (s.data s.key) (s.xPort s.key v hv) := by
  rw [s.profile_rectangles, if_pos rfl] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have hb : u 0 ≤ (s.data s.key).rx := (hu 0).2
    linarith [s.core_before_x s.key]
  · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
    rcases s.keyPort_source p hp with
      ⟨v, hv, hkv, rfl⟩ | ⟨v, hv, hkv, rfl⟩
    · exact ⟨v, hv, hkv, hr⟩
    · have hb := Caps.keyY_column_window (s.data s.key) (s.yPort s.key v hv) hr
      have huj := (hu 0).2.trans hb.2
      have hf := (s.yPort s.key v hv).column_high
      linarith [s.core_before_x s.key]

/-- The stored key rectangle itself, not only its footprint, comes from a
real Y neighbor if it enters an Y slab. -/
theorem CapAssembly.Setup.key_rect_y_source (s : CapAssembly.Setup frame)
    {r : Rect} (hr : r ∈ (s.profile s.key).rectangles) {u : PlanePoint}
    (hu : u ∈ r.closed) (ha : s.axisMin .y-s.h ≤ u 1) :
    ∃ v, ∃ hv : (frame.rectangle v).normal = .y,
      frame.graph.Adj s.key v ∧ r ∈ Caps.keyY (s.data s.key) (s.yPort s.key v hv) := by
  rw [s.profile_rectangles, if_pos rfl] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have hb : u 1 ≤ (s.data s.key).ry := (hu 1).2
    linarith [s.core_before_y s.key]
  · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
    rcases s.keyPort_source p hp with
      ⟨v, hv, hkv, rfl⟩ | ⟨v, hv, hkv, rfl⟩
    · have hb := Caps.keyX_row_window (s.data s.key) (s.xPort s.key v hv) hr
      have huj := (hu 1).2.trans hb.2
      have hf := (s.xPort s.key v hv).row_high
      linarith [s.core_before_y s.key]
    · exact ⟨v, hv, hkv, hr⟩

/-- All fixed patches of the matching X host are safe initially, including
its root receiver, every ordinary receiver, and the complete XY material. -/
theorem CapAssembly.Setup.keyX_own_patch_clear (s : CapAssembly.Setup frame)
    (v : V) (hv : (frame.rectangle v).normal = .x)
    (hkv : frame.graph.Adj s.key v)
    {r : Rect} (hr : r ∈ Caps.keyX (s.data s.key) (s.xPort s.key v hv))
    (p : HostPatch s.h) (hp : p ∈ s.xPatches v hv)
    {t : Rect} (ht : t ∈ (p.profile s.hpos s.hsmall).rectangles) {u : Point}
    (hc : u ∈ (r.extrude .z (frame.rectangle s.key).support s.h s.hpos.le).openSet)
    (hq : u ∈ (t.extrude .x (frame.rectangle v).support s.h s.hpos.le).openSet) :
    False := by
  classical
  have hk := (keySafety_mem_extrude_open r .z _ _ _ u).mp hc
  have hh := (keySafety_mem_extrude_open t .x _ _ _ u).mp hq
  have hrow := Caps.keyX_row_window (s.data s.key) (s.xPort s.key v hv) hr
  have hproj : Axis.x.project u ∈ (p.profile s.hpos s.hsmall).carrier :=
    ⟨t, ht, keySafety_rect_closed hh.2.2⟩
  have hbuf : Axis.x.project u ∈
      (privateBuffer (s.xPort s.key v hv).eta (frame.rectangle s.key).support).closed := by
    apply privateBuffer_mem_of_unit_bounds
    · exact hrow.1.trans (hk.2.2 1).1.le
    · exact (hk.2.2 1).2.le.trans hrow.2
    · change (frame.rectangle s.key).support-1 ≤ u .z
      linarith [hk.1, s.hsmall]
    · change u .z ≤ (frame.rectangle s.key).support+1
      linarith [hk.2.1, s.hsmall]
  simp only [CapAssembly.Setup.xPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · have ht' : t ∈ (keyHostProfile (s.xPort s.key v hv).eta
        (frame.rectangle s.key).support s.h s.hpos s.hsmall).rectangles := by
      simpa [CapAssembly.Setup.xRootPatch, hkv, HostPatch.profile] using ht
    rw [keyHostProfile_rectangles] at ht'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht'
    exact keyX_root_initial_clear (s.data s.key) (s.xPort s.key v hv)
      (frame.rectangle s.key).support hr i hc hq
  · obtain ⟨z, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xCapChoice at hchoice
    split at hchoice
    · rename_i hz
      have heq := Option.some.inj hchoice
      subst p
      have hcap := capPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hproj
      exact Set.disjoint_left.mp
        (privateBuffers_disjoint_of_separated
          (s.xRows_separated z s.key v v hv hv (Or.inl hz.2.2))) hcap hbuf
    · simp at hchoice
  · obtain ⟨y, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.xXYChoice at hchoice
    split at hchoice
    · have heq := Option.some.inj hchoice
      subst p
      have hxy := xyXPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hproj
      rw [s.xyHeight_eq_pairHeight v y] at hxy
      exact Set.disjoint_left.mp
        (xyPairBuffer_capBuffer_disjoint (s.axisMin .z) (frame.rectangle y).support
          (s.xPort s.key v hv).eta (frame.rectangle s.key).support
          (s.index v) (s.index y) (s.min_le_support .z s.key s.key_normal)) hxy hbuf
    · simp at hchoice

/-- All fixed patches of the matching Y host are safe initially, including
its root receiver, every ordinary receiver, and the complete XY material. -/
theorem CapAssembly.Setup.keyY_own_patch_clear (s : CapAssembly.Setup frame)
    (v : V) (hv : (frame.rectangle v).normal = .y)
    (hkv : frame.graph.Adj s.key v)
    {r : Rect} (hr : r ∈ Caps.keyY (s.data s.key) (s.yPort s.key v hv))
    (p : HostPatch s.h) (hp : p ∈ s.yPatches v hv)
    {t : Rect} (ht : t ∈ (p.profile s.hpos s.hsmall).rectangles) {u : Point}
    (hc : u ∈ (r.extrude .z (frame.rectangle s.key).support s.h s.hpos.le).openSet)
    (hq : u ∈ (t.extrude .y (frame.rectangle v).support s.h s.hpos.le).openSet) :
    False := by
  classical
  have hk := (keySafety_mem_extrude_open r .z _ _ _ u).mp hc
  have hh := (keySafety_mem_extrude_open t .y _ _ _ u).mp hq
  have hrow := Caps.keyY_column_window (s.data s.key) (s.yPort s.key v hv) hr
  have hproj : Axis.y.project u ∈ (p.profile s.hpos s.hsmall).carrier :=
    ⟨t, ht, keySafety_rect_closed hh.2.2⟩
  have hbuf : Axis.y.project u ∈
      (privateBuffer (s.yPort s.key v hv).xi (frame.rectangle s.key).support).closed := by
    apply privateBuffer_mem_of_unit_bounds
    · exact hrow.1.trans (hk.2.2 0).1.le
    · exact (hk.2.2 0).2.le.trans hrow.2
    · change (frame.rectangle s.key).support-1 ≤ u .z
      linarith [hk.1, s.hsmall]
    · change u .z ≤ (frame.rectangle s.key).support+1
      linarith [hk.2.1, s.hsmall]
  simp only [CapAssembly.Setup.yPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · have ht' : t ∈ (keyHostProfile (s.yPort s.key v hv).xi
        (frame.rectangle s.key).support s.h s.hpos s.hsmall).rectangles := by
      simpa [CapAssembly.Setup.yRootPatch, hkv, HostPatch.profile] using ht
    rw [keyHostProfile_rectangles] at ht'
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht'
    exact keyY_root_initial_clear (s.data s.key) (s.yPort s.key v hv)
      (frame.rectangle s.key).support hr i hc hq
  · obtain ⟨z, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.yCapChoice at hchoice
    split at hchoice
    · rename_i hz
      have heq := Option.some.inj hchoice
      subst p
      have hcap := capPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hproj
      exact Set.disjoint_left.mp
        (privateBuffers_disjoint_of_separated
          (s.yColumns_separated z s.key v v hv hv (Or.inl hz.2.2))) hcap hbuf
    · simp at hchoice
  · unfold CapAssembly.Setup.yMacroPatches at hp
    split at hp
    · simp at hp
    · have heq := List.mem_singleton.mp hp
      subst p
      exact Set.disjoint_left.mp
        (s.yMacroRegion_capBuffer_disjoint v s.key s.key_normal (s.yPort s.key v hv).xi)
        (s.yMacro_in_region v hproj) hbuf

/-- Initial non-collision of the actual original key with the complete X
host. Inside each real key window only the route's explicit height is bounded;
every retained fixed patch is checked by the preceding material lemmas. -/
theorem CapAssembly.Setup.key_x_initial_noCollision (s : CapAssembly.Setup frame)
    (v : V) (hv : (frame.rectangle v).normal = .x) (route : Profile)
    (gates : ∀ p ∈ s.xPatches v hv, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ w (hw : (frame.rectangle w).normal = .x), frame.graph.Adj s.key w →
      ∀ q ∈ route.carrier, (s.xPort s.key w hw).eta-1 ≤ q 0 →
        q 0 ≤ (s.xPort s.key w hw).eta+1 →
        q 1 ≤ (frame.rectangle s.key).support-1/2) :
    ¬ Collision (s.plate s.key) (s.xPlate v hv route gates) 0 := by
  rintro ⟨b, hb, c, hc, u, hub, huc⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  have huk : u ∈ (r.extrude .z (frame.rectangle s.key).support s.h s.hpos.le).openSet := by
    simpa using hub
  have hkh := (keySafety_mem_extrude_open r .z _ _ _ u).mp huk
  have huh : u ∈ (t.extrude .x (frame.rectangle v).support s.h s.hpos.le).openSet := huc
  have hhh := (keySafety_mem_extrude_open t .x _ _ _ u).mp huh
  have hentry : s.axisMin .x-s.h ≤ (Axis.z.project u) 0 := by
    change s.axisMin .x-s.h ≤ u .x
    linarith [s.min_le_support .x v hv, hhh.1]
  obtain ⟨w, hw, hkw, hrw⟩ :=
    s.key_rect_x_source hr (keySafety_rect_closed hkh.2.2) hentry
  have hrow := Caps.keyX_row_window (s.data s.key) (s.xPort s.key w hw) hrw
  have hlo : (s.xPort s.key w hw).eta-1 ≤ (Axis.x.project u) 0 :=
    hrow.1.trans (hkh.2.2 1).1.le
  have hhi : (Axis.x.project u) 0 ≤ (s.xPort s.key w hw).eta+1 :=
    (hkh.2.2 1).2.le.trans hrow.2
  change t ∈ (fullHostProfile s.hpos s.hsmall route (s.xPatches v hv) gates).rectangles at ht
  rcases (fullHostProfile_mem_rectangles s.hpos s.hsmall route
    (s.xPatches v hv) gates t).mp ht with ht | ht
  · have hb := hroute w hw hkw (Axis.x.project u)
      ⟨t, ht, keySafety_rect_closed hhh.2.2⟩ hlo hhi
    change u .z ≤ (frame.rectangle s.key).support-1/2 at hb
    linarith [hkh.1, s.hsmall]
  · obtain ⟨p, hp, ht⟩ := ht
    by_cases hsame : v = w
    · subst w
      exact s.keyX_own_patch_clear v hv hkw hrw p hp ht huk huh
    · have hbuf : Axis.x.project u ∈
          (privateBuffer (s.xPort s.key w hw).eta (frame.rectangle s.key).support).closed := by
        apply privateBuffer_mem_of_unit_bounds hlo hhi
        · change (frame.rectangle s.key).support-1 ≤ u .z
          linarith [hkh.1, s.hsmall]
        · change u .z ≤ (frame.rectangle s.key).support+1
          linarith [hkh.2.1, s.hsmall]
      exact Set.disjoint_left.mp
        (s.xPatch_disjoint_foreign_buffer v w hv hw hsame s.key s.key_normal p hp)
        ⟨t, ht, keySafety_rect_closed hhh.2.2⟩ hbuf

/-- Initial non-collision of the actual original key with the complete Y
host. Inside each real key window only the route's explicit height is bounded;
every retained fixed patch is checked by the preceding material lemmas. -/
theorem CapAssembly.Setup.key_y_initial_noCollision (s : CapAssembly.Setup frame)
    (v : V) (hv : (frame.rectangle v).normal = .y) (route : Profile)
    (gates : ∀ p ∈ s.yPatches v hv, p.gate.closed ⊆ route.carrier)
    (hroute : ∀ w (hw : (frame.rectangle w).normal = .y), frame.graph.Adj s.key w →
      ∀ q ∈ route.carrier, (s.yPort s.key w hw).xi-1 ≤ q 0 →
        q 0 ≤ (s.yPort s.key w hw).xi+1 →
        q 1 ≤ (frame.rectangle s.key).support-1/2) :
    ¬ Collision (s.plate s.key) (s.yPlate v hv route gates) 0 := by
  rintro ⟨b, hb, c, hc, u, hub, huc⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
  have huk : u ∈ (r.extrude .z (frame.rectangle s.key).support s.h s.hpos.le).openSet := by
    simpa using hub
  have hkh := (keySafety_mem_extrude_open r .z _ _ _ u).mp huk
  have huh : u ∈ (t.extrude .y (frame.rectangle v).support s.h s.hpos.le).openSet := huc
  have hhh := (keySafety_mem_extrude_open t .y _ _ _ u).mp huh
  have hentry : s.axisMin .y-s.h ≤ (Axis.z.project u) 1 := by
    change s.axisMin .y-s.h ≤ u .y
    linarith [s.min_le_support .y v hv, hhh.1]
  obtain ⟨w, hw, hkw, hrw⟩ :=
    s.key_rect_y_source hr (keySafety_rect_closed hkh.2.2) hentry
  have hrow := Caps.keyY_column_window (s.data s.key) (s.yPort s.key w hw) hrw
  have hlo : (s.yPort s.key w hw).xi-1 ≤ (Axis.y.project u) 0 :=
    hrow.1.trans (hkh.2.2 0).1.le
  have hhi : (Axis.y.project u) 0 ≤ (s.yPort s.key w hw).xi+1 :=
    (hkh.2.2 0).2.le.trans hrow.2
  change t ∈ (fullHostProfile s.hpos s.hsmall route (s.yPatches v hv) gates).rectangles at ht
  rcases (fullHostProfile_mem_rectangles s.hpos s.hsmall route
    (s.yPatches v hv) gates t).mp ht with ht | ht
  · have hb := hroute w hw hkw (Axis.y.project u)
      ⟨t, ht, keySafety_rect_closed hhh.2.2⟩ hlo hhi
    change u .z ≤ (frame.rectangle s.key).support-1/2 at hb
    linarith [hkh.1, s.hsmall]
  · obtain ⟨p, hp, ht⟩ := ht
    by_cases hsame : v = w
    · subst w
      exact s.keyY_own_patch_clear v hv hkw hrw p hp ht huk huh
    · have hbuf : Axis.y.project u ∈
          (privateBuffer (s.yPort s.key w hw).xi (frame.rectangle s.key).support).closed := by
        apply privateBuffer_mem_of_unit_bounds hlo hhi
        · change (frame.rectangle s.key).support-1 ≤ u .z
          linarith [hkh.1, s.hsmall]
        · change u .z ≤ (frame.rectangle s.key).support+1
          linarith [hkh.2.1, s.hsmall]
      exact Set.disjoint_left.mp
        (s.yPatch_disjoint_foreign_buffer v w hv hw hsame s.key s.key_normal p hp)
        ⟨t, ht, keySafety_rect_closed hhh.2.2⟩ hbuf

#print axioms keyX_root_initial_clear
#print axioms keyY_root_initial_clear
#print axioms CapAssembly.Setup.key_rect_x_source
#print axioms CapAssembly.Setup.key_rect_y_source
#print axioms CapAssembly.Setup.key_x_initial_noCollision
#print axioms CapAssembly.Setup.key_y_initial_noCollision

end
end BlockGeom
end Conj1
