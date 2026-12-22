import Mathlib
import Conj1.BlockGeomHosts
import Conj1.BlockGeomWindows
import Conj1.GlueGeomMaterial

/-!
# Strict separation of complete parallel hosts

Every fixed patch is checked against its actual private buffer. Distinct host
labels give disjoint fixed regions even when original supports coincide.
Only exclusion properties of the separately constructed routes are premises.
-/

namespace Conj1
namespace BlockGeom

noncomputable section

theorem privateBuffer_mem_of_unit_bounds {r c : ℝ} {u : PlanePoint}
    (h0 : r-1 ≤ u 0) (h1 : u 0 ≤ r+1) (h2 : c-1 ≤ u 1) (h3 : u 1 ≤ c+1) :
    u ∈ (privateBuffer r c).closed := by
  rw [privateBuffer, mem_rectangle]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem rootPatch_in_privateBuffer {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (present : Bool) (r c : ℝ) :
    (HostPatch.profile hh hs (.root present r c)).carrier ⊆ (privateBuffer r c).closed := by
  cases present
  · intro u hu
    change u ∈ (missingKeyProfile r c).carrier at hu
    rw [missingKeyProfile, GlueGeom.rectangleProfile_carrier] at hu
    have h0 := hu 0
    have h1 := hu 1
    dsimp [missingKeyPad, rectangle] at h0 h1
    apply privateBuffer_mem_of_unit_bounds <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · rintro u ⟨a, ha, hua⟩
    change a ∈ (keyHostProfile r c h hh hs).rectangles at ha
    rw [keyHostProfile_rectangles] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨h0, h1, h2, h3⟩ := keyHostRect_bounds r c h hh hs i
    apply privateBuffer_mem_of_unit_bounds <;>
      linarith [(hua 0).1, (hua 0).2, (hua 1).1, (hua 1).2]

theorem capPatch_in_privateBuffer {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (k : OrdinaryHostKind) (r c : ℝ) :
    (HostPatch.profile hh hs (.cap k r c)).carrier ⊆ (privateBuffer r c).closed := by
  intro u hu
  obtain ⟨h0, h1, h2, h3⟩ := ordinaryHostProfile_in_box k r c h hh hs hu
  exact privateBuffer_mem_of_unit_bounds h0 h1 h2 h3

theorem xyXPatch_in_privateBuffer {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (first : Bool) (b z : ℝ) :
    (HostPatch.profile hh hs (.xyX first b z)).carrier ⊆ (privateBuffer b z).closed := by
  cases first
  · exact capPatch_in_privateBuffer hh hs .zBeforeX b z
  · rintro u ⟨a, ha, hua⟩
    change a ∈ (xyXSenderProfile b z h hh hs).rectangles at ha
    rw [xyXSenderProfile_rectangles] at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨h0, h1, h2, h3⟩ := xyXSenderRect_bounds b z h hh hs i
    apply privateBuffer_mem_of_unit_bounds <;>
      linarith [(hua 0).1, (hua 0).2, (hua 1).1, (hua 1).2]

/-- Four actual material cases; no conclusion about fixed patches is assumed
when this is applied below to the graph-selected host lists. -/
theorem fullHostProfiles_disjoint {h : ℝ} (hh : 0 < h) (hs : h < 1/1000)
    (ra rb : Profile) (pa pb : List (HostPatch h))
    (ga : ∀ p ∈ pa, p.gate.closed ⊆ ra.carrier)
    (gb : ∀ p ∈ pb, p.gate.closed ⊆ rb.carrier)
    (hrr : Disjoint ra.carrier rb.carrier)
    (hrp : ∀ p ∈ pb, Disjoint ra.carrier (p.profile hh hs).carrier)
    (hpr : ∀ p ∈ pa, Disjoint (p.profile hh hs).carrier rb.carrier)
    (hpp : ∀ p ∈ pa, ∀ q ∈ pb,
      Disjoint (p.profile hh hs).carrier (q.profile hh hs).carrier) :
    Disjoint (fullHostProfile hh hs ra pa ga).carrier
      (fullHostProfile hh hs rb pb gb).carrier := by
  apply Set.disjoint_left.mpr
  rintro u ⟨r, hr, hur⟩ ⟨s, hs', hus⟩
  rcases (fullHostProfile_mem_rectangles hh hs ra pa ga r).mp hr with hr | hr
  · rcases (fullHostProfile_mem_rectangles hh hs rb pb gb s).mp hs' with hs' | hs'
    · exact Set.disjoint_left.mp hrr ⟨r, hr, hur⟩ ⟨s, hs', hus⟩
    · obtain ⟨q, hq, hs'⟩ := hs'
      exact Set.disjoint_left.mp (hrp q hq) ⟨r, hr, hur⟩ ⟨s, hs', hus⟩
  · obtain ⟨p, hp, hr⟩ := hr
    rcases (fullHostProfile_mem_rectangles hh hs rb pb gb s).mp hs' with hs' | hs'
    · exact Set.disjoint_left.mp (hpr p hp) ⟨r, hr, hur⟩ ⟨s, hs', hus⟩
    · obtain ⟨q, hq, hs'⟩ := hs'
      exact Set.disjoint_left.mp (hpp p hp q hq) ⟨r, hr, hur⟩ ⟨s, hs', hus⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem CapAssembly.Setup.xyHeight_eq_pairHeight (s : CapAssembly.Setup frame) (x y : V) :
    s.xyHeight x y = xyPairHeight (s.axisMin .z) (s.index x) (s.index y) := by
  simp [CapAssembly.Setup.xyHeight, xyPairHeight, Nat.cast_add]

/-- Explicit union of all possible cap/root windows and all private XY windows
for one X label. Unused windows are merely exclusions, never material. -/
def CapAssembly.Setup.xFixedRegion (s : CapAssembly.Setup frame) (x : V)
    (hx : (frame.rectangle x).normal = .x) : Set PlanePoint :=
  {u | (∃ z, (frame.rectangle z).normal = .z ∧
    u ∈ (privateBuffer (s.xPort z x hx).eta (frame.rectangle z).support).closed) ∨
    ∃ y, u ∈ (privateBuffer (frame.rectangle y).support (s.xyHeight x y)).closed}

theorem CapAssembly.Setup.xPrivateBuffer_subset_fixedRegion (s : CapAssembly.Setup frame)
    (x : V) (hx : (frame.rectangle x).normal = .x) (z : V)
    (hz : (frame.rectangle z).normal = .z) :
    (privateBuffer (s.xPort z x hx).eta (frame.rectangle z).support).closed ⊆
      s.xFixedRegion x hx := fun _ hu => Or.inl ⟨z, hz, hu⟩

theorem CapAssembly.Setup.xPatch_in_fixedRegion (s : CapAssembly.Setup frame)
    (x : V) (hx : (frame.rectangle x).normal = .x) (p : HostPatch s.h)
    (hp : p ∈ s.xPatches x hx) :
    (p.profile s.hpos s.hsmall).carrier ⊆ s.xFixedRegion x hx := by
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
    · have heq := Option.some.inj hchoice
      subst p
      intro u hu
      exact Or.inr ⟨y, xyXPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hu⟩
    · simp at hchoice

theorem CapAssembly.Setup.xFixedRegions_disjoint (s : CapAssembly.Setup frame)
    (x w : V) (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x) (hne : x ≠ w) :
    Disjoint (s.xFixedRegion x hx) (s.xFixedRegion w hw) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  rcases hu with ⟨z, hz, huz⟩ | ⟨y, huy⟩
  · rcases hv with ⟨z', hz', huz'⟩ | ⟨y', huy'⟩
    · exact Set.disjoint_left.mp
        (privateBuffers_disjoint_of_separated (s.xRows_separated z z' x w hx hw (Or.inr hne))) huz huz'
    · rw [s.xyHeight_eq_pairHeight w y'] at huy'
      exact Set.disjoint_left.mp
        (xyPairBuffer_capBuffer_disjoint (s.axisMin .z) (frame.rectangle y').support
          (s.xPort z x hx).eta (frame.rectangle z).support (s.index w) (s.index y')
          (s.min_le_support .z z hz)) huy' huz
  · rw [s.xyHeight_eq_pairHeight x y] at huy
    rcases hv with ⟨z', hz', huz'⟩ | ⟨y', huy'⟩
    · exact Set.disjoint_left.mp
        (xyPairBuffer_capBuffer_disjoint (s.axisMin .z) (frame.rectangle y).support
          (s.xPort z' w hw).eta (frame.rectangle z').support (s.index x) (s.index y)
          (s.min_le_support .z z' hz')) huy huz'
    · rw [s.xyHeight_eq_pairHeight w y'] at huy'
      have hi : s.index x ≠ s.index w := fun h => hne (s.index.injective h)
      exact Set.disjoint_left.mp
        (xyPairBuffers_disjoint (s.axisMin .z) (frame.rectangle y).support
          (frame.rectangle y').support (s.index x) (s.index y) (s.index w) (s.index y')
          (Or.inl hi)) huy huy'

theorem CapAssembly.Setup.xPatches_disjoint (s : CapAssembly.Setup frame)
    (x w : V) (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x) (hne : x ≠ w)
    (p q : HostPatch s.h) (hp : p ∈ s.xPatches x hx) (hq : q ∈ s.xPatches w hw) :
    Disjoint (p.profile s.hpos s.hsmall).carrier (q.profile s.hpos s.hsmall).carrier :=
  (s.xFixedRegions_disjoint x w hx hw hne).mono
    (s.xPatch_in_fixedRegion x hx p hp) (s.xPatch_in_fixedRegion w hw q hq)

theorem CapAssembly.Setup.xPatch_disjoint_foreign_buffer (s : CapAssembly.Setup frame)
    (x w : V) (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x) (hne : x ≠ w)
    (z : V) (hz : (frame.rectangle z).normal = .z)
    (p : HostPatch s.h) (hp : p ∈ s.xPatches x hx) :
    Disjoint (p.profile s.hpos s.hsmall).carrier
      (privateBuffer (s.xPort z w hw).eta (frame.rectangle z).support).closed :=
  (s.xFixedRegions_disjoint x w hx hw hne).mono
    (s.xPatch_in_fixedRegion x hx p hp) (s.xPrivateBuffer_subset_fixedRegion w hw z hz)

/-- No fixed-patch separation premise remains: only actual route exclusions. -/
theorem CapAssembly.Setup.xPlate_not_touching (s : CapAssembly.Setup frame)
    (x w : V) (hx : (frame.rectangle x).normal = .x)
    (hw : (frame.rectangle w).normal = .x) (hne : x ≠ w)
    (ra rb : Profile)
    (ga : ∀ p ∈ s.xPatches x hx, p.gate.closed ⊆ ra.carrier)
    (gb : ∀ p ∈ s.xPatches w hw, p.gate.closed ⊆ rb.carrier)
    (hrr : Disjoint ra.carrier rb.carrier)
    (har : Disjoint ra.carrier (s.xFixedRegion w hw))
    (hbr : Disjoint rb.carrier (s.xFixedRegion x hx)) :
    ¬ Touching (s.xPlate x hx ra ga) (s.xPlate w hw rb gb) := by
  have hprofiles := fullHostProfiles_disjoint s.hpos s.hsmall ra rb
    (s.xPatches x hx) (s.xPatches w hw) ga gb hrr
    (fun p hp => har.mono Set.Subset.rfl (s.xPatch_in_fixedRegion w hw p hp))
    (fun p hp => hbr.symm.mono (s.xPatch_in_fixedRegion x hx p hp) Set.Subset.rfl)
    (fun p hp q hq => s.xPatches_disjoint x w hx hw hne p q hp hq)
  rintro ⟨u, hu, hv⟩
  have hpu := ((GlueGeom.mem_solid_iff (s.xPlate x hx ra ga) u).mp hu).2.2
  have hpv := ((GlueGeom.mem_solid_iff (s.xPlate w hw rb gb) u).mp hv).2.2
  exact Set.disjoint_left.mp hprofiles hpu hpv

/- -/
def CapAssembly.Setup.yMacroRegion (s : CapAssembly.Setup frame) (y : V) : Set PlanePoint :=
  {u | (s.yBandData y).L-1/10 ≤ u 0 ∧ u 0 ≤ (s.yBandData y).A+2*s.h ∧
    (s.yBandData y).B+7 ≤ u 1 ∧ u 1 ≤ (s.yBandData y).B+10*(Fintype.card V)+2}

def CapAssembly.Setup.yFixedRegion (s : CapAssembly.Setup frame) (y : V)
    (hy : (frame.rectangle y).normal = .y) : Set PlanePoint :=
  {u | (∃ z, (frame.rectangle z).normal = .z ∧
    u ∈ (privateBuffer (s.yPort z y hy).xi (frame.rectangle z).support).closed) ∨
    u ∈ s.yMacroRegion y}

theorem CapAssembly.Setup.yPrivateBuffer_subset_fixedRegion (s : CapAssembly.Setup frame)
    (y : V) (hy : (frame.rectangle y).normal = .y) (z : V)
    (hz : (frame.rectangle z).normal = .z) :
    (privateBuffer (s.yPort z y hy).xi (frame.rectangle z).support).closed ⊆
      s.yFixedRegion y hy := fun _ hu => Or.inl ⟨z, hz, hu⟩

theorem CapAssembly.Setup.yMacro_in_region (s : CapAssembly.Setup frame) (y : V) :
    (xyYMacroProfile (s.yBandData y) (s.yXYPorts y)).carrier ⊆ s.yMacroRegion y := by
  rintro u ⟨r, hr, hur⟩
  obtain ⟨h0, h1, h2, h3⟩ := xyYMacroProfile_rect_bounds (s.yBandData y) (s.yXYPorts y) hr
  exact ⟨h0.trans (hur 0).1, (hur 0).2.trans h1,
    h2.trans (hur 1).1, (hur 1).2.trans h3⟩

theorem CapAssembly.Setup.yPatch_in_fixedRegion (s : CapAssembly.Setup frame)
    (y : V) (hy : (frame.rectangle y).normal = .y) (p : HostPatch s.h)
    (hp : p ∈ s.yPatches y hy) :
    (p.profile s.hpos s.hsmall).carrier ⊆ s.yFixedRegion y hy := by
  classical
  simp only [CapAssembly.Setup.yPatches, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · intro u hu
    exact Or.inl ⟨s.key, s.key_normal, rootPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hu⟩
  · obtain ⟨z, _, hchoice⟩ := List.mem_filterMap.mp hp
    unfold CapAssembly.Setup.yCapChoice at hchoice
    split at hchoice
    · rename_i hz
      have heq := Option.some.inj hchoice
      subst p
      intro u hu
      exact Or.inl ⟨z, hz.2.1, capPatch_in_privateBuffer s.hpos s.hsmall _ _ _ hu⟩
    · simp at hchoice
  · unfold CapAssembly.Setup.yMacroPatches at hp
    split at hp
    · simp at hp
    · have heq := List.mem_singleton.mp hp
      subst p
      intro u hu
      exact Or.inr (s.yMacro_in_region y hu)

theorem CapAssembly.Setup.yMacroRegion_below_caps (s : CapAssembly.Setup frame)
    (y : V) {u : PlanePoint} (hu : u ∈ s.yMacroRegion y) :
    u 1 < s.axisMin .z-1000 := by
  have hh := hu.2.2.2
  have hb := xyBandBase_below_caps (s.axisMin .z) (Fintype.card V) (Fintype.card V) (s.index y)
  change u 1 ≤ xyBandBase (s.axisMin .z) (Fintype.card V) (Fintype.card V) (s.index y) +
    10*(Fintype.card V)+2 at hh
  linarith

theorem CapAssembly.Setup.yMacroRegion_capBuffer_disjoint (s : CapAssembly.Setup frame)
    (y z : V) (hz : (frame.rectangle z).normal = .z) (row : ℝ) :
    Disjoint (s.yMacroRegion y) (privateBuffer row (frame.rectangle z).support).closed := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have htop := s.yMacroRegion_below_caps y hu
  have hbot := (hv 1).1
  dsimp [privateBuffer, rectangle] at hbot
  linarith [s.min_le_support .z z hz]

theorem CapAssembly.Setup.yMacroRegions_disjoint (s : CapAssembly.Setup frame)
    (y w : V) (hne : y ≠ w) : Disjoint (s.yMacroRegion y) (s.yMacroRegion w) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  have hi : s.index y ≠ s.index w := fun h => hne (s.index.injective h)
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · have hgap : (s.yBandData y).B+10*(Fintype.card V)+2 < (s.yBandData w).B+7 :=
      xyBandBase_separated (s.axisMin .z) (Fintype.card V) (Fintype.card V)
        (s.index y) (s.index w) hlt
    linarith [hu.2.2.2, hv.2.2.1]
  · have hgap : (s.yBandData w).B+10*(Fintype.card V)+2 < (s.yBandData y).B+7 :=
      xyBandBase_separated (s.axisMin .z) (Fintype.card V) (Fintype.card V)
        (s.index w) (s.index y) hlt
    linarith [hv.2.2.2, hu.2.2.1]

theorem CapAssembly.Setup.yFixedRegions_disjoint (s : CapAssembly.Setup frame)
    (y w : V) (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : y ≠ w) :
    Disjoint (s.yFixedRegion y hy) (s.yFixedRegion w hw) := by
  apply Set.disjoint_left.mpr
  intro u hu hv
  rcases hu with ⟨z, hz, huz⟩ | hum
  · rcases hv with ⟨z', hz', huz'⟩ | hvm
    · exact Set.disjoint_left.mp
        (privateBuffers_disjoint_of_separated (s.yColumns_separated z z' y w hy hw (Or.inr hne))) huz huz'
    · exact Set.disjoint_left.mp
        (s.yMacroRegion_capBuffer_disjoint w z hz (s.yPort z y hy).xi) hvm huz
  · rcases hv with ⟨z', hz', huz'⟩ | hvm
    · exact Set.disjoint_left.mp
        (s.yMacroRegion_capBuffer_disjoint y z' hz' (s.yPort z' w hw).xi) hum huz'
    · exact Set.disjoint_left.mp (s.yMacroRegions_disjoint y w hne) hum hvm

theorem CapAssembly.Setup.yPatches_disjoint (s : CapAssembly.Setup frame)
    (y w : V) (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : y ≠ w)
    (p q : HostPatch s.h) (hp : p ∈ s.yPatches y hy) (hq : q ∈ s.yPatches w hw) :
    Disjoint (p.profile s.hpos s.hsmall).carrier (q.profile s.hpos s.hsmall).carrier :=
  (s.yFixedRegions_disjoint y w hy hw hne).mono
    (s.yPatch_in_fixedRegion y hy p hp) (s.yPatch_in_fixedRegion w hw q hq)

theorem CapAssembly.Setup.yPatch_disjoint_foreign_buffer (s : CapAssembly.Setup frame)
    (y w : V) (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : y ≠ w)
    (z : V) (hz : (frame.rectangle z).normal = .z)
    (p : HostPatch s.h) (hp : p ∈ s.yPatches y hy) :
    Disjoint (p.profile s.hpos s.hsmall).carrier
      (privateBuffer (s.yPort z w hw).xi (frame.rectangle z).support).closed :=
  (s.yFixedRegions_disjoint y w hy hw hne).mono
    (s.yPatch_in_fixedRegion y hy p hp) (s.yPrivateBuffer_subset_fixedRegion w hw z hz)

theorem CapAssembly.Setup.yPlate_not_touching (s : CapAssembly.Setup frame)
    (y w : V) (hy : (frame.rectangle y).normal = .y)
    (hw : (frame.rectangle w).normal = .y) (hne : y ≠ w)
    (ra rb : Profile)
    (ga : ∀ p ∈ s.yPatches y hy, p.gate.closed ⊆ ra.carrier)
    (gb : ∀ p ∈ s.yPatches w hw, p.gate.closed ⊆ rb.carrier)
    (hrr : Disjoint ra.carrier rb.carrier)
    (har : Disjoint ra.carrier (s.yFixedRegion w hw))
    (hbr : Disjoint rb.carrier (s.yFixedRegion y hy)) :
    ¬ Touching (s.yPlate y hy ra ga) (s.yPlate w hw rb gb) := by
  have hprofiles := fullHostProfiles_disjoint s.hpos s.hsmall ra rb
    (s.yPatches y hy) (s.yPatches w hw) ga gb hrr
    (fun p hp => har.mono Set.Subset.rfl (s.yPatch_in_fixedRegion w hw p hp))
    (fun p hp => hbr.symm.mono (s.yPatch_in_fixedRegion y hy p hp) Set.Subset.rfl)
    (fun p hp q hq => s.yPatches_disjoint y w hy hw hne p q hp hq)
  rintro ⟨u, hu, hv⟩
  have hpu := ((GlueGeom.mem_solid_iff (s.yPlate y hy ra ga) u).mp hu).2.2
  have hpv := ((GlueGeom.mem_solid_iff (s.yPlate w hw rb gb) u).mp hv).2.2
  exact Set.disjoint_left.mp hprofiles hpu hpv

#print axioms CapAssembly.Setup.xFixedRegions_disjoint
#print axioms CapAssembly.Setup.xPatches_disjoint
#print axioms CapAssembly.Setup.xPlate_not_touching
#print axioms CapAssembly.Setup.yFixedRegions_disjoint
#print axioms CapAssembly.Setup.yPatches_disjoint
#print axioms CapAssembly.Setup.yPlate_not_touching

end
end BlockGeom
end Conj1
