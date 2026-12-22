import Mathlib
import Conj1.Model
import Conj1.Routing
import Conj1.GlueGeomProfiles

/- -/

namespace Conj1
namespace GlueGeom

def routingPlane : PlanePoint ≃ₜ (ℝ × ℝ) := Homeomorph.finTwoArrow

@[simp] theorem routingPlane_apply (x : PlanePoint) :
    routingPlane x = (x 0, x 1) := rfl

def routingRect (a b c d : ℝ) (hab : a < b) (hcd : c < d) : Rect where
  lo := ![a, c]
  hi := ![b, d]
  positive j := by fin_cases j <;> simp [hab, hcd]

theorem routingRect_closed (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    (routingRect a b c d hab hcd).closed = routingPlane ⁻¹' Routing.rect a b c d := by
  ext x
  change (∀ j : Fin 2, (![a, c] : PlanePoint) j ≤ x j ∧
    x j ≤ (![b, d] : PlanePoint) j) ↔ (x 0, x 1) ∈ Routing.rect a b c d
  rw [Routing.mem_rect]
  constructor
  · intro hx
    exact ⟨(hx 0).1, (hx 0).2, (hx 1).1, (hx 1).2⟩
  · rintro ⟨ha, hb, hc, hd⟩ j
    fin_cases j <;> simp [ha, hb, hc, hd]

/-- Extract the actual finite rectangle list, with exact equality of carriers. -/
theorem exists_routing_rectangles {S : Set (ℝ × ℝ)} (hS : Routing.IsRectUnion S) :
    ∃ rs : List Rect, profileSet rs = routingPlane ⁻¹' S := by
  classical
  obtain ⟨T, hT, hrect, hST⟩ := hS
  letI : Fintype T := hT.fintype
  have hchoose : ∀ R : T, ∃ r : Rect, r.closed = routingPlane ⁻¹' (R : Set (ℝ × ℝ)) := by
    intro R
    obtain ⟨a, b, c, d, hab, hcd, he⟩ := hrect R R.property
    exact ⟨routingRect a b c d hab hcd, by rw [he, routingRect_closed]⟩
  choose r hr using hchoose
  refine ⟨Finset.univ.toList.map r, ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, hx⟩
    obtain ⟨R, _, rfl⟩ := List.mem_map.mp hq
    have hxR : routingPlane x ∈ (R : Set (ℝ × ℝ)) := by
      simpa only [hr, Set.mem_preimage] using hx
    rw [hST]
    exact Set.mem_sUnion.mpr ⟨R, R.property, hxR⟩
  · intro hx
    have hxS : routingPlane x ∈ S := hx
    rw [hST] at hxS
    obtain ⟨R, hRT, hxR⟩ := Set.mem_sUnion.mp hxS
    refine ⟨r ⟨R, hRT⟩, List.mem_map.mpr ⟨⟨R, hRT⟩, by simp, rfl⟩, ?_⟩
    simpa only [hr, Set.mem_preimage] using hxR

noncomputable def routingRectangles {S : Set (ℝ × ℝ)} (hS : Routing.IsRectUnion S) :
    List Rect := Classical.choose (exists_routing_rectangles hS)

theorem routingRectangles_carrier {S : Set (ℝ × ℝ)} (hS : Routing.IsRectUnion S) :
    profileSet (routingRectangles hS) = routingPlane ⁻¹' S :=
  Classical.choose_spec (exists_routing_rectangles hS)

theorem routing_connected_interior {S : Set (ℝ × ℝ)} (hfat : Routing.Fat S)
    (hne : S.Nonempty) : IsConnected (interior S) := by
  refine ⟨?_, hfat.1⟩
  by_contra he
  have hi : interior S = ∅ := Set.not_nonempty_iff_eq_empty.mp he
  obtain ⟨x, hx⟩ := hne
  have hc := hfat.2 hx
  simpa [hi] using hc

/-- A nonempty fat routing output is a legal binding-model profile. -/
noncomputable def routingProfile {S : Set (ℝ × ℝ)} (hS : Routing.IsRectUnion S)
    (hfat : Routing.Fat S) (hne : S.Nonempty) : Profile where
  rectangles := routingRectangles hS
  connected_interior := by
    rw [routingRectangles_carrier, ← routingPlane.preimage_interior]
    exact routingPlane.isConnected_preimage.mpr (routing_connected_interior hfat hne)
  regular := by
    rw [routingRectangles_carrier, ← routingPlane.preimage_interior,
      ← routingPlane.preimage_closure]
    have he : closure (interior S) = S :=
      Set.Subset.antisymm (closure_minimal interior_subset hS.isCompact.isClosed) hfat.2
    rw [he]

@[simp] theorem routingProfile_carrier {S : Set (ℝ × ℝ)} (hS : Routing.IsRectUnion S)
    (hfat : Routing.Fat S) (hne : S.Nonempty) :
    (routingProfile hS hfat hne).carrier = routingPlane ⁻¹' S :=
  routingRectangles_carrier hS

/-- Foreign forbidden sets and the exact gate positions survive the conversion. -/
theorem routingProfile_disjoint {S T : Set (ℝ × ℝ)} (hS : Routing.IsRectUnion S)
    (hfat : Routing.Fat S) (hne : S.Nonempty) (hdisj : Disjoint S T) :
    Disjoint (routingProfile hS hfat hne).carrier (routingPlane ⁻¹' T) := by
  rw [routingProfile_carrier, Set.disjoint_left] at ⊢
  intro x hx hy
  exact Set.disjoint_left.mp hdisj hx hy

/-- Explicit list concatenation for finitely many actual pieces attached to one core. -/
def attachProfileData (core : Profile) (pieces : List Profile)
    (hattach : ∀ p ∈ pieces, (interior core.carrier ∩ interior p.carrier).Nonempty) :
    {q : Profile // core.carrier ⊆ q.carrier} :=
  match pieces with
  | [] => ⟨core, Set.Subset.rfl⟩
  | p :: ps =>
      let rest := attachProfileData core ps (fun q hq => hattach q (List.mem_cons_of_mem p hq))
      let hov : (interior rest.val.carrier ∩ interior p.carrier).Nonempty := by
        obtain ⟨x, hx, hy⟩ := hattach p List.mem_cons_self
        exact ⟨x, interior_mono rest.property hx, hy⟩
      ⟨mergeProfiles rest.val p hov, by
        rw [mergeProfiles_carrier]
        exact rest.property.trans Set.subset_union_left⟩

def attachProfiles (core : Profile) (pieces : List Profile)
    (hattach : ∀ p ∈ pieces, (interior core.carrier ∩ interior p.carrier).Nonempty) :
    Profile := (attachProfileData core pieces hattach).val

theorem attachProfiles_carrier (core : Profile) (pieces : List Profile)
    (hattach : ∀ p ∈ pieces, (interior core.carrier ∩ interior p.carrier).Nonempty) :
    (attachProfiles core pieces hattach).carrier =
      core.carrier ∪ {x | ∃ p ∈ pieces, x ∈ p.carrier} := by
  induction pieces with
  | nil => ext x; simp [attachProfiles, attachProfileData]
  | cons p ps ih =>
    let ht : ∀ q ∈ ps, (interior core.carrier ∩ interior q.carrier).Nonempty :=
      fun q hq => hattach q (List.mem_cons_of_mem p hq)
    change profileSet ((attachProfiles core ps ht).rectangles ++ p.rectangles) = _
    rw [profileSet_append]
    change (attachProfiles core ps ht).carrier ∪ p.carrier = _
    rw [ih ht]
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
    aesop

theorem attachProfiles_mem_rectangles (core : Profile) (pieces : List Profile)
    (hattach : ∀ p ∈ pieces, (interior core.carrier ∩ interior p.carrier).Nonempty)
    (r : Rect) :
    r ∈ (attachProfiles core pieces hattach).rectangles ↔
      r ∈ core.rectangles ∨ ∃ p ∈ pieces, r ∈ p.rectangles := by
  induction pieces with
  | nil => simp [attachProfiles, attachProfileData]
  | cons p ps ih =>
    let ht : ∀ q ∈ ps, (interior core.carrier ∩ interior q.carrier).Nonempty :=
      fun q hq => hattach q (List.mem_cons_of_mem p hq)
    change r ∈ (attachProfiles core ps ht).rectangles ++ p.rectangles ↔ _
    rw [List.mem_append, ih ht]
    simp only [List.mem_cons]
    aesop

/-- One core, the routed corridor list, and all the actual gate profiles. -/
def panelProfile (core : Rect) (route : Profile) (gates : List Profile)
    (hcore : (interior core.closed ∩ interior route.carrier).Nonempty)
    (hgates : ∀ p ∈ gates, (interior route.carrier ∩ interior p.carrier).Nonempty) : Profile :=
  attachProfiles (mergeProfiles (rectangleProfile core) route (by simpa using hcore)) gates
    (by
      intro p hp
      obtain ⟨x, hx, hy⟩ := hgates p hp
      refine ⟨x, ?_, hy⟩
      apply interior_mono _ hx
      rw [mergeProfiles_carrier]
      exact Set.subset_union_right)

theorem panelProfile_carrier (core : Rect) (route : Profile) (gates : List Profile)
    (hcore : (interior core.closed ∩ interior route.carrier).Nonempty)
    (hgates : ∀ p ∈ gates, (interior route.carrier ∩ interior p.carrier).Nonempty) :
    (panelProfile core route gates hcore hgates).carrier =
      (core.closed ∪ route.carrier) ∪ {x | ∃ p ∈ gates, x ∈ p.carrier} := by
  simp only [panelProfile, attachProfiles_carrier, mergeProfiles_carrier,
    rectangleProfile_carrier]

theorem panelProfile_mem_rectangles (core : Rect) (route : Profile) (gates : List Profile)
    (hcore : (interior core.closed ∩ interior route.carrier).Nonempty)
    (hgates : ∀ p ∈ gates, (interior route.carrier ∩ interior p.carrier).Nonempty)
    (r : Rect) :
    r ∈ (panelProfile core route gates hcore hgates).rectangles ↔
      r = core ∨ r ∈ route.rectangles ∨ ∃ p ∈ gates, r ∈ p.rectangles := by
  simp only [panelProfile, attachProfiles_mem_rectangles, mergeProfiles,
    List.mem_append, rectangleProfile, List.mem_singleton]
  tauto

#print axioms routingProfile
#print axioms panelProfile
#print axioms panelProfile_mem_rectangles

end GlueGeom
end Conj1
