import Mathlib
import Conj1.GlueGeomRouting
import Conj1.BlockGeomProfileJoin
import Conj1.BlockGeomHostPorts
import Conj1.GlueGeomCoordinates
import Conj1.GlueGeomRouteWindows
import Conj1.GlueGateLayout
import Conj1.GlueStaticGatePositions

/- -/

namespace Conj1
namespace GlueRoutingApp

noncomputable section

attribute [local instance] Classical.propDecidable

abbrev RoutePoint := ℝ × ℝ

/-- All geometric input to `Routing.pole_routing`, without a routed output
or a final connected-profile premise hidden among the data. -/
structure PoleInput (L : Type*) where
  n : ℕ
  label : Fin n → L
  core : Fin n → Prop
  x : Fin n → ℝ
  w : ℝ
  Y0 : ℝ
  kappa0 : ℝ
  rho0 : ℝ
  XL : ℝ
  XR : ℝ
  Yb : ℝ
  pole : Fin n → Set RoutePoint
  lead : Fin n → Set RoutePoint
  arch : Fin n → ℝ → ℝ → Set RoutePoint
  forbidden : Set RoutePoint
  system : Routing.PoleSys core x w Y0 kappa0 rho0 XL XR pole lead arch forbidden
  pending : Finset (Fin n)
  Y : ℝ
  kappa : ℝ
  rho : ℝ
  boundaryLead : Fin n → Set RoutePoint
  slot : Fin n → ℝ
  width : Fin n → ℝ
  state : Routing.FState core x w Y0 kappa0 rho0 XL XR Yb pole forbidden label
    pending Y kappa rho boundaryLead slot width
  all_pending : ∀ j, ¬ core j → j ∈ pending
  boundary_nonalternating : ∀ i j k l : Fin n,
    core i → core j → core k → core l → i < j → j < k → k < l →
    label i = label k → label j = label l → label i = label j
  ancestor : ∀ j, ¬ core j → ∃ t, core t ∧ label t = label j
  represented : ∀ a, ∃ i, label i = a

def PoleInput.terminal {L : Type*} (d : PoleInput L) (i : Fin d.n) : Set RoutePoint := by
  classical
  exact if d.core i then d.boundaryLead i else d.lead i

def PoleInput.region {L : Type*} (d : PoleInput L) (a : L) : Set RoutePoint :=
  {p | (∃ c, d.core c ∧ d.label c = a ∧ p ∈ d.boundaryLead c) ∨
    p ∈ Routing.fingerRegion d.core d.Y0 d.kappa0 d.rho0 d.XL d.XR d.Yb d.pole}

/-- The output consists of actual legal profiles and exact carrier properties.
Two-dimensional terminal rectangles contained in a terminal are retained whole;
in particular no one-dimensional gate is silently promoted to an area join. -/
structure RoutedProfiles {L : Type*} (d : PoleInput L) where
  profile : L → Profile
  terminal_subset : ∀ i, GlueGeom.routingPlane ⁻¹' d.terminal i ⊆ (profile (d.label i)).carrier
  disjoint : ∀ a b, a ≠ b → Disjoint (profile a).carrier (profile b).carrier
  avoids : ∀ a, Disjoint (profile a).carrier (GlueGeom.routingPlane ⁻¹' d.forbidden)
  contained : ∀ a, (profile a).carrier ⊆ GlueGeom.routingPlane ⁻¹' d.region a
  separated : ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ a b, a ≠ b →
    ∀ p ∈ (profile a).carrier, ∀ q ∈ (profile b).carrier,
      epsilon ≤ dist (GlueGeom.routingPlane p) (GlueGeom.routingPlane q)

/-- Exact topological/finite-rectangle adapter for Fable's pole theorem.
The hypotheses here are the explicit input state, not final profile existence. -/
theorem routedProfiles_exists {L : Type*} (d : PoleInput L) : Nonempty (RoutedProfiles d) := by
  classical
  obtain ⟨C, hrect, hfat, hconn, _, hdisj, hcore, hlead, havoid, hregion, hsep⟩ :=
    Routing.pole_routing d.system d.state d.all_pending d.boundary_nonalternating d.ancestor
  have hne : ∀ a, (C a).Nonempty := fun a => (hconn a (d.represented a)).nonempty
  let profile : L → Profile := fun a => GlueGeom.routingProfile (hrect a) (hfat a) (hne a)
  have hcarrier : ∀ a, (profile a).carrier = GlueGeom.routingPlane ⁻¹' C a :=
    fun a => GlueGeom.routingProfile_carrier (hrect a) (hfat a) (hne a)
  refine ⟨{
    profile := profile
    terminal_subset := ?_
    disjoint := ?_
    avoids := ?_
    contained := ?_
    separated := ?_ }⟩
  · intro i p hp
    rw [hcarrier]
    change GlueGeom.routingPlane p ∈ d.terminal i at hp
    change GlueGeom.routingPlane p ∈ C (d.label i)
    by_cases hi : d.core i
    · exact hcore i hi (by simpa [PoleInput.terminal, hi] using hp)
    · exact hlead i hi (by simpa [PoleInput.terminal, hi] using hp)
  · intro a b hab
    rw [hcarrier, hcarrier]
    exact (hdisj a b hab).preimage _
  · intro a
    rw [hcarrier]
    exact (havoid a).preimage _
  · intro a p hp
    rw [hcarrier] at hp
    exact hregion a (GlueGeom.routingPlane p) hp
  · obtain ⟨epsilon, hepsilon, hsep⟩ := hsep
    refine ⟨epsilon, hepsilon, ?_⟩
    intro a b hab p hp q hq
    rw [hcarrier] at hp hq
    exact hsep a b hab (GlueGeom.routingPlane p) hp (GlueGeom.routingPlane q) hq

def routeProfiles {L : Type*} (d : PoleInput L) : RoutedProfiles d :=
  Classical.choice (routedProfiles_exists d)

/-- A real closed two-dimensional gate included in an input terminal remains
included in the routed profile. The gate has positive width by `Rect`. -/
theorem RoutedProfiles.contains_gate {L : Type*} {d : PoleInput L}
    (r : RoutedProfiles d) (i : Fin d.n) (gate : Rect)
    (hgate : GlueGeom.routingPlane '' gate.closed ⊆ d.terminal i) :
    gate.closed ⊆ (r.profile (d.label i)).carrier := by
  intro p hp
  exact r.terminal_subset i (hgate ⟨p, hp, rfl⟩)

/-- Positive-area overlap is transported by actual inclusion of the 2D gate;
no assumption about connectedness of the eventual union is needed. -/
theorem RoutedProfiles.gate_overlap {L : Type*} {d : PoleInput L}
    (r : RoutedProfiles d) (i : Fin d.n) (gate : Rect) (port : Profile)
    (hgate : GlueGeom.routingPlane '' gate.closed ⊆ d.terminal i)
    (hport : (interior gate.closed ∩ interior port.carrier).Nonempty) :
    (interior (r.profile (d.label i)).carrier ∩ interior port.carrier).Nonempty := by
  obtain ⟨p, hp, hq⟩ := hport
  exact ⟨p, interior_mono (r.contains_gate i gate hgate) hp, hq⟩

/-! ## An actual finite connector from a left virtual gate to a right port

The first rectangle crosses the left face of the virtual square. The next
four go around the BOTTOM of the actual protected square, and the last is the
entire prescribed positive-area gate. This is used both for ordinary XY
right gates (s = 0) and cap right gates (s = -1/20). No square is added as
material. The true window is touched only inside the last rectangle.
-/

def rightHookCoordinates (s w delta : ℝ) : Fin 6 → Fin 4 → ℝ :=
  ![![-2-delta, -299/200, -w, w],
    ![-301/200, -299/200, -301/200, 1/200],
    ![-301/200, 301/200, -301/200, -299/200],
    ![299/200, 301/200, -301/200, s+1/200],
    ![199/200, 301/200, s-1/200, s+1/200],
    ![99/100, 101/100, s-1/100, s+1/100]]

def rightHookRect (a c s w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (hs : -(1/4 : ℝ) ≤ s) (i : Fin 6) : Rect :=
  GlueGeom.routingRect
    (a + rightHookCoordinates s w delta i 0)
    (a + rightHookCoordinates s w delta i 1)
    (c + rightHookCoordinates s w delta i 2)
    (c + rightHookCoordinates s w delta i 3)
    (by fin_cases i <;> norm_num [rightHookCoordinates] <;> linarith only [hd])
    (by fin_cases i <;> norm_num [rightHookCoordinates] <;> linarith only [hw, hs])

def rightHookParent : Fin 6 → Fin 6 := ![0, 0, 1, 2, 3, 4]

theorem rightHookParent_lt (i : Fin 6) (hi : i.val ≠ 0) :
    (rightHookParent i).val < i.val := by
  fin_cases i <;> norm_num [rightHookParent] at *

theorem rightHook_overlap (a c s w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (hs : -(1/4 : ℝ) ≤ s) (i : Fin 6) :
    BlockGeom.RectOverlap
      (rightHookRect a c s w delta hw hd hs (rightHookParent i))
      (rightHookRect a c s w delta hw hd hs i) := by
  rw [BlockGeom.rectOverlap_iff]
  intro j
  constructor <;> fin_cases i <;> fin_cases j <;>
    norm_num [rightHookRect, rightHookCoordinates, rightHookParent, GlueGeom.routingRect] <;>
    linarith only [hw, hd, hs]

theorem rightHook_chain (a c s w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (hs : -(1/4 : ℝ) ≤ s) :
    BlockGeom.RectChain (List.ofFn (rightHookRect a c s w delta hw hd hs)) := by
  apply BlockGeom.RectChain.ofFn
  · omega
  · intro i hi
    exact ⟨rightHookParent i, rightHookParent_lt i hi,
      Or.inl (rightHook_overlap a c s w delta hw hd hs i)⟩

def rightHook (a c s w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (hs : -(1/4 : ℝ) ≤ s) : Profile :=
  BlockGeom.profileOfChain _ (rightHook_chain a c s w delta hw hd hs)

@[simp] theorem rightHook_rectangles (a c s w delta : ℝ) (hw : 0 < w)
    (hd : 0 < delta) (hs : -(1/4 : ℝ) ≤ s) :
    (rightHook a c s w delta hw hd hs).rectangles =
      List.ofFn (rightHookRect a c s w delta hw hd hs) :=
  BlockGeom.profileOfChain_rectangles _ _

theorem rightHook_contains_gate (a c s w delta : ℝ) (hw : 0 < w)
    (hd : 0 < delta) (hs : -(1/4 : ℝ) ≤ s) :
    (rightHookRect a c s w delta hw hd hs 5).closed ⊆
      (rightHook a c s w delta hw hd hs).carrier := by
  intro p hp
  exact ⟨_, by rw [rightHook_rectangles]; exact List.mem_ofFn.mpr ⟨5, rfl⟩, hp⟩

/-- The hook attaches across a positive-area strip on the exterior side of
the virtual gate. Mere containment of the one-dimensional gate is not used. -/
theorem rightHook_overlaps_route (a c s w delta : ℝ) (hw : 0 < w)
    (hd : 0 < delta) (hs : -(1/4 : ℝ) ≤ s) (route : Profile)
    (hlead : (GlueGeom.routingRect (a-2-delta) (a-2) (c-w) (c+w)
      (by linarith) (by linarith)).closed ⊆ route.carrier) :
    (interior route.carrier ∩
      interior (rightHook a c s w delta hw hd hs).carrier).Nonempty := by
  let entry := GlueGeom.routingRect (a-2-delta) (a-2) (c-w) (c+w)
    (by linarith) (by linarith)
  have hov : BlockGeom.RectOverlap entry (rightHookRect a c s w delta hw hd hs 0) := by
    rw [BlockGeom.rectOverlap_iff]
    intro j
    constructor <;> fin_cases j <;>
      norm_num [entry, rightHookRect, rightHookCoordinates, GlueGeom.routingRect] <;>
      linarith only [hw, hd]
  have hin : (rightHookRect a c s w delta hw hd hs 0).closed ⊆
      (rightHook a c s w delta hw hd hs).carrier := by
    intro p hp
    exact ⟨_, by rw [rightHook_rectangles]; exact List.mem_ofFn.mpr ⟨0, rfl⟩, hp⟩
  obtain ⟨p, hp, hq⟩ := BlockGeom.rectOverlap_interior hov
  exact ⟨p, interior_mono hlead hp, interior_mono hin hq⟩

/-- Only the actual right gate enters the closed protected square. -/
theorem rightHook_window (a c s w delta : ℝ) (hw : 0 < w)
    (hd : 0 < delta) (hs : -(1/4 : ℝ) ≤ s) {p : PlanePoint}
    (hp : p ∈ (rightHook a c s w delta hw hd hs).carrier)
    (hx : a-1 ≤ p 0 ∧ p 0 ≤ a+1) (hy : c-1 ≤ p 1 ∧ p 1 ≤ c+1) :
    p ∈ (rightHookRect a c s w delta hw hd hs 5).closed := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [rightHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases i
  · norm_num [rightHookRect, rightHookCoordinates, GlueGeom.routingRect] at hp0
    linarith only [hp0.2, hx.1]
  · norm_num [rightHookRect, rightHookCoordinates, GlueGeom.routingRect] at hp0
    linarith only [hp0.2, hx.1]
  · norm_num [rightHookRect, rightHookCoordinates, GlueGeom.routingRect] at hp1
    linarith only [hp1.2, hy.1]
  · norm_num [rightHookRect, rightHookCoordinates, GlueGeom.routingRect] at hp0
    linarith only [hp0.1, hx.2]
  · norm_num [rightHookRect, rightHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    intro j
    constructor <;> fin_cases j <;>
      norm_num [rightHookRect, rightHookCoordinates, GlueGeom.routingRect] <;>
      linarith only [hp0.1, hp1.1, hp1.2, hx.2]
  · exact hp

/-- All new material is in the virtual hole, except the small entry strip
which will be chosen inside the already routed L lead. -/
theorem rightHook_envelope (a c s w delta : ℝ) (hw : 0 < w)
    (hd : 0 < delta) (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 1/4)
    (hw' : w ≤ 1/200) {p : PlanePoint}
    (hp : p ∈ (rightHook a c s w delta hw hd hs).carrier) :
    (a-2 ≤ p 0 ∧ p 0 ≤ a+2 ∧ c-2 ≤ p 1 ∧ p 1 ≤ c+2) ∨
      (a-2-delta ≤ p 0 ∧ p 0 ≤ a-2 ∧ c-w ≤ p 1 ∧ p 1 ≤ c+w) := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [rightHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases i
  · norm_num [rightHookRect, rightHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    by_cases hx : a-2 ≤ p 0
    · left
      exact ⟨hx, by linarith only [hp0.2], by linarith only [hp1.1, hw'],
        by linarith only [hp1.2, hw']⟩
    · right
      exact ⟨by linarith only [hp0.1], le_of_lt (lt_of_not_ge hx),
        by linarith only [hp1.1], by linarith only [hp1.2]⟩
  all_goals
    norm_num [rightHookRect, rightHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    left
    exact ⟨by linarith only [hp0.1], by linarith only [hp0.2],
      by linarith only [hp1.1, hs], by linarith only [hp1.2, hs']⟩

/-! ## Left and bottom actual gates

The bridge collar is a LEFT gate at offset s=11/20 and half-height t=3/100.
The left-hook window theorem holds on an entire right half-plane, so it also
handles the full selected-root rightward strip.
-/

def leftHookCoordinates (s t w delta : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![-2-delta, -299/200, -w, w],
    ![-301/200, -299/200, -1, 1],
    ![-301/200, -199/200, s-1/200, s+1/200],
    ![-101/100, -99/100, s-t, s+t]]

def leftHookRect (a c s t w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (ht : (1/100 : ℝ) ≤ t) (i : Fin 4) : Rect :=
  GlueGeom.routingRect
    (a + leftHookCoordinates s t w delta i 0)
    (a + leftHookCoordinates s t w delta i 1)
    (c + leftHookCoordinates s t w delta i 2)
    (c + leftHookCoordinates s t w delta i 3)
    (by fin_cases i <;> norm_num [leftHookCoordinates] <;> linarith only [hd])
    (by fin_cases i <;> norm_num [leftHookCoordinates] <;> linarith only [hw, ht])

theorem leftHook_chain (a c s t w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (ht : (1/100 : ℝ) ≤ t) (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 3/4) :
    BlockGeom.RectChain (List.ofFn (leftHookRect a c s t w delta hw hd ht)) := by
  apply BlockGeom.RectChain.ofFn
  · omega
  · intro i hi
    let parent : Fin 4 → Fin 4 := ![0, 0, 1, 2]
    refine ⟨parent i, ?_, Or.inl ?_⟩
    · fin_cases i <;> norm_num [parent] at *
    · rw [BlockGeom.rectOverlap_iff]
      intro j
      constructor <;> fin_cases i <;> fin_cases j <;>
        norm_num [parent, leftHookRect, leftHookCoordinates, GlueGeom.routingRect] <;>
        linarith only [hw, hd, ht, hs, hs']

def leftHook (a c s t w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (ht : (1/100 : ℝ) ≤ t) (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 3/4) : Profile :=
  BlockGeom.profileOfChain _ (leftHook_chain a c s t w delta hw hd ht hs hs')

@[simp] theorem leftHook_rectangles (a c s t w delta : ℝ) (hw : 0 < w)
    (hd : 0 < delta) (ht : (1/100 : ℝ) ≤ t) (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 3/4) :
    (leftHook a c s t w delta hw hd ht hs hs').rectangles =
      List.ofFn (leftHookRect a c s t w delta hw hd ht) :=
  BlockGeom.profileOfChain_rectangles _ _

theorem leftHook_contains_gate (a c s t w delta : ℝ) (hw : 0 < w)
    (hd : 0 < delta) (ht : (1/100 : ℝ) ≤ t) (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 3/4) :
    (leftHookRect a c s t w delta hw hd ht 3).closed ⊆
      (leftHook a c s t w delta hw hd ht hs hs').carrier := by
  intro p hp
  exact ⟨_, by rw [leftHook_rectangles]; exact List.mem_ofFn.mpr ⟨3, rfl⟩, hp⟩

theorem leftHook_window (a c s t w delta : ℝ) (hw : 0 < w)
    (hd : 0 < delta) (ht : (1/100 : ℝ) ≤ t) (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 3/4)
    {p : PlanePoint} (hp : p ∈ (leftHook a c s t w delta hw hd ht hs hs').carrier)
    (hx : a-1 ≤ p 0) : p ∈ (leftHookRect a c s t w delta hw hd ht 3).closed := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [leftHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases i
  · norm_num [leftHookRect, leftHookCoordinates, GlueGeom.routingRect] at hp0
    linarith only [hp0.2, hx]
  · norm_num [leftHookRect, leftHookCoordinates, GlueGeom.routingRect] at hp0
    linarith only [hp0.2, hx]
  · norm_num [leftHookRect, leftHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    intro j
    constructor <;> fin_cases j <;>
      norm_num [leftHookRect, leftHookCoordinates, GlueGeom.routingRect] <;>
      linarith only [hx, hp0.2, hp1.1, hp1.2, ht]
  · exact hp

theorem leftHook_envelope (a c s t w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (ht : (1/100 : ℝ) ≤ t) (ht' : t ≤ 3/100)
    (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 3/4) (hw' : w ≤ 1/200) {p : PlanePoint}
    (hp : p ∈ (leftHook a c s t w delta hw hd ht hs hs').carrier) :
    (a-2 ≤ p 0 ∧ p 0 ≤ a+2 ∧ c-2 ≤ p 1 ∧ p 1 ≤ c+2) ∨
      (a-2-delta ≤ p 0 ∧ p 0 ≤ a-2 ∧ c-w ≤ p 1 ∧ p 1 ≤ c+w) := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [leftHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases i
  · norm_num [leftHookRect, leftHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    by_cases hx : a-2 ≤ p 0
    · left
      exact ⟨hx, by linarith only [hp0.2], by linarith only [hp1.1, hw'],
        by linarith only [hp1.2, hw']⟩
    · right
      exact ⟨by linarith only [hp0.1], le_of_lt (lt_of_not_ge hx),
        by linarith only [hp1.1], by linarith only [hp1.2]⟩
  all_goals
    norm_num [leftHookRect, leftHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    left
    exact ⟨by linarith only [hp0.1], by linarith only [hp0.2],
      by linarith only [hp1.1, hs, ht'], by linarith only [hp1.2, hs', ht']⟩

def bottomHookCoordinates (w delta : ℝ) : Fin 5 → Fin 4 → ℝ :=
  ![![-2-delta, -299/200, -w, w],
    ![-301/200, -299/200, -301/200, 1/200],
    ![-301/200, 1/200, -301/200, -299/200],
    ![-1/200, 1/200, -301/200, -199/200],
    ![-1/100, 1/100, -101/100, -99/100]]

def bottomHookRect (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) (i : Fin 5) : Rect :=
  GlueGeom.routingRect
    (a + bottomHookCoordinates w delta i 0) (a + bottomHookCoordinates w delta i 1)
    (c + bottomHookCoordinates w delta i 2) (c + bottomHookCoordinates w delta i 3)
    (by fin_cases i <;> norm_num [bottomHookCoordinates] <;> linarith only [hd])
    (by fin_cases i <;> norm_num [bottomHookCoordinates] <;> linarith only [hw])

theorem bottomHook_chain (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    BlockGeom.RectChain (List.ofFn (bottomHookRect a c w delta hw hd)) := by
  apply BlockGeom.RectChain.ofFn
  · omega
  · intro i hi
    let parent : Fin 5 → Fin 5 := ![0, 0, 1, 2, 3]
    refine ⟨parent i, ?_, Or.inl ?_⟩
    · fin_cases i <;> norm_num [parent] at *
    · rw [BlockGeom.rectOverlap_iff]
      intro j
      constructor <;> fin_cases i <;> fin_cases j <;>
        norm_num [parent, bottomHookRect, bottomHookCoordinates, GlueGeom.routingRect] <;>
        linarith only [hw, hd]

def bottomHook (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) : Profile :=
  BlockGeom.profileOfChain _ (bottomHook_chain a c w delta hw hd)

@[simp] theorem bottomHook_rectangles (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    (bottomHook a c w delta hw hd).rectangles =
      List.ofFn (bottomHookRect a c w delta hw hd) := BlockGeom.profileOfChain_rectangles _ _

theorem bottomHook_contains_gate (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    (bottomHookRect a c w delta hw hd 4).closed ⊆ (bottomHook a c w delta hw hd).carrier := by
  intro p hp
  exact ⟨_, by rw [bottomHook_rectangles]; exact List.mem_ofFn.mpr ⟨4, rfl⟩, hp⟩

theorem bottomHook_window (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) {p : PlanePoint}
    (hp : p ∈ (bottomHook a c w delta hw hd).carrier) (hx : a-1 ≤ p 0) (hy : c-1 ≤ p 1) :
    p ∈ (bottomHookRect a c w delta hw hd 4).closed := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [bottomHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases i
  · norm_num [bottomHookRect, bottomHookCoordinates, GlueGeom.routingRect] at hp0
    linarith only [hp0.2, hx]
  · norm_num [bottomHookRect, bottomHookCoordinates, GlueGeom.routingRect] at hp0
    linarith only [hp0.2, hx]
  · norm_num [bottomHookRect, bottomHookCoordinates, GlueGeom.routingRect] at hp1
    linarith only [hp1.2, hy]
  · norm_num [bottomHookRect, bottomHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    intro j
    constructor <;> fin_cases j <;>
      norm_num [bottomHookRect, bottomHookCoordinates, GlueGeom.routingRect] <;>
      linarith only [hp0.1, hp0.2, hy, hp1.2]
  · exact hp

theorem bottomHook_envelope (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (hw' : w ≤ 1/200) {p : PlanePoint} (hp : p ∈ (bottomHook a c w delta hw hd).carrier) :
    (a-2 ≤ p 0 ∧ p 0 ≤ a+2 ∧ c-2 ≤ p 1 ∧ p 1 ≤ c+2) ∨
      (a-2-delta ≤ p 0 ∧ p 0 ≤ a-2 ∧ c-w ≤ p 1 ∧ p 1 ≤ c+w) := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [bottomHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases i
  · norm_num [bottomHookRect, bottomHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    by_cases hx : a-2 ≤ p 0
    · left
      exact ⟨hx, by linarith only [hp0.2], by linarith only [hp1.1, hw'],
        by linarith only [hp1.2, hw']⟩
    · right
      exact ⟨by linarith only [hp0.1], le_of_lt (lt_of_not_ge hx),
        by linarith only [hp1.1], by linarith only [hp1.2]⟩
  all_goals
    norm_num [bottomHookRect, bottomHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    left
    exact ⟨by linarith only [hp0.1], by linarith only [hp0.2],
      by linarith only [hp1.1], by linarith only [hp1.2]⟩

/-! ## Positive-area attachment and upward-strip collars -/

theorem hook_overlaps_of_entry (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (route hook : Profile)
    (hlead : (GlueGeom.routingRect (a-2-delta) (a-2) (c-w) (c+w)
      (by linarith) (by linarith)).closed ⊆ route.carrier)
    (hentry : (rightHookRect a c 0 w delta hw hd (by norm_num) 0).closed ⊆ hook.carrier) :
    (interior route.carrier ∩ interior hook.carrier).Nonempty := by
  let entry := GlueGeom.routingRect (a-2-delta) (a-2) (c-w) (c+w)
    (by linarith) (by linarith)
  have hov : BlockGeom.RectOverlap entry
      (rightHookRect a c 0 w delta hw hd (by norm_num) 0) := by
    rw [BlockGeom.rectOverlap_iff]
    intro j
    constructor <;> fin_cases j <;>
      norm_num [entry, rightHookRect, rightHookCoordinates, GlueGeom.routingRect] <;>
      linarith only [hw, hd]
  obtain ⟨p, hp, hq⟩ := BlockGeom.rectOverlap_interior hov
  exact ⟨p, interior_mono hlead hp, interior_mono hentry hq⟩

theorem leftHook_overlaps_route (a c s t w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (ht : (1/100 : ℝ) ≤ t) (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 3/4) (route : Profile)
    (hlead : (GlueGeom.routingRect (a-2-delta) (a-2) (c-w) (c+w)
      (by linarith) (by linarith)).closed ⊆ route.carrier) :
    (interior route.carrier ∩
      interior (leftHook a c s t w delta hw hd ht hs hs').carrier).Nonempty := by
  apply hook_overlaps_of_entry a c w delta hw hd route _ hlead
  intro p hp
  exact ⟨leftHookRect a c s t w delta hw hd ht 0,
    by rw [leftHook_rectangles]; exact List.mem_ofFn.mpr ⟨0, rfl⟩, hp⟩

theorem bottomHook_overlaps_route (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (route : Profile)
    (hlead : (GlueGeom.routingRect (a-2-delta) (a-2) (c-w) (c+w)
      (by linarith) (by linarith)).closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (bottomHook a c w delta hw hd).carrier).Nonempty := by
  apply hook_overlaps_of_entry a c w delta hw hd route _ hlead
  intro p hp
  exact ⟨bottomHookRect a c w delta hw hd 0,
    by rw [bottomHook_rectangles]; exact List.mem_ofFn.mpr ⟨0, rfl⟩, hp⟩

/-- In particular, the macro specialization a=L+9/10 stays at x<=L-9/100. -/
theorem leftHook_right_bound (a c s t w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (ht : (1/100 : ℝ) ≤ t) (hs : -(1/4 : ℝ) ≤ s) (hs' : s ≤ 3/4) {p : PlanePoint}
    (hp : p ∈ (leftHook a c s t w delta hw hd ht hs hs').carrier) : p 0 ≤ a-99/100 := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [leftHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp0 := (hp 0).2
  fin_cases i <;>
    norm_num [leftHookRect, leftHookCoordinates, GlueGeom.routingRect] at hp0 <;>
    linarith only [hp0]

def verticalHookCoordinates (w delta : ℝ) : Fin 2 → Fin 4 → ℝ :=
  ![![-w, w, -2-delta, -199/200], ![-1/100, 1/100, -101/100, -99/100]]

def verticalHookRect (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) (i : Fin 2) : Rect :=
  GlueGeom.routingRect
    (a + verticalHookCoordinates w delta i 0) (a + verticalHookCoordinates w delta i 1)
    (c + verticalHookCoordinates w delta i 2) (c + verticalHookCoordinates w delta i 3)
    (by fin_cases i <;> norm_num [verticalHookCoordinates] <;> linarith only [hw])
    (by fin_cases i <;> norm_num [verticalHookCoordinates] <;> linarith only [hd])

theorem verticalHook_chain (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    BlockGeom.RectChain (List.ofFn (verticalHookRect a c w delta hw hd)) := by
  apply BlockGeom.RectChain.ofFn
  · omega
  · intro i hi
    refine ⟨0, by fin_cases i <;> norm_num at *, Or.inl ?_⟩
    rw [BlockGeom.rectOverlap_iff]
    intro j
    constructor <;> fin_cases i <;> fin_cases j <;>
      norm_num [verticalHookRect, verticalHookCoordinates, GlueGeom.routingRect] <;>
      linarith only [hw, hd]

def verticalHook (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) : Profile :=
  BlockGeom.profileOfChain _ (verticalHook_chain a c w delta hw hd)

@[simp] theorem verticalHook_rectangles (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    (verticalHook a c w delta hw hd).rectangles =
      List.ofFn (verticalHookRect a c w delta hw hd) := BlockGeom.profileOfChain_rectangles _ _

theorem verticalHook_contains_gate (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    (verticalHookRect a c w delta hw hd 1).closed ⊆ (verticalHook a c w delta hw hd).carrier := by
  intro p hp
  exact ⟨_, by rw [verticalHook_rectangles]; exact List.mem_ofFn.mpr ⟨1, rfl⟩, hp⟩

/-- This controls the entire upper half-plane, hence the complete upward strip. -/
theorem verticalHook_window (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (hw' : w ≤ 1/200) {p : PlanePoint}
    (hp : p ∈ (verticalHook a c w delta hw hd).carrier) (hy : c-1 ≤ p 1) :
    p ∈ (verticalHookRect a c w delta hw hd 1).closed := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [verticalHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  fin_cases i
  · have hp0 := hp 0
    have hp1 := hp 1
    norm_num [verticalHookRect, verticalHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    intro j
    constructor <;> fin_cases j <;>
      norm_num [verticalHookRect, verticalHookCoordinates, GlueGeom.routingRect] <;>
      linarith only [hp0.1, hp0.2, hp1.2, hy, hw']
  · exact hp

theorem verticalHook_envelope (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (hw' : w ≤ 1/200) {p : PlanePoint}
    (hp : p ∈ (verticalHook a c w delta hw hd).carrier) :
    (a-2 ≤ p 0 ∧ p 0 ≤ a+2 ∧ c-2 ≤ p 1 ∧ p 1 ≤ c+2) ∨
      (a-w ≤ p 0 ∧ p 0 ≤ a+w ∧ c-2-delta ≤ p 1 ∧ p 1 ≤ c-2) := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [verticalHook_rectangles] at hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  have hp0 := hp 0
  have hp1 := hp 1
  fin_cases i
  · norm_num [verticalHookRect, verticalHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    by_cases hy : c-2 ≤ p 1
    · left
      exact ⟨by linarith only [hp0.1, hw'], by linarith only [hp0.2, hw'], hy,
        by linarith only [hp1.2]⟩
    · right
      exact ⟨by linarith only [hp0.1], by linarith only [hp0.2],
        by linarith only [hp1.1], le_of_lt (lt_of_not_ge hy)⟩
  · norm_num [verticalHookRect, verticalHookCoordinates, GlueGeom.routingRect] at hp0 hp1
    left
    exact ⟨by linarith only [hp0.1], by linarith only [hp0.2],
      by linarith only [hp1.1], by linarith only [hp1.2]⟩

theorem verticalHook_overlaps_route (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (route : Profile)
    (hlead : (GlueGeom.routingRect (a-w) (a+w) (c-2-delta) (c-2)
      (by linarith) (by linarith)).closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (verticalHook a c w delta hw hd).carrier).Nonempty := by
  let entry := GlueGeom.routingRect (a-w) (a+w) (c-2-delta) (c-2)
    (by linarith) (by linarith)
  have hov : BlockGeom.RectOverlap entry (verticalHookRect a c w delta hw hd 0) := by
    rw [BlockGeom.rectOverlap_iff]
    intro j
    constructor <;> fin_cases j <;>
      norm_num [entry, verticalHookRect, verticalHookCoordinates, GlueGeom.routingRect] <;>
      linarith only [hw, hd]
  have hin : (verticalHookRect a c w delta hw hd 0).closed ⊆
      (verticalHook a c w delta hw hd).carrier := by
    intro p hp
    exact ⟨_, by rw [verticalHook_rectangles]; exact List.mem_ofFn.mpr ⟨0, rfl⟩, hp⟩
  obtain ⟨p, hp, hq⟩ := BlockGeom.rectOverlap_interior hov
  exact ⟨p, interior_mono hlead hp, interior_mono hin hq⟩

/- -/

section Hooks

variable {I L : Type*} [Fintype I] [DecidableEq I] [DecidableEq L]

def hookPieces (lab : I → L) (H : I → Profile) (a : L) : List Profile :=
  ((Finset.univ.filter fun i => lab i = a).toList).map H

theorem mem_hookPieces (lab : I → L) (H : I → Profile) (a : L) (p : Profile) :
    p ∈ hookPieces lab H a ↔ ∃ i, lab i = a ∧ H i = p := by
  simp [hookPieces]

def attachHooks (lab : I → L) (C : L → Profile) (H : I → Profile)
    (hmeet : ∀ i, (interior (C (lab i)).carrier ∩ interior (H i).carrier).Nonempty)
    (a : L) : Profile :=
  GlueGeom.attachProfiles (C a) (hookPieces lab H a) (by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := (mem_hookPieces lab H a p).mp hp
    simpa only [hi] using hmeet i)

theorem attachHooks_carrier (lab : I → L) (C : L → Profile) (H : I → Profile)
    (hmeet : ∀ i, (interior (C (lab i)).carrier ∩ interior (H i).carrier).Nonempty) (a : L) :
    (attachHooks lab C H hmeet a).carrier =
      (C a).carrier ∪ {p | ∃ i, lab i = a ∧ p ∈ (H i).carrier} := by
  unfold attachHooks
  rw [GlueGeom.attachProfiles_carrier]
  ext p
  simp only [Set.mem_union, Set.mem_setOf_eq, mem_hookPieces]
  aesop

theorem attachHooks_disjoint (lab : I → L) (C : L → Profile) (H : I → Profile)
    (hmeet : ∀ i, (interior (C (lab i)).carrier ∩ interior (H i).carrier).Nonempty)
    (lead O : I → Set PlanePoint) (hlead : ∀ i, lead i ⊆ (C (lab i)).carrier)
    (hbase : ∀ a b, a ≠ b → Disjoint (C a).carrier (C b).carrier)
    (hforeign : ∀ a i, a ≠ lab i → Disjoint (C a).carrier (O i))
    (hcontain : ∀ i, (H i).carrier ⊆ O i ∪ lead i)
    (hK : ∀ i j, lab i ≠ lab j → Disjoint (O i ∪ lead i) (O j ∪ lead j))
    (a b : L) (hab : a ≠ b) :
    Disjoint (attachHooks lab C H hmeet a).carrier (attachHooks lab C H hmeet b).carrier := by
  rw [Set.disjoint_left]
  intro p hp hq
  rw [attachHooks_carrier] at hp hq
  rcases hp with hp | ⟨i, hi, hpi⟩
  · rcases hq with hq | ⟨j, hj, hqj⟩
    · exact Set.disjoint_left.mp (hbase a b hab) hp hq
    · rcases hcontain j hqj with hqO | hqL
      · exact Set.disjoint_left.mp (hforeign a j (by simpa only [hj] using hab)) hp hqO
      · have hqC : p ∈ (C b).carrier := by simpa only [hj] using hlead j hqL
        exact Set.disjoint_left.mp (hbase a b hab) hp hqC
  · rcases hq with hq | ⟨j, hj, hqj⟩
    · rcases hcontain i hpi with hpO | hpL
      · exact Set.disjoint_left.mp (hforeign b i (by simpa only [hi] using hab.symm)) hq hpO
      · have hpC : p ∈ (C a).carrier := by simpa only [hi] using hlead i hpL
        exact Set.disjoint_left.mp (hbase a b hab) hpC hq
    · have hij : lab i ≠ lab j := by simpa only [hi, hj] using hab
      exact Set.disjoint_left.mp (hK i j hij) (hcontain i hpi) (hcontain j hqj)

theorem attachHooks_contains_gate (lab : I → L) (C : L → Profile) (H : I → Profile)
    (hmeet : ∀ i, (interior (C (lab i)).carrier ∩ interior (H i).carrier).Nonempty)
    (gate : I → Set PlanePoint) (hgate : ∀ i, gate i ⊆ (H i).carrier) (i : I) :
    gate i ⊆ (attachHooks lab C H hmeet (lab i)).carrier := by
  intro p hp
  rw [attachHooks_carrier]
  exact Or.inr ⟨i, rfl, hgate i hp⟩

/-- This is precisely the set-level content of U's ThroughOwnGate. -/
theorem attachHooks_through_actual_gate (lab : I → L) (C : L → Profile) (H : I → Profile)
    (hmeet : ∀ i, (interior (C (lab i)).carrier ∩ interior (H i).carrier).Nonempty)
    (window gate : I → Set PlanePoint)
    (hclear : ∀ a i, Disjoint (C a).carrier (window i))
    (hown : ∀ i p, p ∈ (H i).carrier → p ∈ window i → p ∈ gate i)
    (hother : ∀ i j, i ≠ j → Disjoint (H i).carrier (window j)) (a : L) (i : I) :
    ∀ p ∈ (attachHooks lab C H hmeet a).carrier, p ∈ window i → a = lab i ∧ p ∈ gate i := by
  intro p hp hw
  rw [attachHooks_carrier] at hp
  rcases hp with hp | ⟨j, hj, hpj⟩
  · exact False.elim (Set.disjoint_left.mp (hclear a i) hp hw)
  · by_cases hji : j = i
    · subst j
      exact ⟨hj.symm, hown i p hpj hw⟩
    · exact False.elim (Set.disjoint_left.mp (hother j i hji) hpj hw)

theorem attachHooks_subset (lab : I → L) (C : L → Profile) (H : I → Profile)
    (hmeet : ∀ i, (interior (C (lab i)).carrier ∩ interior (H i).carrier).Nonempty)
    (S : Set PlanePoint) (hC : ∀ a, (C a).carrier ⊆ S)
    (hH : ∀ i, (H i).carrier ⊆ S) (a : L) : (attachHooks lab C H hmeet a).carrier ⊆ S := by
  intro p hp
  rw [attachHooks_carrier] at hp
  rcases hp with hp | ⟨i, _, hp⟩
  · exact hC a hp
  · exact hH i hp

end Hooks

theorem hooks_disjoint_other_windows {I : Type*} (H : I → Profile)
    (O lead window : I → Set PlanePoint)
    (hcontain : ∀ i, (H i).carrier ⊆ O i ∪ lead i) (hwindow : ∀ i, window i ⊆ O i)
    (hKall : ∀ i j, i ≠ j → Disjoint (O i ∪ lead i) (O j ∪ lead j)) :
    ∀ i j, i ≠ j → Disjoint (H i).carrier (window j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hp hw
  exact Set.disjoint_left.mp (hKall i j hij) (hcontain i hp) (Or.inl (hwindow j hw))

theorem base_disjoint_actual_window {I L : Type*} (C : L → Profile)
    (O virtualGate window : I → Set PlanePoint) (hwindow : ∀ i, window i ⊆ O i)
    (hentry : ∀ a i p, p ∈ (C a).carrier → p ∈ O i → p ∈ virtualGate i)
    (hgateClear : ∀ i, Disjoint (virtualGate i) (window i)) :
    ∀ a i, Disjoint (C a).carrier (window i) := by
  intro a i
  rw [Set.disjoint_left]
  intro p hp hw
  exact Set.disjoint_left.mp (hgateClear i) (hentry a i p hp (hwindow i hw)) hw

/-! ## Whole terminal regions, including distinct terminals with equal labels -/


end
end GlueRoutingApp
end Conj1

