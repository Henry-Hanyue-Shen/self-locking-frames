import Mathlib
import Conj1.BlockTwoNormalCyclePorts
import Conj1.BlockGeomProfileJoin

/- -/

namespace Conj1.BlockTwoNormalCycle.Profiles

noncomputable section

open BlockTwoNormal BlockGeom

inductive PortKind where
  | t | u | key
  deriving DecidableEq

def port : PortKind → (h : ℝ) → 0 < h → List Rect
  | .t, h, hh => tPort h hh
  | .u, h, hh => uPort h hh
  | .key, h, hh => keyPort h hh

def barLo : PortKind → ℝ → ℝ
  | .t, h => 10 * h
  | .u, _ => 0
  | .key, _ => 0

def barHi : PortKind → ℝ → ℝ
  | .t, h => 11 * h
  | .u, h => h
  | .key, h => h

def barRight : PortKind → ℝ → ℝ
  | .t, h => 3 * h
  | .u, h => 3 * h
  | .key, _ => 3 / 5

theorem bar_positive (k : PortKind) (h : ℝ) (hh : 0 < h) :
    barLo k h < barHi k h := by
  cases k <;> simp only [barLo, barHi] <;> linarith

theorem port_chain (k : PortKind) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    RectChain (port k h hh) := by
  cases k with
  | t => exact Ports.t_chain h hh
  | u => exact Ports.u_chain h hh
  | key => exact Ports.key_chain h hh hs

def baseRects (k : PortKind) (b Z h : ℝ) (hh : 0 < h) : List Rect :=
  (port k h hh).map (Ports.shiftRect (pp b Z))

def baseProfile (k : PortKind) (b Z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Profile :=
  Ports.shiftProfile (pp b Z) (port k h hh) (port_chain k h hh hs)

@[simp] theorem baseProfile_rectangles (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    (baseProfile k b Z h hh hs).rectangles = baseRects k b Z h hh := by
  simp [baseProfile, baseRects]

@[simp] theorem baseProfile_carrier (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    (baseProfile k b Z h hh hs).carrier = profileSet (baseRects k b Z h hh) := by
  unfold Profile.carrier
  rw [baseProfile_rectangles]

def mainBar (k : PortKind) (b Z h : ℝ) (hh : 0 < h) : Rect :=
  Ports.shiftRect (pp b Z)
    (BlockTwoNormal.rectangle (-3*h) (barRight k h) (barLo k h) (barHi k h)
      (by cases k <;> simp only [barRight] <;> linarith)
      (bar_positive k h hh))

theorem mainBar_mem (k : PortKind) (b Z h : ℝ) (hh : 0 < h) :
    mainBar k b Z h hh ∈ baseRects k b Z h hh := by
  cases k <;> simp [mainBar, baseRects, port, barRight, barLo, barHi,
    tPort, uPort, keyPort]

/-- The redundant key extension is intentional and stored literally. -/
def xExtension (k : PortKind) (b Z h : ℝ) (hh : 0 < h) : Rect :=
  BlockTwoNormal.rectangle b (b + 3/5) (Z + barLo k h) (Z + barHi k h)
    (by linarith) (by have := bar_positive k h hh; linarith)

def xConnector (b Z : ℝ) : Rect :=
  BlockTwoNormal.rectangle (b + 1/2) (b + 1) (Z - 1/10) (Z + 1/10)
    (by linarith) (by linarith)

/-- The exact full gate requested of the routing core. -/
def xGate (b Z : ℝ) : Rect :=
  BlockTwoNormal.rectangle (b + 1/2) (b + 11/10) (Z - 1/20) (Z + 1/20)
    (by linarith) (by linarith)

def xWindow (b Z : ℝ) : Rect :=
  BlockTwoNormal.rectangle (b - 1) (b + 1) (Z - 1) (Z + 1)
    (by linarith) (by linarith)

theorem rect_closed_iff (r : Rect) (p : PlanePoint) :
    p ∈ r.closed ↔
      r.lo 0 ≤ p 0 ∧ p 0 ≤ r.hi 0 ∧ r.lo 1 ≤ p 1 ∧ p 1 ≤ r.hi 1 := by
  constructor
  · intro hp
    exact ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩ j
    fin_cases j
    · exact ⟨h₀, h₁⟩
    · exact ⟨h₂, h₃⟩

theorem rect_interior_iff (r : Rect) (p : PlanePoint) :
    p ∈ interior r.closed ↔
      r.lo 0 < p 0 ∧ p 0 < r.hi 0 ∧ r.lo 1 < p 1 ∧ p 1 < r.hi 1 := by
  rw [rect_mem_interior]
  constructor
  · intro hp
    exact ⟨(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩ j
    fin_cases j
    · exact ⟨h₀, h₁⟩
    · exact ⟨h₂, h₃⟩

theorem mainBar_extension_join (k : PortKind) (b Z h : ℝ) (hh : 0 < h) :
    RectJoin (mainBar k b Z h hh) (xExtension k b Z h hh) := by
  apply RectJoin.of_overlap
  intro j
  cases k <;> fin_cases j <;>
    norm_num [mainBar, Ports.shiftRect, pp, BlockTwoNormal.rectangle, xExtension,
      barRight, barLo, barHi] <;> (repeat' constructor) <;> linarith

theorem extension_connector_join (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    RectJoin (xExtension k b Z h hh) (xConnector b Z) := by
  apply RectJoin.of_overlap
  intro j
  cases k <;> fin_cases j <;>
    norm_num [BlockTwoNormal.rectangle, xExtension, xConnector, barLo, barHi] <;>
    (repeat' constructor) <;> linarith

def xRects (k : PortKind) (b Z h : ℝ) (hh : 0 < h) : List Rect :=
  (baseRects k b Z h hh ++ [xExtension k b Z h hh]) ++ [xConnector b Z]

theorem x_chain (k : PortKind) (b Z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    RectChain (xRects k b Z h hh) := by
  have hb : RectChain (baseRects k b Z h hh) :=
    Ports.shiftRect_chain (pp b Z) (port_chain k h hh hs)
  have he := RectChain.append hb (xExtension k b Z h hh)
    ⟨mainBar k b Z h hh, mainBar_mem k b Z h hh,
      mainBar_extension_join k b Z h hh⟩
  exact RectChain.append he (xConnector b Z)
    ⟨xExtension k b Z h hh, by simp, extension_connector_join k b Z h hh hs⟩

def xProfile (k : PortKind) (b Z h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Profile :=
  profileOfChain (xRects k b Z h hh) (x_chain k b Z h hh hs)

@[simp] theorem xProfile_rectangles (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    (xProfile k b Z h hh hs).rectangles = xRects k b Z h hh := by
  simp [xProfile]

@[simp] theorem xProfile_carrier (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    (xProfile k b Z h hh hs).carrier =
      (profileSet (baseRects k b Z h hh) ∪ (xExtension k b Z h hh).closed) ∪
        (xConnector b Z).closed := by
  simp only [xProfile, profileOfChain_carrier, xRects,
    GlueGeom.profileSet_append, profileSet_single]

theorem xProfile_rectangle_mem_iff (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (r : Rect) :
    r ∈ (xProfile k b Z h hh hs).rectangles ↔
      (r ∈ baseRects k b Z h hh ∨ r = xExtension k b Z h hh) ∨
        r = xConnector b Z := by
  rw [xProfile_rectangles]
  simp only [xRects, List.mem_append, List.mem_singleton]

theorem baseRects_subset_xRects (k : PortKind) (b Z h : ℝ) (hh : 0 < h) :
    baseRects k b Z h hh ⊆ xRects k b Z h hh := by
  intro r hr
  simp only [xRects, List.mem_append, List.mem_singleton]
  exact Or.inl (Or.inl hr)

theorem port_bounds (k : PortKind) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    {p : PlanePoint} (hp : p ∈ profileSet (port k h hh)) :
    -3*h ≤ p 0 ∧ p 0 ≤ 3/5 ∧ -h ≤ p 1 ∧ p 1 ≤ 11*h := by
  obtain ⟨r, hr, hp⟩ := hp
  cases k with
  | t =>
    simp only [port, tPort, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals
      have h₀ := hp 0
      have h₁ := hp 1
      norm_num [BlockTwoNormal.rectangle] at h₀ h₁
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  | u =>
    simp only [port, uPort, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals
      have h₀ := hp 0
      have h₁ := hp 1
      norm_num [BlockTwoNormal.rectangle] at h₀ h₁
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  | key =>
    simp only [port, keyPort, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals
      have h₀ := hp 0
      have h₁ := hp 1
      norm_num [BlockTwoNormal.rectangle] at h₀ h₁
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem base_bounds (k : PortKind) (b Z h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    {p : PlanePoint} (hp : p ∈ profileSet (baseRects k b Z h hh)) :
    b - 3*h ≤ p 0 ∧ p 0 ≤ b + 3/5 ∧ Z - h ≤ p 1 ∧ p 1 ≤ Z + 11*h := by
  obtain ⟨r₀, hr₀, hp₀⟩ := hp
  change r₀ ∈ (port k h hh).map (Ports.shiftRect (pp b Z)) at hr₀
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr₀
  have hb := port_bounds k h hh hs
    (show p - pp b Z ∈ profileSet (port k h hh) from
      ⟨r, hr, (Ports.shiftRect_closed (pp b Z) r p).mp hp₀⟩)
  norm_num [pp, Pi.sub_apply] at hb
  exact ⟨by linarith [hb.1], by linarith [hb.2.1],
    by linarith [hb.2.2.1], by linarith [hb.2.2.2]⟩

theorem xProfile_subset_window (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    (xProfile k b Z h hh hs).carrier ⊆ (xWindow b Z).closed := by
  intro p hp
  rw [xProfile_carrier] at hp
  apply (rect_closed_iff _ _).mpr
  norm_num [xWindow, BlockTwoNormal.rectangle]
  rcases hp with (hp | hp) | hp
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := base_bounds k b Z h hh hs hp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hx := (rect_closed_iff _ _).mp hp
    cases k <;> norm_num [xExtension, BlockTwoNormal.rectangle, barLo, barHi] at hx <;>
      rcases hx with ⟨h₀, h₁, h₂, h₃⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hx := (rect_closed_iff _ _).mp hp
    norm_num [xConnector, BlockTwoNormal.rectangle] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2.1],
      by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩

theorem extension_in_slab (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) {p : PlanePoint}
    (hb : |p 0 - b| ≤ h) (hp : p ∈ (xExtension k b Z h hh).closed) :
    p ∈ (mainBar k b Z h hh).closed := by
  obtain ⟨hb₀, hb₁⟩ := abs_le.mp hb
  have hx := (rect_closed_iff _ _).mp hp
  apply (rect_closed_iff _ _).mpr
  cases k <;>
    norm_num [xExtension, mainBar, BlockTwoNormal.rectangle, Ports.shiftRect, pp,
      barLo, barHi, barRight] at hx ⊢ <;>
    rcases hx with ⟨h₀, h₁, h₂, h₃⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem connector_outside_slab (b Z h : ℝ) (hs : h < 1/1000)
    {p : PlanePoint} (hb : |p 0 - b| ≤ h) : p ∉ (xConnector b Z).closed := by
  intro hp
  have hx := ((rect_closed_iff _ _).mp hp).1
  norm_num [xConnector, BlockTwoNormal.rectangle] at hx
  have hu := (abs_le.mp hb).2
  linarith

/-- Exact equality of CLOSED material in the other plate's narrow slab. -/
theorem xProfile_mem_slab_iff (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) {p : PlanePoint} (hb : |p 0 - b| ≤ h) :
    p ∈ (xProfile k b Z h hh hs).carrier ↔ p ∈ profileSet (baseRects k b Z h hh) := by
  rw [xProfile_carrier]
  constructor
  · rintro ((hp | hp) | hp)
    · exact hp
    · exact ⟨mainBar k b Z h hh, mainBar_mem k b Z h hh,
        extension_in_slab k b Z h hh hs hb hp⟩
    · exact (connector_outside_slab b Z h hs hb hp).elim
  · intro hp
    exact Or.inl (Or.inl hp)

/-- Open constituent material, deliberately distinct from interior(profileSet). -/
def openMaterial (rs : List Rect) : Set PlanePoint :=
  {p | ∃ r ∈ rs, p ∈ interior r.closed}

theorem extension_open_in_slab (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) {p : PlanePoint}
    (hb : |p 0 - b| < h) (hp : p ∈ interior (xExtension k b Z h hh).closed) :
    p ∈ interior (mainBar k b Z h hh).closed := by
  obtain ⟨hb₀, hb₁⟩ := abs_lt.mp hb
  have hx := (rect_interior_iff _ _).mp hp
  apply (rect_interior_iff _ _).mpr
  cases k <;>
    norm_num [xExtension, mainBar, BlockTwoNormal.rectangle, Ports.shiftRect, pp,
      barLo, barHi, barRight] at hx ⊢ <;>
    rcases hx with ⟨h₀, h₁, h₂, h₃⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The rectangle-by-rectangle reduction required for open-box collisions. -/
theorem x_rectangle_open_reduces (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) {p : PlanePoint} {r : Rect}
    (hr : r ∈ (xProfile k b Z h hh hs).rectangles)
    (hp : p ∈ interior r.closed) (hb : |p 0 - b| < h) :
    ∃ s ∈ baseRects k b Z h hh, p ∈ interior s.closed := by
  rw [xProfile_rectangles] at hr
  simp only [xRects, List.mem_append, List.mem_singleton] at hr
  rcases hr with (hr | rfl) | rfl
  · exact ⟨r, hr, hp⟩
  · exact ⟨mainBar k b Z h hh, mainBar_mem k b Z h hh,
      extension_open_in_slab k b Z h hh hs hb hp⟩
  · exact (connector_outside_slab b Z h hs (le_of_lt hb) (interior_subset hp)).elim

theorem xProfile_open_slab_iff (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) {p : PlanePoint} (hb : |p 0 - b| < h) :
    p ∈ openMaterial (xProfile k b Z h hh hs).rectangles ↔
      p ∈ openMaterial (baseRects k b Z h hh) := by
  constructor
  · rintro ⟨r, hr, hp⟩
    exact x_rectangle_open_reduces k b Z h hh hs hr hp hb
  · rintro ⟨r, hr, hp⟩
    refine ⟨r, ?_, hp⟩
    rw [xProfile_rectangles]
    exact baseRects_subset_xRects k b Z h hh hr

theorem connector_gate_overlap (b Z : ℝ) :
    (interior (xConnector b Z).closed ∩ interior (xGate b Z).closed).Nonempty := by
  refine ⟨pp (b + 3/4) Z, ?_, ?_⟩ <;>
    apply (rect_interior_iff _ _).mpr <;>
    norm_num [xConnector, xGate, BlockTwoNormal.rectangle, pp] <;>
    (repeat' constructor) <;> linarith

theorem xProfile_gate_overlap (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    (interior (xProfile k b Z h hh hs).carrier ∩
      interior (xGate b Z).closed).Nonempty := by
  obtain ⟨p, hp, hg⟩ := connector_gate_overlap b Z
  refine ⟨p, interior_mono ?_ hp, hg⟩
  intro q hq
  rw [xProfile_carrier]
  exact Or.inr hq

/-- Containment of the full gate suffices to attach to an actual core. -/
theorem actualCore_overlap (core : Profile) (k : PortKind) (b Z h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000)
    (hgate : (xGate b Z).closed ⊆ core.carrier) :
    (interior core.carrier ∩ interior (xProfile k b Z h hh hs).carrier).Nonempty := by
  obtain ⟨p, hp, hg⟩ := xProfile_gate_overlap k b Z h hh hs
  exact ⟨p, interior_mono hgate hg, hp⟩

structure XSlot where
  kind : PortKind
  b : ℝ
  Z : ℝ

def XSlot.piece (s : XSlot) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) : Profile :=
  xProfile s.kind s.b s.Z h hh hs

def XSlot.rects (s : XSlot) (h : ℝ) (hh : 0 < h) : List Rect :=
  xRects s.kind s.b s.Z h hh

theorem actualCore_star_attach (core : Profile) (slots : List XSlot)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgates : ∀ s ∈ slots, (xGate s.b s.Z).closed ⊆ core.carrier) :
    ∀ p ∈ slots.map (fun s => s.piece h hh hs),
      (interior core.carrier ∩ interior p.carrier).Nonempty := by
  intro p hp
  obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hp
  exact actualCore_overlap core s.kind s.b s.Z h hh hs (hgates s hs')

/-- Conditional only on a specified actual routing core and full gate inclusion. -/
def xFullProfile (core : Profile) (slots : List XSlot)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgates : ∀ s ∈ slots, (xGate s.b s.Z).closed ⊆ core.carrier) : Profile :=
  mergeStarProfiles core (slots.map (fun s => s.piece h hh hs))
    (actualCore_star_attach core slots h hh hs hgates)

@[simp] theorem xFullProfile_rectangles (core : Profile) (slots : List XSlot)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgates : ∀ s ∈ slots, (xGate s.b s.Z).closed ⊆ core.carrier) :
    (xFullProfile core slots h hh hs hgates).rectangles =
      core.rectangles ++ slots.flatMap (fun s => s.rects h hh) := by
  simp [xFullProfile, XSlot.piece, XSlot.rects, List.flatMap_map]

@[simp] theorem xFullProfile_carrier (core : Profile) (slots : List XSlot)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgates : ∀ s ∈ slots, (xGate s.b s.Z).closed ⊆ core.carrier) :
    (xFullProfile core slots h hh hs hgates).carrier =
      core.carrier ∪ {p | ∃ s ∈ slots, p ∈ (s.piece h hh hs).carrier} := by
  rw [xFullProfile, mergeStarProfiles_carrier]
  ext p
  simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_map]
  constructor
  · rintro (hp | ⟨q, ⟨s, hs', rfl⟩, hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨s, hs', hp⟩
  · rintro (hp | ⟨s, hs', hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨s.piece h hh hs, ⟨s, hs', rfl⟩, hp⟩

/-- Literal rectangle correspondence, including any repetitions. -/
theorem xFullProfile_rectangle_mem_iff (core : Profile) (slots : List XSlot)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgates : ∀ s ∈ slots, (xGate s.b s.Z).closed ⊆ core.carrier) (r : Rect) :
    r ∈ (xFullProfile core slots h hh hs hgates).rectangles ↔
      r ∈ core.rectangles ∨ ∃ s ∈ slots, r ∈ s.rects h hh := by
  rw [xFullProfile_rectangles]
  simp only [List.mem_append, List.mem_flatMap]

theorem xFullProfile_openMaterial_iff (core : Profile) (slots : List XSlot)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hgates : ∀ s ∈ slots, (xGate s.b s.Z).closed ⊆ core.carrier) (p : PlanePoint) :
    p ∈ openMaterial (xFullProfile core slots h hh hs hgates).rectangles ↔
      p ∈ openMaterial core.rectangles ∨
        ∃ s ∈ slots, p ∈ openMaterial (s.rects h hh) := by
  constructor
  · rintro ⟨r, hr, hp⟩
    rcases (xFullProfile_rectangle_mem_iff core slots h hh hs hgates r).mp hr with
      hr | ⟨s, hs', hr⟩
    · exact Or.inl ⟨r, hr, hp⟩
    · exact Or.inr ⟨s, hs', r, hr, hp⟩
  · rintro (⟨r, hr, hp⟩ | ⟨s, hs', r, hr, hp⟩)
    · exact ⟨r, (xFullProfile_rectangle_mem_iff core slots h hh hs hgates r).mpr
        (Or.inl hr), hp⟩
    · exact ⟨r, (xFullProfile_rectangle_mem_iff core slots h hh hs hgates r).mpr
        (Or.inr ⟨s, hs', hr⟩), hp⟩

#print axioms xProfile
#print axioms xProfile_subset_window
#print axioms xProfile_mem_slab_iff
#print axioms x_rectangle_open_reduces
#print axioms xFullProfile
#print axioms xFullProfile_rectangles

end
end Conj1.BlockTwoNormalCycle.Profiles
