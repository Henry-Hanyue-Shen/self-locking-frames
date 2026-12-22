import Mathlib
import Conj1.BlockTwoNormalCyclePorts
import Conj1.BlockTwoNormalCycleCoordinates
import Conj1.BlockTwoNormalCycleAssembly

/- -/

namespace Conj1.BlockTwoNormalCycle.YProfiles

noncomputable section

open BlockGeom BlockTwoNormal

def ordinaryPort (early : Bool) (h : ℝ) (hh : 0 < h) : List Rect :=
  if early then tPort h hh else uPort h hh

theorem ordinary_chain (early : Bool) (h : ℝ) (hh : 0 < h) :
    RectChain (ordinaryPort early h hh) := by
  cases early
  · exact Ports.u_chain h hh
  · exact Ports.t_chain h hh

def mainLo (early : Bool) (h : ℝ) : ℝ := if early then 10*h else 0
def mainHi (early : Bool) (h : ℝ) : ℝ := if early then 11*h else h

theorem main_positive (early : Bool) (h : ℝ) (hh : 0 < h) :
    mainLo early h < mainHi early h := by
  cases early <;> simp only [mainLo, mainHi, Bool.false_eq_true, if_false, if_true] <;>
    linarith

def ordinaryBase (o : Point) (h : ℝ) (hh : 0 < h) (early : Bool) : Plate :=
  Ports.portPlate o .y h hh (ordinaryPort early h hh) (ordinary_chain early h hh)

def mainRect (o : Point) (h : ℝ) (hh : 0 < h) (early : Bool) : Rect :=
  Ports.shiftRect (Axis.y.project o)
    (BlockTwoNormal.rectangle (-3*h) (3*h) (mainLo early h) (mainHi early h)
      (by linarith) (main_positive early h hh))

theorem mainRect_mem (o : Point) (h : ℝ) (hh : 0 < h) (early : Bool) :
    mainRect o h hh early ∈ (ordinaryBase o h hh early).profile.rectangles := by
  cases early <;>
    simp [mainRect, ordinaryBase, Ports.portPlate, ordinaryPort,
      mainLo, mainHi, tPort, uPort]

/-- The extension is actual material, including its left endpoint. -/
def leftBar (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < o .x - h)
    (early : Bool) : Rect :=
  BlockTwoNormal.rectangle L (o .x) (o .z + mainLo early h) (o .z + mainHi early h)
    (by linarith) (by have := main_positive early h hh; linarith)

theorem main_left_join (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) :
    RectJoin (mainRect o h hh early) (leftBar o L h hh hL early) := by
  apply RectJoin.of_overlap
  intro j
  cases early <;> fin_cases j <;>
    norm_num [mainRect, leftBar, Ports.shiftRect, BlockTwoNormal.rectangle,
      Axis.project, Axis.tangent, mainLo, mainHi] <;>
    (repeat' constructor) <;> linarith

def ordinaryRects (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) : List Rect :=
  (ordinaryBase o h hh early).profile.rectangles ++ [leftBar o L h hh hL early]

theorem ordinary_full_chain (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) :
    RectChain (ordinaryRects o L h hh hL early) := by
  have hb : RectChain (ordinaryBase o h hh early).profile.rectangles := by
    simpa only [ordinaryBase, Ports.portPlate, Ports.shiftProfile_rectangles] using
      Ports.shiftRect_chain (Axis.y.project o) (ordinary_chain early h hh)
  exact RectChain.append hb (leftBar o L h hh hL early)
    ⟨mainRect o h hh early, mainRect_mem o h hh early,
      main_left_join o L h hh hL early⟩

def ordinaryProfile (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) : Profile :=
  profileOfChain (ordinaryRects o L h hh hL early)
    (ordinary_full_chain o L h hh hL early)

@[simp] theorem ordinaryProfile_rectangles (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) :
    (ordinaryProfile o L h hh hL early).rectangles = ordinaryRects o L h hh hL early := by
  simp [ordinaryProfile]

@[simp] theorem ordinaryProfile_carrier (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) :
    (ordinaryProfile o L h hh hL early).carrier =
      (ordinaryBase o h hh early).profile.carrier ∪ (leftBar o L h hh hL early).closed := by
  change profileSet (ordinaryProfile o L h hh hL early).rectangles =
    profileSet (ordinaryBase o h hh early).profile.rectangles ∪
      (leftBar o L h hh hL early).closed
  rw [ordinaryProfile_rectangles, ordinaryRects,
    GlueGeom.profileSet_append, profileSet_single]

theorem ordinaryBase_height (o : Point) (h : ℝ) (hh : 0 < h) (early : Bool)
    {p : PlanePoint} (hp : p ∈ (ordinaryBase o h hh early).profile.carrier) :
    o .z ≤ p 1 ∧ p 1 ≤ o .z + 11*h := by
  change p ∈ (Ports.shiftProfile (Axis.y.project o) (ordinaryPort early h hh)
    (ordinary_chain early h hh)).carrier at hp
  rw [Ports.mem_shiftProfile_carrier] at hp
  obtain ⟨r, hr, hp⟩ := hp
  cases early <;>
    simp only [ordinaryPort, Bool.false_eq_true, if_false, if_true,
      tPort, uPort, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    all_goals
      have hz := hp 1
      norm_num [BlockTwoNormal.rectangle, Axis.project, Axis.tangent, Pi.sub_apply] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · rcases hr with rfl | rfl | rfl | rfl
    all_goals
      have hz := hp 1
      norm_num [BlockTwoNormal.rectangle, Axis.project, Axis.tangent, Pi.sub_apply] at hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

theorem ordinaryProfile_height (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) {p : PlanePoint}
    (hp : p ∈ (ordinaryProfile o L h hh hL early).carrier) :
    o .z ≤ p 1 ∧ p 1 ≤ o .z + 11*h := by
  rw [ordinaryProfile_carrier] at hp
  rcases hp with hp | hp
  · exact ordinaryBase_height o h hh early hp
  · have hz := hp 1
    cases early <;> norm_num [leftBar, BlockTwoNormal.rectangle, mainLo, mainHi] at hz <;>
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

def keyBase (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < o .x - h) : Plate :=
  Ports.hostPlate o (L - o .x) h hh (by linarith)

def keyLink (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < o .x - h) : Rect :=
  Ports.shiftRect (Axis.y.project o) (Ports.hostRect (L-o .x) h hh (by linarith) 3)

theorem keyLink_mem (o : Point) (L h : ℝ) (hh : 0 < h) (hL : L < o .x - h) :
    keyLink o L h hh hL ∈ (keyBase o L h hh hL).profile.rectangles := by
  simp [keyLink, keyBase, Ports.hostPlate, Ports.portPlate,
    Ports.hostRect, keyHostPort]

theorem keyBase_height (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) {p : PlanePoint}
    (hp : p ∈ (keyBase o L h hh hL).profile.carrier) :
    o .z - h ≤ p 1 ∧ p 1 ≤ o .z + 2*h := by
  simp only [keyBase, Ports.hostPlate, Ports.portPlate] at hp
  rw [Ports.mem_shiftProfile_carrier] at hp
  obtain ⟨r, hr, hp⟩ := hp
  simp only [keyHostPort, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals
    have hz := hp 1
    norm_num [BlockTwoNormal.rectangle, Axis.project, Axis.tangent, Pi.sub_apply] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The added left bar only repeats the main bar inside the incident X slab.
This is a constituent-interior statement, as required for Collision. -/
theorem leftBar_open_in_slab (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) {p : PlanePoint}
    (hx : |p 0 - o .x| < h) (hp : p ∈ interior (leftBar o L h hh hL early).closed) :
    p ∈ interior (mainRect o h hh early).closed := by
  rw [rect_mem_interior] at hp ⊢
  have hpx := abs_lt.mp hx
  have hpz := hp 1
  intro j
  cases early <;> fin_cases j <;>
    norm_num [leftBar, mainRect, Ports.shiftRect, BlockTwoNormal.rectangle,
      Axis.project, Axis.tangent, mainLo, mainHi] at hpz ⊢ <;>
    constructor <;> linarith [hpx.1, hpx.2]

theorem ordinary_open_reduces (o : Point) (L h : ℝ) (hh : 0 < h)
    (hL : L < o .x - h) (early : Bool) {p : PlanePoint} {r : Rect}
    (hr : r ∈ (ordinaryProfile o L h hh hL early).rectangles)
    (hp : p ∈ interior r.closed) (hx : |p 0 - o .x| < h) :
    ∃ s ∈ (ordinaryBase o h hh early).profile.rectangles, p ∈ interior s.closed := by
  rw [ordinaryProfile_rectangles] at hr
  simp only [ordinaryRects, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · exact ⟨r, hr, hp⟩
  · exact ⟨mainRect o h hh early, mainRect_mem o h hh early,
      leftBar_open_in_slab o L h hh hL early hx hp⟩

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

def origin (frame : EndpointFrame V) (i j : V) : Point :=
  Gadgets.xyz (frame.rectangle i).support (frame.rectangle j).support
    (Coordinates.portHeight i j)

def early {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K) (i j : V) : Bool :=
  decide (c.order.rank j < c.order.rank i)

theorem left_gap (frame : EndpointFrame V) (h : ℝ) (hs : h < 1/1000) (i j : V) :
    GlueGeom.globalCut frame < origin frame i j .x - h :=
  Coordinates.rear_extension_positive frame hs i

def localPlate (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) : Plate :=
  if i = K then keyBase (origin frame i j) (GlueGeom.globalCut frame) h hh
    (left_gap frame h hs i j)
  else ordinaryBase (origin frame i j) h hh (early c i j)

def piece (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) : Profile :=
  if i = K then (keyBase (origin frame i j) (GlueGeom.globalCut frame) h hh
    (left_gap frame h hs i j)).profile
  else ordinaryProfile (origin frame i j) (GlueGeom.globalCut frame) h hh
    (left_gap frame h hs i j) (early c i j)

def link (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) : Rect :=
  if i = K then keyLink (origin frame i j) (GlueGeom.globalCut frame) h hh
    (left_gap frame h hs i j)
  else leftBar (origin frame i j) (GlueGeom.globalCut frame) h hh
    (left_gap frame h hs i j) (early c i j)

theorem link_mem (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) :
    link frame K c h hh hs i j ∈ (piece frame K c h hh hs i j).rectangles := by
  by_cases hi : i = K
  · simp only [piece, link, if_pos hi]
    exact keyLink_mem _ _ _ _ _
  · simp [piece, link, hi, ordinaryRects]

theorem local_rectangles_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) :
    (localPlate frame K c h hh hs i j).profile.rectangles ⊆
      (piece frame K c h hh hs i j).rectangles := by
  by_cases hi : i = K
  · simp only [localPlate, piece, if_pos hi]
    exact List.Subset.refl _
  · intro r hr
    simpa only [localPlate, piece, if_neg hi, ordinaryProfile_rectangles,
      ordinaryRects, List.mem_append, List.mem_singleton] using (Or.inl hr :
        r ∈ (localPlate frame K c h hh hs i j).profile.rectangles ∨
          r = leftBar (origin frame i j) (GlueGeom.globalCut frame) h hh
            (left_gap frame h hs i j) (early c i j))

theorem piece_height (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) {p : PlanePoint}
    (hp : p ∈ (piece frame K c h hh hs i j).carrier) :
    Coordinates.portHeight i j - h ≤ p 1 ∧
      p 1 ≤ Coordinates.portHeight i j + 11*h := by
  by_cases hi : i = K
  · simp only [piece, if_pos hi] at hp
    have hb := keyBase_height _ _ _ _ _ hp
    change Coordinates.portHeight i j - h ≤ p 1 ∧
      p 1 ≤ Coordinates.portHeight i j + 2*h at hb
    exact ⟨hb.1, by linarith [hb.2]⟩
  · simp only [piece, if_neg hi] at hp
    have hb := ordinaryProfile_height _ _ _ _ _ _ hp
    change Coordinates.portHeight i j ≤ p 1 ∧
      p 1 ≤ Coordinates.portHeight i j + 11*h at hb
    exact ⟨by linarith [hb.1], hb.2⟩

def incident (frame : EndpointFrame V) (j : V) : List V := by
  classical
  exact (Finset.univ.filter (fun i => frame.graph.Adj i j ∧
    (frame.rectangle i).normal = .x)).toList

@[simp] theorem mem_incident (frame : EndpointFrame V) (i j : V) :
    i ∈ incident frame j ↔ frame.graph.Adj i j ∧ (frame.rectangle i).normal = .x := by
  classical
  simp [incident]

theorem incident_of_adj (frame : EndpointFrame V)
    (hn : ∀ v, (frame.rectangle v).normal = .x ∨ (frame.rectangle v).normal = .y)
    {i j : V} (hj : (frame.rectangle j).normal = .y) (hij : frame.graph.Adj i j) :
    i ∈ incident frame j := by
  apply (mem_incident frame i j).mpr
  refine ⟨hij, ?_⟩
  rcases hn i with hi | hi
  · exact hi
  · exact (((frame.adjacency i j).mp hij).1 (hi.trans hj.symm)).elim

def spine (frame : EndpointFrame V) (j : V) : Rect :=
  BlockTwoNormal.rectangle (GlueGeom.globalCut frame) (GlueGeom.globalCut frame + 1/10)
    (Coordinates.bandLo (Coordinates.index j)) (Coordinates.bandHi (Coordinates.index j))
    (by linarith) (Coordinates.band_positive _)

theorem spine_link_overlap (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) :
    RectOverlap (spine frame j) (link frame K c h hh hs i j) := by
  apply (rectOverlap_iff _ _).mpr
  intro q
  have hrear := Coordinates.rear_spine_behind frame hs i
  have hband := Coordinates.cell_in_band (Coordinates.index i) (Coordinates.index j)
  change Coordinates.bandLo (Coordinates.index j) ≤ Coordinates.portHeight i j - 1 ∧
    Coordinates.portHeight i j + 1 ≤ Coordinates.bandHi (Coordinates.index j) at hband
  by_cases hi : i = K
  · fin_cases q <;>
      norm_num [spine, link, if_pos hi, keyLink, Ports.shiftRect, Ports.hostRect,
        keyHostPort, BlockTwoNormal.rectangle, origin, Gadgets.xyz, Axis.project, Axis.tangent] <;>
      (repeat' constructor) <;> linarith [hband.1, hband.2]
  · cases he : early c i j <;> fin_cases q <;>
      norm_num [spine, link, if_neg hi, leftBar, he, mainLo, mainHi,
        BlockTwoNormal.rectangle, origin, Gadgets.xyz] <;>
      (repeat' constructor) <;> linarith [hband.1, hband.2]

theorem spine_piece_overlap (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) :
    (interior (GlueGeom.rectangleProfile (spine frame j)).carrier ∩
      interior (piece frame K c h hh hs i j).carrier).Nonempty := by
  obtain ⟨p, hp, hq⟩ := rectOverlap_interior (spine_link_overlap frame K c h hh hs i j)
  refine ⟨p, by simpa only [GlueGeom.rectangleProfile_carrier] using hp, ?_⟩
  exact interior_mono (rect_subset_profile (link_mem frame K c h hh hs i j)) hq

def profile (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (j : V) : Profile :=
  mergeStarProfiles (GlueGeom.rectangleProfile (spine frame j))
    ((incident frame j).map (fun i => piece frame K c h hh hs i j)) (by
      intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
      exact spine_piece_overlap frame K c h hh hs i j)

@[simp] theorem profile_rectangles (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (j : V) :
    (profile frame K c h hh hs j).rectangles =
      [spine frame j] ++ (incident frame j).flatMap
        (fun i => (piece frame K c h hh hs i j).rectangles) := by
  simp [profile, GlueGeom.rectangleProfile, List.flatMap_map, Function.comp_def]

theorem rectangle_mem_iff (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (j : V) (r : Rect) :
    r ∈ (profile frame K c h hh hs j).rectangles ↔
      r = spine frame j ∨ ∃ i ∈ incident frame j,
        r ∈ (piece frame K c h hh hs i j).rectangles := by
  rw [profile_rectangles]
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap]

theorem mem_profile_iff (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (j : V) (p : PlanePoint) :
    p ∈ (profile frame K c h hh hs j).carrier ↔
      p ∈ (spine frame j).closed ∨ ∃ i ∈ incident frame j,
        p ∈ (piece frame K c h hh hs i j).carrier := by
  rw [profile, mergeStarProfiles_carrier, GlueGeom.rectangleProfile_carrier]
  simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_map]
  constructor
  · rintro (hp | ⟨q, ⟨i, hi, rfl⟩, hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨i, hi, hp⟩
  · rintro (hp | ⟨i, hi, hp⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨piece frame K c h hh hs i j, ⟨i, hi, rfl⟩, hp⟩

theorem carrier_in_band (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (j : V) {p : PlanePoint} (hp : p ∈ (profile frame K c h hh hs j).carrier) :
    Coordinates.bandLo (Coordinates.index j) ≤ p 1 ∧
      p 1 ≤ Coordinates.bandHi (Coordinates.index j) := by
  rcases (mem_profile_iff frame K c h hh hs j p).mp hp with hp | ⟨i, _, hp⟩
  · simpa only [spine, BlockTwoNormal.rectangle, if_false] using hp 1
  · have hb := piece_height frame K c h hh hs i j hp
    have hw := Coordinates.cell_in_band (Coordinates.index i) (Coordinates.index j)
    change Coordinates.bandLo (Coordinates.index j) ≤ Coordinates.portHeight i j - 1 ∧
      Coordinates.portHeight i j + 1 ≤ Coordinates.bandHi (Coordinates.index j) at hw
    exact ⟨by linarith [hw.1, hb.1], by linarith [hw.2, hb.2]⟩

/-- Exhaustive classification of actual constituent material. -/
theorem material_cases (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (j : V) {r : Rect} (hr : r ∈ (profile frame K c h hh hs j).rectangles)
    {p : PlanePoint} (hp : p ∈ r.closed) :
    (r = spine frame j ∧ p 0 ≤ GlueGeom.globalCut frame + 1/10) ∨
      ∃ i, frame.graph.Adj i j ∧ (frame.rectangle i).normal = .x ∧
        r ∈ (piece frame K c h hh hs i j).rectangles ∧
        |p 1 - Coordinates.portHeight i j| ≤ 11*h := by
  rcases (rectangle_mem_iff frame K c h hh hs j r).mp hr with rfl | ⟨i, hi, hr⟩
  · left
    refine ⟨rfl, ?_⟩
    simpa [spine, BlockTwoNormal.rectangle] using (hp 0).2
  · have hb := piece_height frame K c h hh hs i j ⟨r, hr, hp⟩
    have hi' := (mem_incident frame i j).mp hi
    exact Or.inr ⟨i, hi'.1, hi'.2, hr,
      abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩

def plate (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (j : V) : Plate where
  normal := .y
  support := (frame.rectangle j).support
  halfThickness := h
  thickness_pos := hh
  profile := profile frame K c h hh hs j

theorem localPlate_normal (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) :
    (localPlate frame K c h hh hs i j).normal = .y := by
  by_cases hi : i = K <;>
    simp [localPlate, hi, keyBase, Ports.hostPlate, ordinaryBase, Ports.portPlate]

theorem localPlate_support (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) :
    (localPlate frame K c h hh hs i j).support = (frame.rectangle j).support := by
  by_cases hi : i = K <;>
    simp [localPlate, hi, keyBase, Ports.hostPlate, ordinaryBase, Ports.portPlate, origin, Gadgets.xyz]

theorem localPlate_thickness (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (i j : V) :
    (localPlate frame K c h hh hs i j).halfThickness = h := by
  by_cases hi : i = K <;>
    simp [localPlate, hi, keyBase, Ports.hostPlate, ordinaryBase, Ports.portPlate]

theorem local_boxes_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    {i j : V} (hi : i ∈ incident frame j) :
    (localPlate frame K c h hh hs i j).boxes ⊆ (plate frame K c h hh hs j).boxes := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  have hfull : r ∈ (profile frame K c h hh hs j).rectangles :=
    (rectangle_mem_iff frame K c h hh hs j r).mpr
      (Or.inr ⟨i, hi, local_rectangles_subset frame K c h hh hs i j hr⟩)
  apply List.mem_map.mpr
  refine ⟨r, hfull, ?_⟩
  simp only [localPlate_normal, localPlate_support, localPlate_thickness, plate]

theorem local_solid_subset (frame : EndpointFrame V) (K : V)
    (c : CycleOrderData frame K) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    {i j : V} (hi : i ∈ incident frame j) :
    (localPlate frame K c h hh hs i j).solid ⊆ (plate frame K c h hh hs j).solid := by
  rintro x ⟨b, hb, hx⟩
  exact ⟨b, local_boxes_subset frame K c h hh hs hi hb, hx⟩

#print axioms ordinaryProfile
#print axioms ordinary_open_reduces
#print axioms profile
#print axioms carrier_in_band
#print axioms material_cases
#print axioms local_boxes_subset

end
end Conj1.BlockTwoNormalCycle.YProfiles
