import Mathlib
import Conj1.GadgetsCore
import Conj1.GadgetsTypes
import Conj1.GadgetsRootZX
import Conj1.GadgetsRootZY
import Conj1.GadgetsRootYX
import Conj1.GadgetsRootYZ
import Conj1.GadgetsBridgeXY
import Conj1.GadgetsBridgeXZ
import Conj1.GadgetsBridgeYZ
import Conj1.GlueGeomMenu
import Conj1.GlueGeomBounds
import Conj1.GlueGeomCover
import Conj1.GlueGeomCapSeparation
import Conj1.GlueGeomOriginals
import Conj1.GlueGeomKeyPlacement
import Conj1.GlueGeomFamily
import Conj1.GadgetsProfilesSlots
import Conj1.GadgetsProfilesRootZY
import Conj1.GadgetsProfilesRootYX
import Conj1.GadgetsProfilesRootYZ
import Conj1.GadgetsProfilesBridgeXY
import Conj1.GadgetsProfilesBridgeXZ
import Conj1.GadgetsProfilesBridgeYZ
import Conj1.GlueMotionProfiles
import Conj1.GlueMotionRealizeEnvelopesMaterial
import Conj1.GlueStaticNonedgesXY
import Conj1.GlueStaticNonedgesCaps
import Conj1.GlueGeomKeyMenuIndexed
import Conj1.GlueGeomKeyCover
import Conj1.GlueStaticJointsKeysWindows
import Conj1.BlockGeomStretch
import Conj1.Separation

/- -/

namespace Conj1
namespace GlueKeyFront

open GlueGeom

/-- The box encloses the actual key, and every fibre continues to its front
plane.  This permits Gadgets' outward-face argument to cover the whole Side,
including boundaries of all outward patches. -/
structure FrontShape (p : Plate) (d : Dir) where
  envelope : Box
  positive : d.sign = 1
  bounds : p.solid ⊆ envelope.closed
  forward : ∀ x ∈ p.solid, ∀ t : ℝ, 0 ≤ t →
    x d.axis + t ≤ envelope.hi d.axis → x + d.displacement t ∈ p.solid

/-- The closed, unbounded prism, not a finite protection window. -/
def FrontPrism (a : Box) (d : Dir) : Set Point :=
  {x | a.hi d.axis ≤ x d.axis ∧
    ∀ i, i ≠ d.axis → a.lo i ≤ x i ∧ x i ≤ a.hi i}

theorem FrontShape.front_subset {p : Plate} {d : Dir} (s : FrontShape p d) :
    FrontRegion p d ⊆ FrontPrism s.envelope d := by
  intro x hx
  refine ⟨Gadgets.frontRegion_lower p d (s.envelope.hi d.axis)
    s.positive s.forward x hx, ?_⟩
  intro i hi
  exact front_transverse_bound hi (fun y hy => s.bounds hy i) x hx

/-- A strict rear gap or a strict transverse gap excludes the CLOSED front.
Non-strict inequalities would allow forbidden edge/point contact. -/
def FrontClear (a b : Box) (d : Dir) : Prop :=
  b.hi d.axis < a.hi d.axis ∨
    ∃ i, i ≠ d.axis ∧ (b.hi i < a.lo i ∨ a.hi i < b.lo i)

theorem frontPrism_disjoint_of_clear {a b : Box} {d : Dir}
    (h : FrontClear a b d) : Disjoint (FrontPrism a d) b.closed := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases h with h | ⟨i, hi, h | h⟩
  · exact (not_lt_of_ge (hx.1.trans (hy d.axis).2)) h
  · exact (not_lt_of_ge ((hx.2 i hi).1.trans (hy i).2)) h
  · exact (not_lt_of_ge ((hy i).1.trans (hx.2 i hi).2)) h

/-- For closed rectangular material, the scalar test is also necessary for
avoiding this unbounded prism. No artificial finite depth is introduced. -/
theorem frontPrism_disjoint_iff {a b : Box} {d : Dir} :
    Disjoint (FrontPrism a d) b.closed ↔ FrontClear a b d := by
  constructor
  · intro hdisj
    by_contra hn
    have haxis : a.hi d.axis ≤ b.hi d.axis :=
      le_of_not_gt (fun h => hn (Or.inl h))
    have hcross : ∀ i, i ≠ d.axis → a.lo i ≤ b.hi i ∧ b.lo i ≤ a.hi i := by
      intro i hi
      exact ⟨le_of_not_gt (fun h => hn (Or.inr ⟨i, hi, Or.inl h⟩)),
        le_of_not_gt (fun h => hn (Or.inr ⟨i, hi, Or.inr h⟩))⟩
    let x : Point := fun i =>
      if i = d.axis then max (a.hi i) (b.lo i) else max (a.lo i) (b.lo i)
    have hx : x ∈ FrontPrism a d := by
      constructor
      · simpa only [x, if_pos rfl] using (le_max_left (a.hi d.axis) (b.lo d.axis))
      · intro i hi
        simp only [x, if_neg hi]
        exact ⟨le_max_left _ _, max_le (a.ordered i) (hcross i hi).2⟩
    have hy : x ∈ b.closed := by
      intro i
      by_cases hi : i = d.axis
      · subst i
        simp only [x, if_pos rfl]
        exact ⟨le_max_right _ _, max_le haxis (b.ordered d.axis)⟩
      · simp only [x, if_neg hi]
        exact ⟨le_max_right _ _, max_le (hcross i hi).1 (b.ordered i)⟩
    exact Set.disjoint_left.mp hdisj hx hy
  · exact frontPrism_disjoint_of_clear

theorem FrontShape.front_empty {p q : Plate} {d : Dir} (s : FrontShape p d)
    (h : ∀ b ∈ q.boxes, FrontClear s.envelope b d) :
    Disjoint (FrontRegion p d) q.solid := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨b, hb, hy⟩
  exact Set.disjoint_left.mp (frontPrism_disjoint_of_clear (h b hb))
    (s.front_subset hx) hy

theorem FrontShape.not_touching {p q : Plate} {d : Dir} (s : FrontShape p d)
    (h : ∀ b ∈ q.boxes, ClosedBoxClear s.envelope b) : ¬ Touching p q := by
  rintro ⟨x, hx, b, hb, hy⟩
  obtain ⟨i, hi | hi⟩ := h b hb
  · exact (not_lt_of_ge ((hy i).1.trans (s.bounds hx i).2)) hi
  · exact (not_lt_of_ge ((s.bounds hx i).1.trans (hy i).2)) hi

/-- Exclusion is hereditary under genuine closed-solid coverage.  A material
cover must include all components; there is no removal-order filter here. -/
theorem front_empty_of_material_cover {E : Type*} {p q : Plate} {d : Dir}
    (piece : E → Set Point) (cover : q.solid ⊆ {x | ∃ e, x ∈ piece e})
    (avoid : ∀ e, Disjoint (FrontRegion p d) (piece e)) :
    Disjoint (FrontRegion p d) q.solid := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨e, he⟩ := cover hy
  exact Set.disjoint_left.mp (avoid e) hx he

/-- Explicit full-thickness shadow of the front prism in a panel plane.
It is a rectangle when normal=front axis and a half-infinite strip otherwise;
the slab test makes it empty when the panel's normal band misses the prism.
Thus avoiding only a finite local port box is not this condition. -/
def FrontShadow (a : Box) (d : Dir) (normal : Axis) (support h : ℝ) : Set PlanePoint :=
  {y | (if normal = d.axis then a.hi d.axis ≤ support + h
      else a.lo normal ≤ support + h ∧ support - h ≤ a.hi normal) ∧
    ∀ j : Fin 2, if normal.tangent j = d.axis then a.hi d.axis ≤ y j
      else a.lo (normal.tangent j) ≤ y j ∧ y j ≤ a.hi (normal.tangent j)}

theorem frontPrism_project {a : Box} {d : Dir} {normal : Axis} {support h : ℝ}
    {x : Point} (hx : x ∈ FrontPrism a d)
    (hlo : support - h ≤ x normal) (hhi : x normal ≤ support + h) :
    normal.project x ∈ FrontShadow a d normal support h := by
  constructor
  · by_cases hn : normal = d.axis
    · simp only [hn, if_pos rfl]
      exact hx.1.trans (hn ▸ hhi)
    · simp only [if_neg hn]
      exact ⟨(hx.2 normal hn).1.trans hhi, hlo.trans (hx.2 normal hn).2⟩
  · intro j
    change (if normal.tangent j = d.axis then a.hi d.axis ≤ x (normal.tangent j)
      else a.lo (normal.tangent j) ≤ x (normal.tangent j) ∧
        x (normal.tangent j) ≤ a.hi (normal.tangent j))
    by_cases hj : normal.tangent j = d.axis
    · simpa only [hj, if_pos rfl] using hx.1
    · simpa only [if_neg hj] using hx.2 (normal.tangent j) hj

/-- Route avoidance is checked in the actual panel plane with full thickness.
This protects the whole infinite front, including its closed edges. -/
theorem FrontShape.front_empty_of_shadow {p q : Plate} {d : Dir}
    (shape : FrontShape p d)
    (havoid : Disjoint q.profile.carrier
      (FrontShadow shape.envelope d q.normal q.support q.halfThickness)) :
    Disjoint (FrontRegion p d) q.solid := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hlo, hhi, hp⟩ := (mem_solid_iff q x).mp hy
  exact Set.disjoint_left.mp havoid hp (frontPrism_project (shape.front_subset hx) hlo hhi)

/-- A whole plate whose normal slab is strictly behind the front plane is
excluded without inspecting any of its permanent planar material. -/
theorem FrontShape.front_empty_of_rear_slab {p q : Plate} {d : Dir}
    (shape : FrontShape p d) (hn : q.normal = d.axis)
    (hrear : q.support + q.halfThickness < shape.envelope.hi d.axis) :
    Disjoint (FrontRegion p d) q.solid := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hfront := (shape.front_subset hx).1
  have hslab := ((mem_solid_iff q x).mp hy).2.1
  rw [hn] at hslab
  exact (not_lt_of_ge (hfront.trans hslab)) hrear

theorem FrontShape.front_empty_of_transverse_slab {p q : Plate} {d : Dir}
    (shape : FrontShape p d) (hn : q.normal ≠ d.axis)
    (hgap : shape.envelope.hi q.normal < q.support-q.halfThickness ∨
      q.support+q.halfThickness < shape.envelope.lo q.normal) :
    Disjoint (FrontRegion p d) q.solid := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hb := (shape.front_subset hx).2 q.normal hn
  obtain ⟨hlo, hhi, _⟩ := (mem_solid_iff q x).mp hy
  rcases hgap with hgap | hgap <;> linarith [hb.1, hb.2]

theorem posX_frontShadow_subset_rect (a : Box) (r : Rect) (support h : ℝ)
    (hylo : r.lo 0 ≤ a.lo .y) (hyhi : a.hi .y ≤ r.hi 0)
    (hzlo : r.lo 1 ≤ a.lo .z) (hzhi : a.hi .z ≤ r.hi 1) :
    FrontShadow a .posX .x support h ⊆ r.closed := by
  intro p hp j
  have hy := hp.2 0
  have hz := hp.2 1
  change a.lo .y ≤ p 0 ∧ p 0 ≤ a.hi .y at hy
  change a.lo .z ≤ p 1 ∧ p 1 ≤ a.hi .z at hz
  fin_cases j
  · exact ⟨hylo.trans hy.1, hy.2.trans hyhi⟩
  · exact ⟨hzlo.trans hz.1, hz.2.trans hzhi⟩

theorem posY_frontShadow_subset_rect (a : Box) (r : Rect) (support h : ℝ)
    (hxlo : r.lo 0 ≤ a.lo .x) (hxhi : a.hi .x ≤ r.hi 0)
    (hzlo : r.lo 1 ≤ a.lo .z) (hzhi : a.hi .z ≤ r.hi 1) :
    FrontShadow a .posY .y support h ⊆ r.closed := by
  intro p hp j
  have hx := hp.2 0
  have hz := hp.2 1
  change a.lo .x ≤ p 0 ∧ p 0 ≤ a.hi .x at hx
  change a.lo .z ≤ p 1 ∧ p 1 ≤ a.hi .z at hz
  fin_cases j
  · exact ⟨hxlo.trans hx.1, hx.2.trans hxhi⟩
  · exact ⟨hzlo.trans hz.1, hz.2.trans hzhi⟩

section FullAssembly

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- Only the retained local blockers and positive faces are needed here.
Survival of the free ray is proved on the final assembly from its front. -/
structure LocalKey (a b w : Plate) (free : Dir) : Prop where
  faceA : FaceContact w a
  faceB : FaceContact w b
  blockers : F w a ∩ F w b ⊆ {free}

theorem LocalKey.of_localWedge {a b w : Plate} {first free : Dir}
    (h : Gadgets.LocalWedge a b w first free) : LocalKey a b w free := by
  refine ⟨h.faceA, h.faceB, ?_⟩
  intro d hd
  simpa only [h.mask] using hd

/-- The whole final assembly.  Gadgets supplies local contacts and blockers;
the final full-box inequalities supply the front, without assuming it. -/
theorem full_key_properties (plate : P → Plate) (key hostA hostB : P)
    (a b : Plate) (free : Dir)
    (hA : hostA ≠ key) (hB : hostB ≠ key)
    (hlocal : LocalKey a b (plate key) free)
    (coverA : OpenBoxesCover a (plate hostA))
    (coverB : OpenBoxesCover b (plate hostB))
    (solidA : a.solid ⊆ (plate hostA).solid)
    (solidB : b.solid ⊆ (plate hostB).solid)
    (shape : FrontShape (plate key) free)
    (hnc : ∀ q, q ≠ key → ¬ Collision (plate key) (plate q) 0)
    (hfront : ∀ q, q ≠ key → ∀ c ∈ (plate q).boxes,
      FrontClear shape.envelope c free)
    (hforeign : ∀ q, q ≠ key → q ≠ hostA → q ≠ hostB →
      ∀ c ∈ (plate q).boxes, ClosedBoxClear shape.envelope c) :
    FreeRays plate key = {free} ∧ HandRule plate key ∧
      (∀ q, q ≠ key → Disjoint (FrontRegion (plate key) free) (plate q).solid) ∧
      (∀ q, q ≠ key → (Touching (plate key) (plate q) ↔ q = hostA ∨ q = hostB)) ∧
      (∀ q, q ≠ key → ∀ t : ℝ, 0 ≤ t →
        ¬ Collision (plate key) (plate q) (free.displacement t)) := by
  have hf : ∀ q, q ≠ key →
      Disjoint (FrontRegion (plate key) free) (plate q).solid :=
    fun q hq => shape.front_empty (hfront q hq)
  have hself : OpenBoxesCover (plate key) (plate key) :=
    fun c hc x hx => ⟨c, hc, hx⟩
  have hfree : FreeRays plate key = {free} := by
    ext d
    constructor
    · intro hd
      have hdA := freeRays_subset_of_openCover hself coverA ((mem_FreeRays.mp hd) hostA hA)
      have hdB := freeRays_subset_of_openCover hself coverB ((mem_FreeRays.mp hd) hostB hB)
      have hm : d ∈ F (plate key) a ∩ F (plate key) b := Finset.mem_inter.mpr ⟨hdA, hdB⟩
      exact hlocal.blockers hm
    · intro hd
      have he := Finset.mem_singleton.mp hd
      subst d
      exact mem_FreeRays.mpr (fun q hq => frontRegion_disjoint_mem_F (hnc q hq) (hf q hq))
  refine ⟨hfree, ⟨free, hf⟩, hf, ?_, ?_⟩
  · intro q hq
    constructor
    · intro ht
      by_contra hh
      have ha : q ≠ hostA := fun he => hh (Or.inl he)
      have hb : q ≠ hostB := fun he => hh (Or.inr he)
      exact shape.not_touching (hforeign q hq ha hb) ht
    · rintro (rfl | rfl)
      · exact Gadgets.faceContact_touching
          (faceContact_of_solid_subset (fun _ hx => hx) solidA hlocal.faceA)
      · exact Gadgets.faceContact_touching
          (faceContact_of_solid_subset (fun _ hx => hx) solidB hlocal.faceB)
  · intro q hq
    exact frontRegion_disjoint_straight_free (hnc q hq) (hf q hq)

/-- Other keys are included in the foreign-part quantifier.  This implication
uses that both assigned hosts are original panels, never auxiliary keys. -/
theorem keys_pairwise_nontouching (plate : P → Plate) (keys : Finset P)
    (hostA hostB : P → P)
    (ha : ∀ k ∈ keys, hostA k ∉ keys) (hb : ∀ k ∈ keys, hostB k ∉ keys)
    (hc : ∀ k ∈ keys, ∀ q, q ≠ k → Touching (plate k) (plate q) →
      q = hostA k ∨ q = hostB k) :
    ∀ k ∈ keys, ∀ l ∈ keys, k ≠ l → ¬ Touching (plate k) (plate l) := by
  intro k hk l hl hkl ht
  rcases hc k hk l hkl.symm ht with he | he
  · exact ha k hk (he ▸ hl)
  · exact hb k hk (he ▸ hl)

/-- For distinct graph hosts the exact-contact statement really has two
neighbours. The graph's host-edge theorem supplies the distinctness premise. -/
theorem touching_neighbours_eq_pair (plate : P → Plate) (key hostA hostB : P)
    (hA : hostA ≠ key) (hB : hostB ≠ key)
    (hc : ∀ q, q ≠ key →
      (Touching (plate key) (plate q) ↔ q = hostA ∨ q = hostB)) :
    {q : P | q ≠ key ∧ Touching (plate key) (plate q)} = {hostA, hostB} := by
  ext q
  constructor
  · rintro ⟨hq, ht⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hc q hq).mp ht
  · intro hq
    have he : q = hostA ∨ q = hostB := by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq
    rcases he with he | he
    · subst q
      exact ⟨hA, (hc hostA hA).mpr (Or.inl rfl)⟩
    · subst q
      exact ⟨hB, (hc hostB hB).mpr (Or.inr rfl)⟩

end FullAssembly

section ActualProfiles

variable {A E : Type*} [DecidableEq A] [Fintype E] [DecidableEq E]

/-- Apply the exact U/U2 rectangle-list cover: the route (including its far
tree) and EVERY fixed-label port are checked. There is no later-panel or
remaining-edge filter, even when a port's other original has been removed. -/
theorem labelled_front_empty {w : Plate} {d : Dir} (shape : FrontShape w d)
    (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (a : A) (normal : Axis) (support h : ℝ) (hh : 0 < h)
    (hclear : ∀ i, ∀ b ∈ GlueMotion.labelPartBoxes route lab port a normal support h hh i,
      FrontClear shape.envelope b d) :
    Disjoint (FrontRegion w d)
      (plateFromProfile normal support h hh (labelProfile route lab port hjoin a)).solid := by
  apply shape.front_empty
  intro b hb
  obtain ⟨i, hi⟩ := GlueMotion.labelPartBoxes_cover route lab port hjoin a normal support h hh b hb
  exact hclear i b hi

theorem labelled_not_touching {w : Plate} {d : Dir} (shape : FrontShape w d)
    (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (a : A) (normal : Axis) (support h : ℝ) (hh : 0 < h)
    (hclear : ∀ i, ∀ b ∈ GlueMotion.labelPartBoxes route lab port a normal support h hh i,
      ClosedBoxClear shape.envelope b) :
    ¬ Touching w
      (plateFromProfile normal support h hh (labelProfile route lab port hjoin a)) := by
  apply shape.not_touching
  intro b hb
  obtain ⟨i, hi⟩ := GlueMotion.labelPartBoxes_cover route lab port hjoin a normal support h hh b hb
  exact hclear i b hi

end ActualProfiles

/-! ## The seven actual local wedge lists -/

open Gadgets Gadgets.Full

noncomputable def wedgeBoxes (kind : PluginKind) (o : Point) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Box :=
  match kind with
  | .rootZX => stdWedge o h hh hs L hL
  | .rootZY => rootZYWedge o h hh hs L hL
  | .rootYX => rootYXWedge o h hh hs L hL
  | .rootYZ => rootYZWedge o h hh hs L hL
  | .bridgeXY => bridgeXYW o h hh hs L hL
  | .bridgeXZ => bridgeXZW o h hh hs L hL
  | .bridgeYZ => bridgeYZW o h hh hs L hL s lam hsh hlam

noncomputable def envelopeLo (kind : PluginKind) (o : Point) (h : ℝ) : Point :=
  o + match kind with
  | .rootZX => xyz (-h) (21*h) h
  | .rootZY => xyz (21*h) (-h) h
  | .rootYX => xyz (-h) h (21*h)
  | .rootYZ => xyz (21*h) h (-h)
  | .bridgeXY => xyz (-h) (-5*h) (-1/4-h)
  | .bridgeXZ => xyz (-5*h) (39*h) (-3*h)
  | .bridgeYZ => xyz (-h) (-h) (-2*h)

noncomputable def envelopeHi (kind : PluginKind) (o : Point) (h : ℝ) : Point :=
  o + match kind with
  | .rootZX => xyz (8*h) (33*h) (3*h)
  | .rootZY => xyz (33*h) (8*h) (3*h)
  | .rootYX => xyz (8*h) (3*h) (33*h)
  | .rootYZ => xyz (33*h) (3*h) (8*h)
  | .bridgeXY => xyz (8*h) (-h) (-1/4+h)
  | .bridgeXZ => xyz (6*h) (41*h) (3*h)
  | .bridgeYZ => xyz h (8*h) (2*h)

noncomputable def wedgeEnvelope (kind : PluginKind) (o : Point) (h : ℝ)
    (hh : 0 < h) : Box where
  lo := envelopeLo kind o h
  hi := envelopeHi kind o h
  ordered := by
    intro i
    cases kind <;> cases i <;>
      simp only [envelopeLo, envelopeHi, Pi.add_apply, xyz] <;> linarith

theorem wedge_positive (kind : PluginKind) : kind.wedgeFree.sign = 1 := by
  cases kind <;> rfl

theorem wedge_forward (kind : PluginKind) (o : Point) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    ∀ x ∈ Solid (wedgeBoxes kind o h hh hs L hL s lam hsh hlam),
      ∀ t : ℝ, 0 ≤ t → x kind.wedgeFree.axis + t ≤
        (wedgeEnvelope kind o h hh).hi kind.wedgeFree.axis →
      x + kind.wedgeFree.displacement t ∈
        Solid (wedgeBoxes kind o h hh hs L hL s lam hsh hlam) := by
  cases kind with
  | rootZX => exact stdWedge_forward o h hh hs L hL
  | rootZY => exact rootZYWedge_forward o h hh hs L hL
  | rootYX => exact rootYXWedge_forward o h hh hs L hL
  | rootYZ => exact rootYZWedge_forward o h hh hs L hL
  | bridgeXY => exact bridgeXYW_forward o h hh hs L hL
  | bridgeXZ => exact bridgeXZW_forward o h hh hs L hL
  | bridgeYZ => exact bridgeYZW_forward o h hh hs L hL s lam hsh hlam


theorem wedge_bounds (kind : PluginKind) (o : Point) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    Solid (wedgeBoxes kind o h hh hs L hL s lam hsh hlam) ⊆
      (wedgeEnvelope kind o h hh).closed := by
  rintro x ⟨b, hb, hx⟩ i
  have hxi := hx i
  cases kind with
  | rootZX =>
    simp only [wedgeBoxes, stdWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      cases i <;>
        norm_num [Box.closed, wedgeEnvelope, envelopeLo, envelopeHi, rawBrick, xyz] at hxi ⊢ <;>
        constructor <;> linarith
  | rootZY =>
    simp only [wedgeBoxes, rootZYWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      cases i <;>
        norm_num [Box.closed, wedgeEnvelope, envelopeLo, envelopeHi, rawBrick, xyz] at hxi ⊢ <;>
        constructor <;> linarith
  | rootYX =>
    simp only [wedgeBoxes, rootYXWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      cases i <;>
        norm_num [Box.closed, wedgeEnvelope, envelopeLo, envelopeHi, rawBrick, xyz] at hxi ⊢ <;>
        constructor <;> linarith
  | rootYZ =>
    simp only [wedgeBoxes, rootYZWedge, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      cases i <;>
        norm_num [Box.closed, wedgeEnvelope, envelopeLo, envelopeHi, rawBrick, xyz] at hxi ⊢ <;>
        constructor <;> linarith
  | bridgeXY =>
    simp only [wedgeBoxes, bridgeXYW, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      cases i <;>
        norm_num [Box.closed, wedgeEnvelope, envelopeLo, envelopeHi, rawBrick, xyz] at hxi ⊢ <;>
        constructor <;> linarith
  | bridgeXZ =>
    simp only [wedgeBoxes, bridgeXZW, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    all_goals
      cases i <;>
        norm_num [Box.closed, wedgeEnvelope, envelopeLo, envelopeHi, rawBrick, xyz] at hxi ⊢ <;>
        constructor <;> linarith
  | bridgeYZ =>
    simp only [wedgeBoxes, bridgeYZW, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    all_goals
      cases i <;>
        norm_num [Box.closed, wedgeEnvelope, envelopeLo, envelopeHi, rawBrick, xyz] at hxi ⊢ <;>
        constructor <;> linarith

/-- A shape theorem for every actual Gadgets wedge list, without requiring
the aggregate Gadgets module or duplicating any local collision proof. -/
noncomputable def raw_frontShape (kind : PluginKind) (o : Point) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam)
    (p : Plate) (hp : p.boxes = wedgeBoxes kind o h hh hs L hL s lam hsh hlam) :
    FrontShape p kind.wedgeFree where
  envelope := wedgeEnvelope kind o h hh
  positive := wedge_positive kind
  bounds := by
    simpa only [Plate.solid, Solid, hp] using
      wedge_bounds kind o h hh hs L hL s lam hsh hlam
  forward := by
    simpa only [Plate.solid, Solid, hp] using
      wedge_forward kind o h hh hs L hL s lam hsh hlam

/-- Any coordinatewise increasing reparametrisation preserves the fibre
property.  This includes the piecewise-affine x stretch even for +x fronts. -/
noncomputable def FrontShape.map {p p' : Plate} {d : Dir} (s : FrontShape p d)
    (e : Axis → ℝ ≃o ℝ)
    (hp : p'.solid = BlockGeom.coordinateHomeomorph e '' p.solid) :
    FrontShape p' d where
  envelope := BlockGeom.mapBox e s.envelope
  positive := s.positive
  bounds := by
    intro x hx
    rw [hp] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (BlockGeom.mapBox_mem_closed e s.envelope y).mpr (s.bounds hy)
  forward := by
    intro x hx t ht hcap
    rw [hp] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    change e d.axis (y d.axis) + t ≤ e d.axis (s.envelope.hi d.axis) at hcap
    let u := (e d.axis).symm (e d.axis (y d.axis) + t) - y d.axis
    have hu : 0 ≤ u := by
      apply sub_nonneg.mpr
      have hle : e d.axis (y d.axis) ≤ e d.axis (y d.axis) + t :=
        le_add_of_nonneg_right ht
      have hh := (e d.axis).symm.monotone hle
      simpa only [OrderIso.symm_apply_apply] using hh
    have hueq : y d.axis + u = (e d.axis).symm (e d.axis (y d.axis) + t) := by
      dsimp [u]
      ring
    have hucap : y d.axis + u ≤ s.envelope.hi d.axis := by
      rw [hueq]
      have hh := (e d.axis).symm.monotone hcap
      simpa only [OrderIso.symm_apply_apply] using hh
    refine ⟨y + d.displacement u, s.forward y hy u hu hucap, ?_⟩
    funext i
    change e i (y i + d.displacement u i) = e i (y i) + d.displacement t i
    by_cases hi : i = d.axis
    · subst i
      simp only [Dir.displacement, Pi.smul_apply, smul_eq_mul,
        Dir.vec, ite_true, s.positive, mul_one]
      rw [hueq, OrderIso.apply_symm_apply]
    · simp [Dir.displacement, Dir.vec, hi]

/-- Ordinary YZ keys are built directly at thickness 2h and should use
raw_frontShape. The other six use this exact full-solid stretch transport. -/
noncomputable def FrontShape.stretch {p : Plate} {d : Dir} (s : FrontShape p d)
    (cut scale : ℝ) (hscale : 0 < scale) (hp : BlockGeom.InStretchRegion cut p) :
    FrontShape (BlockGeom.stretchPlate cut scale hscale p) d :=
  s.map (BlockGeom.xStretchAxes cut scale hscale)
    (BlockGeom.stretchPlate_solid cut scale hscale p hp)

/-- Scalar front clearances survive the same coordinatewise increasing map,
including strict boundaries and the infinite direction. -/
theorem frontClear_map (e : Axis → ℝ ≃o ℝ) {a b : Box} {d : Dir}
    (h : FrontClear a b d) :
    FrontClear (BlockGeom.mapBox e a) (BlockGeom.mapBox e b) d := by
  rcases h with h | ⟨i, hi, h | h⟩
  · exact Or.inl ((e d.axis).strictMono h)
  · exact Or.inr ⟨i, hi, Or.inl ((e i).strictMono h)⟩
  · exact Or.inr ⟨i, hi, Or.inr ((e i).strictMono h)⟩

theorem closedBoxClear_map (e : Axis → ℝ ≃o ℝ) {a b : Box}
    (h : ClosedBoxClear a b) :
    ClosedBoxClear (BlockGeom.mapBox e a) (BlockGeom.mapBox e b) := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl ((e i).strictMono h)⟩
  · exact ⟨i, Or.inr ((e i).strictMono h)⟩


noncomputable def firstBoxes (kind : PluginKind) (o : Point) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Box :=
  match kind with
  | .rootZX => capSlot o h hh hs L hL
  | .rootZY => rootZYRoot o h hh hs L hL
  | .rootYX => rootYXRoot o h hh hs L hL
  | .rootYZ => rootYZRoot o h hh hs L hL
  | .bridgeXY => bridgeXYX o h hh hs L hL
  | .bridgeXZ => bridgeXZX o h hh hs L hL
  | .bridgeYZ => bridgeYZZ o h hh hs L hL s lam hsh hlam

noncomputable def secondBoxes (kind : PluginKind) (o : Point) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Box :=
  match kind with
  | .rootZX => stdHost o h hh hs L hL
  | .rootZY => rootZYHost o h hh hs L hL
  | .rootYX => rootYXHost o h hh hs L hL
  | .rootYZ => rootYZHost o h hh hs L hL
  | .bridgeXY => bridgeXYY o h hh hs L hL
  | .bridgeXZ => bridgeXZZ o h hh hs L hL
  | .bridgeYZ => bridgeYZY o h hh hs L hL s lam hsh hlam

/-- All seven plugin cases use J's actual local face and five-blocker proofs.
No finite enumeration of spatial positions is used: all parameters are real. -/
theorem raw_localKey (kind : PluginKind) (o : Point) (h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam)
    (w a b : Plate)
    (hw : w.boxes = wedgeBoxes kind o h hh hs L hL s lam hsh hlam)
    (ha : a.boxes = firstBoxes kind o h hh hs L hL s lam hsh hlam)
    (hb : b.boxes = secondBoxes kind o h hh hs L hL s lam hsh hlam) :
    LocalKey a b w kind.wedgeFree := by
  cases kind with
  | rootZX =>
    refine ⟨stdWedge_capSlot_weak_face o h hh hs L hL w a hw ha,
      stdWedge_stdHost_face o h hh hs L hL w b hw hb, ?_⟩
    have hm := (stdWedge_stdHost_window o h hh hs L hL).exact_mask hh w b hw hb
    intro d hd
    have hd' := (Finset.mem_inter.mp hd).2
    simpa only [hm] using hd'
  | rootZY =>
    refine ⟨rootZYWedge_rootZYRoot_weak_face o h hh hs L hL w a hw ha,
      rootZYWedge_rootZYHost_face o h hh hs L hL w b hw hb, ?_⟩
    have hm := (rootZYWedge_rootZYHost_window o h hh hs L hL).exact_mask hh w b hw hb
    intro d hd
    have hd' := (Finset.mem_inter.mp hd).2
    simpa only [hm] using hd'
  | rootYX =>
    refine ⟨rootYXWedge_rootYXRoot_weak_face o h hh hs L hL w a hw ha,
      rootYXWedge_rootYXHost_face o h hh hs L hL w b hw hb, ?_⟩
    have hm := (rootYXWedge_rootYXHost_window o h hh hs L hL).exact_mask hh w b hw hb
    intro d hd
    have hd' := (Finset.mem_inter.mp hd).2
    simpa only [hm] using hd'
  | rootYZ =>
    refine ⟨rootYZWedge_rootYZRoot_weak_face o h hh hs L hL w a hw ha,
      rootYZWedge_rootYZHost_face o h hh hs L hL w b hw hb, ?_⟩
    have hm := (rootYZWedge_rootYZHost_window o h hh hs L hL).exact_mask hh w b hw hb
    intro d hd
    have hd' := (Finset.mem_inter.mp hd).2
    simpa only [hm] using hd'
  | bridgeXY =>
    refine ⟨bridgeXYW_bridgeXYX_face o h hh hs L hL w a hw ha,
      bridgeXYW_bridgeXYY_weak_face o h hh hs L hL w b hw hb, ?_⟩
    have hm := (bridgeXYW_bridgeXYX_window o h hh hs L hL).exact_mask hh w a hw ha
    intro d hd
    have hd' := (Finset.mem_inter.mp hd).1
    simpa only [hm] using hd'
  | bridgeXZ =>
    refine ⟨bridgeXZW_bridgeXZX_weak_face o h hh hs L hL w a hw ha,
      bridgeXZW_bridgeXZZ_face o h hh hs L hL w b hw hb, ?_⟩
    have hm := (bridgeXZW_bridgeXZZ_window o h hh hs L hL).exact_mask hh w b hw hb
    intro d hd
    have hd' := (Finset.mem_inter.mp hd).2
    simpa only [hm] using hd'
  | bridgeYZ =>
    refine ⟨bridgeYZW_bridgeYZZ_face o h hh hs L hL s lam hsh hlam w a hw ha,
      bridgeYZW_bridgeYZY_face o h hh hs L hL s lam hsh hlam w b hw hb, ?_⟩
    have hm := (bridgeYZW_bridgeYZY_window o h hh hs L hL s lam hsh hlam).exact_mask hh w b hw hb
    intro d hd
    have hd' := (Finset.mem_inter.mp hd).2
    simpa only [hm] using hd'

/-- Local contacts and blockers transfer to the actual partially stretched
plugins; foreign-material conditions are intentionally not inferred here. -/
theorem LocalKey.stretch {a b w : Plate} {d : Dir} (h : LocalKey a b w d)
    (cut scale : ℝ) (hscale : 0 < scale)
    (ha : BlockGeom.InStretchRegion cut a)
    (hb : BlockGeom.InStretchRegion cut b)
    (hw : BlockGeom.InStretchRegion cut w) :
    LocalKey (BlockGeom.stretchPlate cut scale hscale a)
      (BlockGeom.stretchPlate cut scale hscale b)
      (BlockGeom.stretchPlate cut scale hscale w) d := by
  refine ⟨(BlockGeom.stretchPlate_faceContact_iff cut scale hscale w a hw ha).mpr h.faceA,
    (BlockGeom.stretchPlate_faceContact_iff cut scale hscale w b hw hb).mpr h.faceB, ?_⟩
  rw [BlockGeom.stretchPlate_F cut scale hscale w a hw ha,
    BlockGeom.stretchPlate_F cut scale hscale w b hw hb]
  exact h.blockers

#print axioms raw_localKey
#print axioms LocalKey.stretch

section ForeignCaps

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Scalar form of U's actual complete cross-shaped cap region. -/
def CapEnvelope (frame : EndpointFrame V) (scale : ℝ) (depth : ℕ) (b : Box) : Prop :=
  BlockGeom.leftStretch (globalCut frame) scale (globalCapOrigin frame depth) ≤ b.lo .x ∧
  globalCapOrigin frame depth ≤ b.lo .y ∧
  (b.hi .x ≤ BlockGeom.leftStretch (globalCut frame) scale
      (globalCapOrigin frame depth + globalWidth frame) ∨
    b.hi .y ≤ globalCapOrigin frame depth + globalWidth frame)

theorem cap_boxes_envelope (frame : EndpointFrame V) (scale : ℝ) (depth : ℕ)
    (q : Plate) (hn : q.normal = .z)
    (hq : q.profile.carrier ⊆ globalCapRegion frame scale depth) :
    ∀ b ∈ q.boxes, CapEnvelope frame scale depth b := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  have hh := rect_bounds_of_globalCapRegion frame scale depth q.profile hq hr
  simpa [CapEnvelope, Rect.extrude, hn, Axis.tangent] using hh

/-- A key in cap k's private X-row cannot see any foreign cap along +x.
Its front lies to the right of the common cut, so foreign cores/columns
are behind it; foreign row pieces have the independently chosen depth gap. -/
theorem foreign_cap_posX_clear (frame : EndpointFrame V) {scale : ℝ}
    (hscale : 1 ≤ scale) {k l : ℕ} (hkl : k ≠ l) (keyBox : Box)
    (hfront : globalCut frame < keyBox.hi .x)
    (hlo : globalCapOrigin frame k ≤ keyBox.lo .y)
    (hhi : keyBox.hi .y ≤ globalCapOrigin frame k + globalWidth frame)
    {b : Box} (hb : CapEnvelope frame scale l b) :
    FrontClear keyBox b .posX := by
  obtain ⟨_, hby, hbx | hby'⟩ := hb
  · left
    have hcut := globalCapOrigin_below_cut frame l
    have hsh := BlockGeom.leftStretch_le_self
      (L := globalCut frame) (x := globalCapOrigin frame l + globalWidth frame) hscale
    change b.hi .x < keyBox.hi .x
    linarith
  · right
    refine ⟨.y, by decide, ?_⟩
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · left
      have hg := globalCapOrigin_gap frame hlt
      linarith [globalDelta_pos frame]
    · right
      have hg := globalCapOrigin_gap frame hgt
      linarith [globalDelta_pos frame]

/-- The analogous +y exclusion for the entire negative private column.
The enlarged ordinary-YZ bridge permanent material is already included in
the cap region supplied by U; no neighbour has been removed in this proof. -/
theorem foreign_cap_posY_clear (frame : EndpointFrame V) {scale : ℝ}
    (hscale : 1 ≤ scale) {k l : ℕ} (hkl : k ≠ l) (keyBox : Box)
    (hfront : globalSupportMin frame - 90 ≤ keyBox.hi .y)
    (hlo : BlockGeom.leftStretch (globalCut frame) scale (globalCapOrigin frame k) ≤
      keyBox.lo .x)
    (hhi : keyBox.hi .x ≤ BlockGeom.leftStretch (globalCut frame) scale
      (globalCapOrigin frame k + globalWidth frame))
    {b : Box} (hb : CapEnvelope frame scale l b) :
    FrontClear keyBox b .posY := by
  obtain ⟨hbx, _, hbx' | hby⟩ := hb
  · right
    refine ⟨.x, by decide, ?_⟩
    rcases lt_or_gt_of_ne hkl with hlt | hgt
    · left
      have hg := globalCap_stretched_gap frame hscale hlt
      linarith [globalDelta_pos frame]
    · right
      have hg := globalCap_stretched_gap frame hscale hgt
      linarith [globalDelta_pos frame]
  · left
    change b.hi .y < keyBox.hi .y
    linarith [globalCapOrigin_far frame l]

/-- For +z the whole xy cross envelope is sufficient. There is no ordering
assumption on normal supports or on the removal times of the two caps. -/
theorem foreign_cap_posZ_clear (frame : EndpointFrame V) {scale : ℝ}
    (hscale : 1 ≤ scale) {k l : ℕ} (hkl : k ≠ l) {keyBox b : Box}
    (hk : CapEnvelope frame scale k keyBox) (hb : CapEnvelope frame scale l b) :
    FrontClear keyBox b .posZ := by
  right
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · obtain ⟨hkx, hky, _⟩ := hk
    rcases hb.2.2 with hbx | hby
    · refine ⟨.x, by decide, Or.inl ?_⟩
      have hg := globalCap_stretched_gap frame hscale hlt
      linarith [globalDelta_pos frame]
    · refine ⟨.y, by decide, Or.inl ?_⟩
      have hg := globalCapOrigin_gap frame hlt
      linarith [globalDelta_pos frame]
  · obtain ⟨hbx, hby, _⟩ := hb
    rcases hk.2.2 with hkx | hky
    · refine ⟨.x, by decide, Or.inr ?_⟩
      have hg := globalCap_stretched_gap frame hscale hgt
      linarith [globalDelta_pos frame]
    · refine ⟨.y, by decide, Or.inr ?_⟩
      have hg := globalCapOrigin_gap frame hgt
      linarith [globalDelta_pos frame]

theorem foreign_cap_posZ_front (frame : EndpointFrame V) {scale : ℝ}
    (hscale : 1 ≤ scale) {k l : ℕ} (hkl : k ≠ l)
    {w q : Plate} (shape : FrontShape w .posZ)
    (hk : CapEnvelope frame scale k shape.envelope) (hn : q.normal = .z)
    (hq : q.profile.carrier ⊆ globalCapRegion frame scale l) :
    Disjoint (FrontRegion w .posZ) q.solid := by
  apply shape.front_empty
  intro b hb
  exact foreign_cap_posZ_clear frame hscale hkl hk
    (cap_boxes_envelope frame scale l q hn hq b hb)

/-- Low XY/root-Y macro keys still lie above every deep cap row. All caps,
not just those in other trees, are excluded by this two-coordinate argument. -/
theorem all_caps_posX_clear_above_rows (frame : EndpointFrame V) {scale : ℝ}
    (hscale : 1 ≤ scale) (keyBox : Box)
    (hfront : globalCut frame < keyBox.hi .x)
    (hrow : globalSupportMin frame - 90 ≤ keyBox.lo .y)
    {l : ℕ} {b : Box} (hb : CapEnvelope frame scale l b) :
    FrontClear keyBox b .posX := by
  rcases hb.2.2 with hbx | hby
  · left
    change b.hi .x < keyBox.hi .x
    have hcut := globalCapOrigin_below_cut frame l
    have hsh := BlockGeom.leftStretch_le_self
      (L := globalCut frame) (x := globalCapOrigin frame l + globalWidth frame) hscale
    linarith
  · right
    refine ⟨.y, by decide, Or.inl ?_⟩
    linarith [globalCapOrigin_far frame l]

end ForeignCaps

/-- The direct-final YZ wedge's 16*(lam*h) offset stays strictly inside its
mapped unit-margin column. This uses h smallness, not a bound on lam*h. -/
theorem shifted_column_bounds (cut scale a slot b h : ℝ)
    (hs : 1 < scale) (hh : 0 < h) (hhsmall : h < 1/1000)
    (hlo : a+1 ≤ slot) (hhi : slot+1 ≤ b) (hcut : b ≤ cut) :
    BlockGeom.leftStretch cut scale a ≤
      BlockGeom.leftStretch cut scale slot + 16*(scale*h)-h ∧
    BlockGeom.leftStretch cut scale slot + 16*(scale*h)+h ≤
      BlockGeom.leftStretch cut scale b := by
  have ha : a ≤ cut := by linarith
  have hp : slot ≤ cut := by linarith
  rw [BlockGeom.leftStretch_of_le ha, BlockGeom.leftStretch_of_le hp,
    BlockGeom.leftStretch_of_le hcut]
  have hspos : 0 < scale := by linarith
  have hmullo := mul_le_mul_of_nonneg_left hlo hspos.le
  have hmulhi := mul_le_mul_of_nonneg_left hhi hspos.le
  have hmulsmall := mul_lt_mul_of_pos_left hhsmall hspos
  have hmulbig := mul_lt_mul_of_pos_right hs hh
  constructor <;> nlinarith

#print axioms foreign_cap_posX_clear
#print axioms foreign_cap_posY_clear
#print axioms foreign_cap_posZ_front




/-! ## Adapters to U's actual block-indexed key producer -/

theorem rawPluginFirst_boxes (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginFirst kind site h hh hs).boxes =
      firstBoxes kind site.origin h hh hs site.reach site.reach_lt
        (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos := by
  cases kind with
  | rootZX => exact capSlotPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootZY => exact rootZYRootPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootYX => exact rootYXRootPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootYZ => exact rootYZRootPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeXY => exact bridgeXYXPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeXZ => exact bridgeXZXPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeYZ =>
    exact bridgeYZZPlate_boxes site.origin h hh hs site.reach site.reach_lt
      (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos

theorem rawPluginSecond_boxes (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginSecond kind site h hh hs).boxes =
      secondBoxes kind site.origin h hh hs site.reach site.reach_lt
        (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos := by
  cases kind with
  | rootZX => exact stdHostPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootZY => exact rootZYHostPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootYX => exact rootYXHostPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootYZ => exact rootYZHostPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeXY => exact bridgeXYYPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeXZ => exact bridgeXZZPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeYZ =>
    exact bridgeYZYPlate_boxes site.origin h hh hs site.reach site.reach_lt
      (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos

theorem rawPluginWedge_boxes (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (rawPluginWedge kind site h hh hs).boxes =
      wedgeBoxes kind site.origin h hh hs site.reach site.reach_lt
        (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos := by
  cases kind with
  | rootZX => exact stdWedgePlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootZY => exact rootZYWedgePlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootYX => exact rootYXWedgePlate_boxes site.origin h hh hs site.reach site.reach_lt
  | rootYZ => exact rootYZWedgePlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeXY => exact bridgeXYWPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeXZ => exact bridgeXZWPlate_boxes site.origin h hh hs site.reach site.reach_lt
  | bridgeYZ =>
    exact bridgeYZWPlate_boxes site.origin h hh hs site.reach site.reach_lt
      (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos

noncomputable def rawPluginWedge_shape (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    FrontShape (rawPluginWedge kind site h hh hs) kind.wedgeFree :=
  raw_frontShape kind site.origin h hh hs site.reach site.reach_lt
    (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos
    _ (rawPluginWedge_boxes kind site h hh hs)

theorem rawPlugin_key (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    LocalKey (rawPluginFirst kind site h hh hs) (rawPluginSecond kind site h hh hs)
      (rawPluginWedge kind site h hh hs) kind.wedgeFree :=
  raw_localKey kind site.origin h hh hs site.reach site.reach_lt
    (site.scale*h) site.scale (site.thickness_lt hh) site.scale_pos _ _ _
    (rawPluginWedge_boxes kind site h hh hs)
    (rawPluginFirst_boxes kind site h hh hs) (rawPluginSecond_boxes kind site h hh hs)

theorem rawPluginWedge_in_stretch (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (hk : kind ≠ .bridgeYZ) :
    BlockGeom.InStretchRegion site.cut (rawPluginWedge kind site h hh hs) := by
  intro hn
  have he : kind.wedgeAxis = .x := by simpa only [rawPluginWedge_normal] using hn
  cases kind <;> simp_all [PluginKind.wedgeAxis]

/-- Shape of the ACTUAL placed key, not an independent key geometry. -/
noncomputable def placedPluginWedge_shape (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    FrontShape (placedPluginWedge kind site h hh hs) kind.wedgeFree := by
  unfold placedPluginWedge placePluginPart
  split_ifs with hk
  · exact rawPluginWedge_shape kind site h hh hs
  · exact (rawPluginWedge_shape kind site h hh hs).stretch site.cut site.scale site.scale_pos
      (rawPluginWedge_in_stretch kind site h hh hs hk)

theorem placedPluginWedge_shape_envelope (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (placedPluginWedge_shape kind site h hh hs).envelope =
      if kind = .bridgeYZ then wedgeEnvelope kind site.origin h hh
      else BlockGeom.mapBox (BlockGeom.xStretchAxes site.cut site.scale site.scale_pos)
        (wedgeEnvelope kind site.origin h hh) := by
  cases kind <;> rfl

/-- Exact local faces and five blockers after the actual placement. -/
theorem placedPlugin_key (kind : PluginKind) (site : PluginSite)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (hX : kind.firstAxis = .x ∨ kind.secondAxis = .x → site.cut ≤ site.origin .x-h) :
    LocalKey (placedPluginFirst kind site h hh hs) (placedPluginSecond kind site h hh hs)
      (placedPluginWedge kind site h hh hs) kind.wedgeFree := by
  unfold placedPluginFirst placedPluginSecond placedPluginWedge placePluginPart
  split_ifs with hk
  · exact rawPlugin_key kind site h hh hs
  · exact (rawPlugin_key kind site h hh hs).stretch site.cut site.scale site.scale_pos
      (rawPluginFirst_in_stretch kind site h hh hs hX)
      (rawPluginSecond_in_stretch kind site h hh hs hX)
      (rawPluginWedge_in_stretch kind site h hh hs hk)

section ActualKeys

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {layout : GlobalLayout frame}

noncomputable def key_frontShape (t : XYLayout layout) (i : Fin (numBlocks frame.graph)) :
    FrontShape (t.keyPlate i) (t.keyHosts i).kind.wedgeFree :=
  placedPluginWedge_shape (t.keyHosts i).kind (t.keySite i)
    layout.h layout.hpos layout.hsmall

theorem key_localKey (t : XYLayout layout) (i : Fin (numBlocks frame.graph)) :
    LocalKey (t.keyFirst i) (t.keySecond i) (t.keyPlate i) (t.keyHosts i).kind.wedgeFree :=
  placedPlugin_key (t.keyHosts i).kind (t.keySite i) layout.h layout.hpos layout.hsmall
    (t.pluginSite_identity (t.keyHosts i))

theorem key_posX_front_right_of_cut (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootYX ∨
      (t.keyHosts i).kind = .bridgeXY ∨ (t.keyHosts i).kind = .bridgeXZ) :
    globalCut frame < (key_frontShape t i).envelope.hi .x := by
  change globalCut frame < (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x
  rw [placedPluginWedge_shape_envelope]
  have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
  have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
  have hh := layout.hpos
  rcases hk with hk | hk | hk | hk
  all_goals
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
      BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz]
    rw [BlockGeom.leftStretch_of_ge (by dsimp [globalCut]; linarith)]
    dsimp [globalCut]
    linarith

theorem key_posX_front_above_min (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootYX ∨
      (t.keyHosts i).kind = .bridgeXY ∨ (t.keyHosts i).kind = .bridgeXZ) :
    globalSupportMin frame-layout.h ≤ (key_frontShape t i).envelope.hi .x := by
  change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x
  rw [placedPluginWedge_shape_envelope]
  have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
  have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
  have hh := layout.hpos
  rcases hk with hk | hk | hk | hk
  all_goals
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
      BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz]
    rw [BlockGeom.leftStretch_of_ge (by dsimp [globalCut]; linarith)]
    linarith

/-- The entire routed Y profile, including far trees, is behind every +x
key front. This consumes only the actual reference-route left restriction
and the actual common stretch; no finite route bounding box is assumed. -/
theorem posX_front_misses_Y_route (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : ∀ v, (frame.rectangle v).normal = .y →
      ∀ p ∈ (r.reference v).carrier, p 0 ≤ globalCut frame-9/100) (v : V)
    (hv : (frame.rectangle v).normal = .y) (a : Box)
    (hfront : globalCut frame < a.hi .x) :
    Disjoint (r.finalRoute v).carrier
      (FrontShadow a .posX .y (frame.rectangle v).support layout.h) := by
  apply Set.disjoint_left.mpr
  intro y hy hs
  simp only [XYLayout.RoutedCores.finalRoute, hv, reduceCtorEq, if_false,
    BlockGeom.stretchProfile, BlockGeom.mapProfile_carrier] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  have hleft := hroute v hv p hp
  have hstretch := BlockGeom.leftStretch_le_self
    (L := globalCut frame) (x := p 0)
    (globalScale_gt_one frame layout.hpos layout.hsmall).le
  have hfront' := hs.2 0
  change a.hi .x ≤ BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
    (p 0) at hfront'
  linarith

theorem key_posX_front_misses_Y_route (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : ∀ v, (frame.rectangle v).normal = .y →
      ∀ p ∈ (r.reference v).carrier, p 0 ≤ globalCut frame-9/100)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootYX ∨
      (t.keyHosts i).kind = .bridgeXY ∨ (t.keyHosts i).kind = .bridgeXZ)
    (v : V) (hv : (frame.rectangle v).normal = .y) :
    Disjoint (r.finalRoute v).carrier
      (FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
        (frame.rectangle v).normal (frame.rectangle v).support layout.h) := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hk with hk | hk | hk | hk <;> simp [hk, PluginKind.wedgeFree]
  simp only [hd, hv]
  exact posX_front_misses_Y_route t r hroute v hv _ (key_posX_front_right_of_cut t i hk)

/-- The full +x front projects into the actual cap host's finite reference
window. No bound is imposed in its infinite x direction. -/
theorem row_key_shadow_subset_cap_box (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (cap host : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ cap = (t.keyHosts i).first ∧
        host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ cap = (t.keyHosts i).second ∧
        host = (t.keyHosts i).first)) (support : ℝ) :
    FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
      .x support layout.h ⊆ (layout.capReferenceBox cap host).closed := by
  have hh := layout.hpos
  have hs := layout.hsmall
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, PluginKind.wedgeFree]
    apply posX_frontShadow_subset_rect
    all_goals
      simp only [key_frontShape, placedPluginWedge_shape_envelope, hk, reduceCtorEq, if_false]
      norm_num [hk,
        BlockGeom.mapBox, BlockGeom.xStretchAxes, wedgeEnvelope, envelopeLo, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin,
        GlobalLayout.capReferenceBox, BlockGeom.rectangle, Pi.add_apply, Gadgets.xyz] <;> linarith

/-- The low root-Y/X and ordinary XY bridge keys use the actual edge's
private macro height, including the bridge's -1/4 vertical offset. -/
theorem low_key_shadow_subset_xy_box (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (y x : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧
        x = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧
        x = (t.keyHosts i).first)) (support : ℝ) :
    FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
      .x support layout.h ⊆ (t.xyReferenceBox y x).closed := by
  have hh := layout.hpos
  have hs := layout.hsmall
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, PluginKind.wedgeFree]
    apply posX_frontShadow_subset_rect
    all_goals
      simp only [key_frontShape, placedPluginWedge_shape_envelope, hk, reduceCtorEq, if_false]
      norm_num [hk,
        BlockGeom.mapBox, BlockGeom.xStretchAxes, wedgeEnvelope, envelopeLo, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin,
        XYLayout.xyReferenceBox, BlockGeom.rectangle, Pi.add_apply, Gadgets.xyz] <;> linarith

/-- Whole-original exclusion from the already proved reference-envelope
separation. This retains routes, all ports, frames and foreign far trees. -/
theorem originalX_front_empty_of_host_envelope {w : Plate} {d : Dir}
    (shape : FrontShape w d) (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (host v : V) (hne : v ≠ host)
    (hhost : (frame.rectangle host).normal = .x)
    (hv : (frame.rectangle v).normal = .x)
    (hshadow : FrontShadow shape.envelope d .x (frame.rectangle v).support layout.h ⊆
      t.referenceEnvelope r.reference host) :
    Disjoint (FrontRegion w d) (r.originalPlate v).solid := by
  apply shape.front_empty_of_shadow
  simp only [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness, hv]
  apply Set.disjoint_left.mpr
  intro p hp hs
  exact Set.disjoint_left.mp
    (GlueMotion.actual_reference_envelopes_disjoint t r.reference hroute hne
      (hv.trans hhost.symm) (by simp [hv]))
    (GlueMotion.actual_X_original_in_envelope t r v hv hp) (hshadow hs)

theorem row_key_front_empty_foreign_X (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (cap host v : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ cap = (t.keyHosts i).first ∧
        host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ cap = (t.keyHosts i).second ∧
        host = (t.keyHosts i).first))
    (hv : (frame.rectangle v).normal = .x) (hne : v ≠ host) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  have hz : (frame.rectangle cap).normal = .z := by
    rcases hk with ⟨hk, rfl, _⟩ | ⟨hk, rfl, _⟩
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hx : (frame.rectangle host).normal = .x := by
    rcases hk with ⟨hk, _, rfl⟩ | ⟨hk, _, rfl⟩
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have he : frame.graph.Adj cap host := by
    rcases hk with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact (t.keyHosts i).edge
    · exact (t.keyHosts i).edge.symm
  apply originalX_front_empty_of_host_envelope (key_frontShape t i) t r hroute host v hne hx hv
  exact (row_key_shadow_subset_cap_box t i cap host hk _).trans
    (GlueMotion.reference_cap_box_subset t r.reference cap host hz he)

theorem low_key_front_empty_foreign_X (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (y x v : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧
        x = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧
        x = (t.keyHosts i).first))
    (hv : (frame.rectangle v).normal = .x) (hne : v ≠ x) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  have hy : (frame.rectangle y).normal = .y := by
    rcases hk with ⟨hk, rfl, _⟩ | ⟨hk, rfl, _⟩
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hx : (frame.rectangle x).normal = .x := by
    rcases hk with ⟨hk, _, rfl⟩ | ⟨hk, _, rfl⟩
    · simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have he : frame.graph.Adj x y := by
    rcases hk with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact (t.keyHosts i).edge.symm
    · exact (t.keyHosts i).edge
  apply originalX_front_empty_of_host_envelope (key_frontShape t i) t r hroute x v hne hx hv
  exact (low_key_shadow_subset_xy_box t i y x hk _).trans
    (GlueMotion.reference_xy_box_subset t r.reference y x hy hx he)

/-- For every +x key its actual X host's ENTIRE normal slab is behind the
front plane. No route or fixed-patch restriction is needed for this host. -/
theorem posX_key_front_empty_X_host (t : XYLayout layout) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) (host : V)
    (hk : (((t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootYX) ∧
        host = (t.keyHosts i).second) ∨
      (((t.keyHosts i).kind = .bridgeXY ∨ (t.keyHosts i).kind = .bridgeXZ) ∧
        host = (t.keyHosts i).first)) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate host).solid := by
  have hn : (frame.rectangle host).normal = .x := by
    rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · rcases hk with hk | hk <;>
        simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
    · rcases hk with hk | hk <;>
        simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩ <;>
      rcases hk with hk | hk <;> simp [hk, PluginKind.wedgeFree]
  apply (key_frontShape t i).front_empty_of_rear_slab
  · simpa only [r.originalPlate_normal, hd] using hn
  · simp only [r.originalPlate_support, r.originalPlate_thickness, hd, Dir.axis]
    change _ < (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x
    rw [placedPluginWedge_shape_envelope]
    have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
    have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
    have hh := layout.hpos
    rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ <;> rcases hk with hk | hk
    all_goals
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      rw [BlockGeom.leftStretch_of_ge (by dsimp [globalCut]; linarith)]
      linarith

theorem row_key_front_empty_X (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (cap host v : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ cap = (t.keyHosts i).first ∧
        host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ cap = (t.keyHosts i).second ∧
        host = (t.keyHosts i).first)) (hv : (frame.rectangle v).normal = .x) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  by_cases he : v = host
  · subst v
    apply posX_key_front_empty_X_host t r i host
    rcases hk with ⟨hk, _, hh⟩ | ⟨hk, _, hh⟩
    · exact Or.inl ⟨Or.inl hk, hh⟩
    · exact Or.inr ⟨Or.inr hk, hh⟩
  · exact row_key_front_empty_foreign_X t r hroute i cap host v hk hv he

theorem low_key_front_empty_X (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (y x v : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧
        x = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧
        x = (t.keyHosts i).first)) (hv : (frame.rectangle v).normal = .x) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  by_cases he : v = x
  · subst v
    apply posX_key_front_empty_X_host t r i x
    rcases hk with ⟨hk, _, hh⟩ | ⟨hk, _, hh⟩
    · exact Or.inl ⟨Or.inr hk, hh⟩
    · exact Or.inr ⟨Or.inl hk, hh⟩
  · exact low_key_front_empty_foreign_X t r hroute i y x v hk hv he

/-- All four +x template kinds against ALL whole X originals, including
both assigned hosts whenever they have X normal, under raw routing only. -/
theorem key_posX_front_empty_X (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootYX ∨
      (t.keyHosts i).kind = .bridgeXY ∨ (t.keyHosts i).kind = .bridgeXZ)
    (v : V) (hv : (frame.rectangle v).normal = .x) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  rcases hk with hk | hk | hk | hk
  · exact row_key_front_empty_X t r hroute i _ _ v (Or.inl ⟨hk, rfl, rfl⟩) hv
  · exact low_key_front_empty_X t r hroute i _ _ v (Or.inl ⟨hk, rfl, rfl⟩) hv
  · exact low_key_front_empty_X t r hroute i _ _ v (Or.inr ⟨hk, rfl, rfl⟩) hv
  · exact row_key_front_empty_X t r hroute i _ _ v (Or.inr ⟨hk, rfl, rfl⟩) hv

/-- A private cap-row key is transversely below every Y support slab.
Consequently ALL Y original material is excluded, even without routing. -/
theorem row_key_front_empty_Y (t : XYLayout layout) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .bridgeXZ)
    (v : V) (hv : (frame.rectangle v).normal = .y) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hk with hk | hk <;> simp [hk, PluginKind.wedgeFree]
  apply (key_frontShape t i).front_empty_of_transverse_slab
  · simp only [r.originalPlate_normal, hv, hd]
    decide
  · left
    simp only [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness, hv]
    change (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y < _
    rw [placedPluginWedge_shape_envelope]
    have hh := layout.hpos
    have hs := layout.hsmall
    have hmin := globalSupportMin_le frame v
    rcases hk with hk | hk
    · have hb := globalPrivateSlot_inside frame (layout.depth (t.keyHosts i).first).val
        (layout.index (t.keyHosts i).second)
      have hfar := globalCapOrigin_far frame (layout.depth (t.keyHosts i).first).val
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.xPort, globalXPort]
      linarith [hb.2]

    · have hb := globalPrivateSlot_inside frame (layout.depth (t.keyHosts i).second).val
        (layout.index (t.keyHosts i).first)
      have hfar := globalCapOrigin_far frame (layout.depth (t.keyHosts i).second).val
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.xPort, globalXPort]
      linarith [hb.2]

/-- Every Y original other than the low key's Y host is excluded in full.
The actual material-entry theorem produces a real XY window; distinct band
heights then contradict the key's own closed window, including boundaries. -/
theorem low_key_front_empty_foreign_Y (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (y x v : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧
        x = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧
        x = (t.keyHosts i).first))
    (hv : (frame.rectangle v).normal = .y) (hne : v ≠ y) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hk with ⟨hk, _, _⟩ | ⟨hk, _, _⟩ <;> simp [hk, PluginKind.wedgeFree]
  have hkind : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootYX ∨
      (t.keyHosts i).kind = .bridgeXY ∨ (t.keyHosts i).kind = .bridgeXZ := by
    rcases hk with ⟨hk, _, _⟩ | ⟨hk, _, _⟩
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hf := (key_frontShape t i).front_subset hp
  have hxp : (key_frontShape t i).envelope.hi .x ≤ p .x := by
    simpa only [hd] using hf.1
  have hw : Axis.x.project p ∈ (t.xyReferenceBox y x).closed :=
    low_key_shadow_subset_xy_box t i y x hk (p .x)
      (frontPrism_project hf (by linarith [layout.hpos]) (by linarith [layout.hpos]))
  obtain ⟨v', _, _, hw'⟩ := r.y_original_x_entry hroute v hv hq
    ((key_posX_front_above_min t i hkind).trans hxp)
  exact GlueMotion.band_points_different_height t hne.symm
    (GlueMotion.xy_reference_height_bounds t y x hw)
    (GlueMotion.xy_reference_height_bounds t v v' hw') rfl

/-- Per-port, rather than global-support, right bound for ALL ordinary,
root-Y and bridge profiles retained in a low Y macro. -/
theorem macro_port_right_bound {d : BlockGeom.XYBandData} (p : XYMacro.Port d)
    {q : Rect} (hq : q ∈ p.profile.rectangles) : q.hi 0 ≤ p.placement.a+6*d.h := by
  cases hk : p.role with
  | ordinary =>
    have hq' : q ∈ p.placement.profile.rectangles := by simpa [XYMacro.Port.profile, hk] using hq
    unfold BlockGeom.XYBandPort.profile at hq'
    split_ifs at hq' with hf
    · rw [BlockGeom.xyYReceiverProfile_rectangles] at hq'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq'
      have hb := (BlockGeom.xyYReceiverRect_bounds d.L p.placement.a p.placement.height
        d.h d.hpos d.hsmall p.placement.arm_room j).2.1
      linarith [d.hpos]
    · rw [BlockGeom.xyYSenderProfile_rectangles] at hq'
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq'
      have hb := (BlockGeom.xyYSenderRect_bounds d.L p.placement.a p.placement.height
        d.h d.hpos d.hsmall p.placement.arm_room j).2.1
      linarith [d.hpos]
  | rootY =>
    simp only [XYMacro.Port.profile, hk, rootYXRootProfile_rectangles,
      rootYXRootRects, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      norm_num [XYMacro.Port.origin, XYMacro.Port.reach, Gadgets.xyz, Gadgets.rawRect, Gadgets.uv] <;>
      linarith [d.hpos]
  | bridge =>
    simp only [XYMacro.Port.profile, hk, bridgeXYYProfile_rectangles,
      bridgeXYYRects, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [XYMacro.Port.origin, XYMacro.Port.reach, Gadgets.xyz, Gadgets.rawRect, Gadgets.uv] <;>
      linarith [d.hpos]

theorem macro_right_entry (t : XYLayout layout) (y : V) {u : PlanePoint}
    (hu : u ∈ (t.finalProfile y).carrier)
    (hx : globalSupportMin frame-layout.h ≤ u 0) :
    ∃ v, (frame.rectangle v).normal = .x ∧ frame.graph.Adj v y ∧
      u 0 ≤ (frame.rectangle v).support+6*layout.h ∧
      (t.port y v).placement.height-1 ≤ u 1 ∧ u 1 ≤ (t.port y v).placement.height+1 := by
  obtain ⟨q, hq, huq⟩ := hu
  rw [t.finalProfile_rectangles] at hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  have hup : u 0 ≤ BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
      (a.hi 0) := (huq 0).2
  have hls := BlockGeom.leftStretch_le_self
    (L := globalCut frame) (x := a.hi 0) (globalScale_gt_one frame layout.hpos layout.hsmall).le
  rcases List.mem_append.mp ha with ha | ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      norm_num [BlockGeom.XYBandData.spine, BlockGeom.XYBandData.collar,
        BlockGeom.rectangle, XYLayout.bandData, globalCut] at hup hls <;>
      exact (by linarith [layout.hsmall] : False).elim
  · obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
    obtain ⟨v, hv, he, rfl⟩ := (t.mem_ports y p).mp hp
    have hr := macro_port_right_bound (t.port y v) hap
    have hz := (t.port y v).rect_height_window hap
    refine ⟨v, hv, he, (hup.trans hls).trans hr, ?_, ?_⟩
    · exact hz.1.trans (huq 1).1
    · exact (huq 1).2.trans hz.2

/-- Exhaustive actual-material localization: a Y point sufficiently far
right lies in its complete macro. Routes and ALL cap patches are excluded
from this halfspace using the actual reference restrictions and slots. -/
theorem originalY_right_point_in_macro (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (y : V)
    (hy : (frame.rectangle y).normal = .y) {u : Point}
    (hu : u ∈ (r.originalPlate y).solid)
    (hx : globalSupportMin frame-layout.h ≤ u .x) :
    Axis.y.project u ∈ (t.finalProfile y).carrier := by
  have hprof := ((mem_solid_iff (r.originalPlate y) u).mp hu).2.2
  have hprof' : Axis.y.project u ∈ (r.hostProfile y).carrier := by
    simpa only [r.originalPlate_normal, hy, r.originalPlate_profile y (by simp [hy])] using hprof
  obtain ⟨a, ha, hua⟩ := hprof'
  rcases (r.mem_hostProfile_rectangles y a).mp ha with ha | ⟨p, hp, ha⟩
  · have hm : Axis.y.project u ∈ (r.finalRoute y).carrier := ⟨a, ha, hua⟩
    have he : (r.finalRoute y).carrier = GlueMotion.realizationPhi layout '' (r.reference y).carrier := by
      simp [XYLayout.RoutedCores.finalRoute, hy, BlockGeom.stretchProfile,
        BlockGeom.mapProfile_carrier, GlueMotion.realizationPhi]
    rw [he] at hm
    obtain ⟨w, hw, heq⟩ := hm
    have hw0 := hroute.left y hy w hw
    have hc : BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h) (w 0) = u .x := by
      simpa using congrArg (fun a : PlanePoint => a 0) heq
    have hls := BlockGeom.leftStretch_le_self (L := globalCut frame) (x := w 0)
      (globalScale_gt_one frame layout.hpos layout.hsmall).le
    dsimp [globalCut] at hw0
    exact (by linarith [layout.hsmall] : False).elim
  · have hmat : Axis.y.project u ∈ p.profile.carrier := ⟨a, ha, hua⟩
    have hcases : p ∈ layout.capHostPatches y ∨ p = t.macroPatch y := by
      classical
      by_cases hm : t.hasMacro y
      · simpa [XYLayout.fixedPatches, hy, hm] using hp
      · exact Or.inl (by simpa [XYLayout.fixedPatches, hy, hm] using hp)
    rcases hcases with hp | rfl
    · obtain ⟨z, _, _, hb⟩ := layout.capHostPatches_in_referenceBox y p hp
      have hbox := hb hmat
      simp only [hy, reduceIte] at hbox
      have hu' := (hbox 0).2
      change u .x ≤ BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        ((layout.xPort z y).eta+1) at hu'
      have hls := BlockGeom.leftStretch_le_self (L := globalCut frame)
        (x := (layout.xPort z y).eta+1) (globalScale_gt_one frame layout.hpos layout.hsmall).le
      have hfar := (layout.xPort z y).row_high.trans (globalCapOrigin_far frame (layout.depth z).val)
      exact (by linarith [layout.hsmall] : False).elim
    · exact hmat

theorem low_key_front_after_host_six (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (y x : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ x = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ x = (t.keyHosts i).first)) :
    (frame.rectangle x).support+6*layout.h < (key_frontShape t i).envelope.hi .x := by
  change _ < (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x
  rw [placedPluginWedge_shape_envelope]
  have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
  have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
  have hh := layout.hpos
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
      BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz]
    rw [BlockGeom.leftStretch_of_ge (by dsimp [globalCut]; linarith)]
    linarith

/-- The two low macro key kinds against EVERY whole Y original, including
their actual Y host. No full-front or material safety premise remains. -/
theorem low_key_front_empty_Y (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (y x v : V)
    (hk : ((t.keyHosts i).kind = .rootYX ∧ y = (t.keyHosts i).first ∧ x = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXY ∧ y = (t.keyHosts i).second ∧ x = (t.keyHosts i).first))
    (hv : (frame.rectangle v).normal = .y) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hk with ⟨hk, _, _⟩ | ⟨hk, _, _⟩ <;> simp [hk, PluginKind.wedgeFree]
  have hkind : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootYX ∨
      (t.keyHosts i).kind = .bridgeXY ∨ (t.keyHosts i).kind = .bridgeXZ := by
    rcases hk with ⟨hk, _, _⟩ | ⟨hk, _, _⟩
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hf := (key_frontShape t i).front_subset hp
  have hxp : (key_frontShape t i).envelope.hi .x ≤ p .x := by simpa only [hd] using hf.1
  have hright := (key_posX_front_above_min t i hkind).trans hxp
  have hw : Axis.x.project p ∈ (t.xyReferenceBox y x).closed :=
    low_key_shadow_subset_xy_box t i y x hk (p .x)
      (frontPrism_project hf (by linarith [layout.hpos]) (by linarith [layout.hpos]))
  obtain ⟨v', _, _, hx', hl, hu⟩ := macro_right_entry t v
    (originalY_right_point_in_macro t r hroute v hv hq hright) hright
  have hw' : ![(frame.rectangle v).support, p .z] ∈ (t.xyReferenceBox v v').closed := by
    intro j
    fin_cases j
    · change (frame.rectangle v).support-1 ≤ (frame.rectangle v).support ∧
        (frame.rectangle v).support ≤ (frame.rectangle v).support+1
      constructor <;> linarith
    · exact ⟨hl, hu⟩
  have he : x = v' := by
    by_contra hn
    exact GlueMotion.xy_reference_different_height t hn hw hw' rfl
  subst v'
  change p .x ≤ (frame.rectangle x).support+6*layout.h at hx'
  linarith [low_key_front_after_host_six t i y x hk]

/-- The exact x interval of all three private-column key kinds lies in the
mapped unit slot. Ordinary YZ is direct-final and uses shifted_column_bounds. -/
theorem key_column_x_bounds (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (cap host : V)
    (hk : ((t.keyHosts i).kind = .rootZY ∧ cap = (t.keyHosts i).first ∧
        host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .rootYZ ∧ cap = (t.keyHosts i).second ∧
        host = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .bridgeYZ ∧ cap = (t.keyHosts i).first ∧
        host = (t.keyHosts i).second)) :
    BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
      ((layout.yPort cap host).xi-1) ≤ (key_frontShape t i).envelope.lo .x ∧
    (key_frontShape t i).envelope.hi .x ≤
      BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        ((layout.yPort cap host).xi+1) := by
  have hh := layout.hpos
  have hs := layout.hsmall
  have hscale := globalScale_gt_one frame hh hs
  have hmono := BlockGeom.leftStretch_strictMono (L := globalCut frame)
    (lt_trans zero_lt_one hscale)
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  · change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ∧
      (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
    rw [placedPluginWedge_shape_envelope]
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
      BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz]
    constructor <;> apply hmono.monotone <;> linarith
  · change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ∧
      (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
    rw [placedPluginWedge_shape_envelope]
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
      BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz]
    constructor <;> apply hmono.monotone <;> linarith
  · have hb := shifted_column_bounds (globalCut frame) (globalScale frame layout.h)
      ((layout.yPort (t.keyHosts i).first (t.keyHosts i).second).xi-1)
      ((layout.yPort (t.keyHosts i).first (t.keyHosts i).second).xi)
      ((layout.yPort (t.keyHosts i).first (t.keyHosts i).second).xi+1)
      layout.h hscale hh hs (by linarith) (by linarith)
      (layout.every_yPort_left_of_cut _ _)
    change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ∧
      (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
    rw [placedPluginWedge_shape_envelope]
    simpa only [hk, if_true, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz, GlobalCaps.yzOriginX,
      GlobalLayout.capData, globalCapData, sub_eq_add_neg] using hb

/-- Complete X originals cannot meet a private-column front: their entire
normal slabs are to the right of the transverse x interval. This includes
the root-Y/Z's UNBOUNDED upward front and requires no route assumption. -/
theorem column_key_front_empty_X (t : XYLayout layout) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) (cap host v : V)
    (hk : ((t.keyHosts i).kind = .rootZY ∧ cap = (t.keyHosts i).first ∧
        host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .rootYZ ∧ cap = (t.keyHosts i).second ∧
        host = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .bridgeYZ ∧ cap = (t.keyHosts i).first ∧
        host = (t.keyHosts i).second)) (hv : (frame.rectangle v).normal = .x) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  apply (key_frontShape t i).front_empty_of_transverse_slab
  · simp only [r.originalPlate_normal, hv]
    rcases hk with ⟨hk, _, _⟩ | ⟨hk, _, _⟩ | ⟨hk, _, _⟩ <;>
      simp [hk, PluginKind.wedgeFree, Dir.axis]
  · left
    simp only [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness, hv]
    have hb := (key_column_x_bounds t i cap host hk).2
    have hm := BlockGeom.leftStretch_le_self
      (L := globalCut frame) (x := (layout.yPort cap host).xi+1)
      (globalScale_gt_one frame layout.hpos layout.hsmall).le
    have hc := layout.every_yPort_left_of_cut cap (layout.yPort cap host)
    dsimp [globalCut] at hc
    linarith [globalSupportMin_le frame v, layout.hsmall]

/-- All seven actual keys have their whole closed front clear of EVERY
complete X original. This is already a full-material realization statement. -/
theorem key_front_empty_X (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (v : V) (hv : (frame.rectangle v).normal = .x) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  cases hk : (t.keyHosts i).kind with
  | rootZX => simpa only [hk] using key_posX_front_empty_X t r hroute i (Or.inl hk) v hv
  | rootZY => simpa only [hk] using column_key_front_empty_X t r i _ _ v (Or.inl ⟨hk, rfl, rfl⟩) hv
  | rootYX => simpa only [hk] using key_posX_front_empty_X t r hroute i (Or.inr (Or.inl hk)) v hv
  | rootYZ => simpa only [hk] using column_key_front_empty_X t r i _ _ v (Or.inr (Or.inl ⟨hk, rfl, rfl⟩)) hv
  | bridgeXY => simpa only [hk] using key_posX_front_empty_X t r hroute i (Or.inr (Or.inr (Or.inl hk))) v hv
  | bridgeXZ => simpa only [hk] using key_posX_front_empty_X t r hroute i (Or.inr (Or.inr (Or.inr hk))) v hv
  | bridgeYZ => simpa only [hk] using column_key_front_empty_X t r i _ _ v (Or.inr (Or.inr ⟨hk, rfl, rfl⟩)) hv

theorem key_posY_shadow_subset_cap_box (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZY ∨ (t.keyHosts i).kind = .bridgeYZ)
    (support : ℝ) :
    FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
      .y support layout.h ⊆ GlueMotion.realizationPhi layout ''
        (layout.capReferenceBox (t.keyHosts i).first (t.keyHosts i).second).closed := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posY := by
    rcases hk with hk | hk <;> simp [hk, PluginKind.wedgeFree]
  have hb := key_column_x_bounds t i (t.keyHosts i).first (t.keyHosts i).second
    (show _ from by
      rcases hk with hk | hk
      · exact Or.inl ⟨hk, rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨hk, rfl, rfl⟩))
  change _ ⊆ BlockGeom.coordinateHomeomorph
    (BlockGeom.xStretchPlaneAxes (globalCut frame) (globalScale frame layout.h)
      (lt_trans zero_lt_one (globalScale_gt_one frame layout.hpos layout.hsmall))) '' _
  rw [← BlockGeom.mapRect_closed]
  simp only [hd]
  apply posY_frontShadow_subset_rect
  · exact hb.1
  · exact hb.2
  · change (frame.rectangle (t.keyHosts i).first).support-1 ≤
      (placedPluginWedge_shape _ _ _ _ _).envelope.lo .z
    rw [placedPluginWedge_shape_envelope]
    rcases hk with hk | hk
    all_goals
      simp only [hk, reduceCtorEq, if_false, if_true, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      linarith [layout.hpos, layout.hsmall]
  · change (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z ≤
      (frame.rectangle (t.keyHosts i).first).support+1
    rw [placedPluginWedge_shape_envelope]
    rcases hk with hk | hk
    all_goals
      simp only [hk, reduceCtorEq, if_false, if_true, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      linarith [layout.hpos, layout.hsmall]

theorem originalY_front_empty_of_host_envelope {w : Plate} {d : Dir}
    (shape : FrontShape w d) (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (host v : V) (hne : v ≠ host)
    (hhost : (frame.rectangle host).normal = .y)
    (hv : (frame.rectangle v).normal = .y)
    (hshadow : FrontShadow shape.envelope d .y (frame.rectangle v).support layout.h ⊆
      GlueMotion.realizationPhi layout '' t.referenceEnvelope r.reference host) :
    Disjoint (FrontRegion w d) (r.originalPlate v).solid := by
  apply shape.front_empty_of_shadow
  simp only [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness, hv]
  apply Set.disjoint_left.mpr
  intro p hp hs
  obtain ⟨a, ha, ea⟩ := GlueMotion.actual_Y_original_in_envelope t r v hv hp
  obtain ⟨b, hb, eb⟩ := hshadow hs
  have hab : a = b := (GlueMotion.realizationPhi layout).injective (ea.trans eb.symm)
  subst b
  exact Set.disjoint_left.mp
    (GlueMotion.actual_reference_envelopes_disjoint t r.reference hroute hne
      (hv.trans hhost.symm) (by simp [hv])) ha hb

/-- Both +y template kinds against every Y original, including the whole
assigned Y host and every old permanent cap/macro patch on foreign Y parts. -/
theorem key_posY_front_empty_Y (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZY ∨ (t.keyHosts i).kind = .bridgeYZ)
    (v : V) (hv : (frame.rectangle v).normal = .y) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posY := by
    rcases hk with hk | hk <;> simp [hk, PluginKind.wedgeFree]
  have hz : (frame.rectangle (t.keyHosts i).first).normal = .z := by
    rcases hk with hk | hk <;>
      simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have hh : (frame.rectangle (t.keyHosts i).second).normal = .y := by
    rcases hk with hk | hk <;>
      simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  by_cases he : v = (t.keyHosts i).second
  · subst v
    apply (key_frontShape t i).front_empty_of_rear_slab
    · simpa only [r.originalPlate_normal, hd] using hh
    · simp only [r.originalPlate_support, r.originalPlate_thickness, hd, Dir.axis]
      change _ < (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y
      rw [placedPluginWedge_shape_envelope]
      rcases hk with hk | hk
      all_goals
        simp only [hk, reduceCtorEq, if_false, if_true, BlockGeom.mapBox, BlockGeom.xStretchAxes,
          OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
          XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
          Pi.add_apply, Gadgets.xyz]
        linarith [layout.hpos]
  · apply originalY_front_empty_of_host_envelope (key_frontShape t i) t r hroute
      (t.keyHosts i).second v he hh hv
    exact (key_posY_shadow_subset_cap_box t i hk _).trans
      (Set.image_mono (GlueMotion.reference_cap_box_subset t r.reference
        (t.keyHosts i).first (t.keyHosts i).second hz (t.keyHosts i).edge))

theorem stretched_cap_columns_owner_eq (cap host cap' host' : V) {u : ℝ}
    (ha : BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        ((layout.yPort cap host).xi-1) ≤ u ∧
      u ≤ BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        ((layout.yPort cap host).xi+1))
    (hb : BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        ((layout.yPort cap' host').xi-1) ≤ u ∧
      u ≤ BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        ((layout.yPort cap' host').xi+1)) : cap = cap' ∧ host = host' := by
  have hm := BlockGeom.leftStretch_strictMono (L := globalCut frame)
    (lt_trans zero_lt_one (globalScale_gt_one frame layout.hpos layout.hsmall))
  have hab := hm.le_iff_le.mp (ha.1.trans hb.2)
  have hba := hm.le_iff_le.mp (hb.1.trans ha.2)
  let a := max ((layout.yPort cap host).xi-1) ((layout.yPort cap' host').xi-1)
  have h1 : (layout.yPort cap host).xi-1 ≤ a ∧ a ≤ (layout.yPort cap host).xi+1 :=
    ⟨le_max_left _ _, max_le (by linarith) hba⟩
  have h2 : (layout.yPort cap' host').xi-1 ≤ a ∧ a ≤ (layout.yPort cap' host').xi+1 :=
    ⟨le_max_right _ _, max_le hab (by linarith)⟩
  obtain ⟨hd, hi⟩ := GlueStaticJoints.privateSlot_eq_of_common_unit
    (frame := frame) h1 h2
  exact ⟨layout.depth_injective hd, layout.index.injective hi⟩

theorem rootYZ_front_plane (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ) :
    (key_frontShape t i).envelope.hi .z = (frame.rectangle (t.keyHosts i).second).support+8*layout.h := by
  change (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z = _
  rw [placedPluginWedge_shape_envelope]
  simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
    OrderIso.refl_apply, wedgeEnvelope, envelopeHi, XYLayout.keySite,
    XYLayout.pluginSite, XYLayout.pluginOrigin, hk, Pi.add_apply, Gadgets.xyz]

theorem rootYZ_shadow_height (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ) {u : PlanePoint} {support : ℝ}
    (hu : u ∈ FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
      .y support layout.h) : (frame.rectangle (t.keyHosts i).second).support+8*layout.h ≤ u 1 := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posZ := by simp [hk, PluginKind.wedgeFree]
  have hz := hu.2 1
  simp only [hd, Dir.axis, Axis.tangent, if_pos rfl] at hz
  simpa only [rootYZ_front_plane t i hk] using hz

theorem rootYZ_shadow_column (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ) {u : PlanePoint} {support : ℝ}
    (hu : u ∈ FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
      .y support layout.h) :
    BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        ((layout.yPort (t.keyHosts i).second (t.keyHosts i).first).xi-1) ≤ u 0 ∧
      u 0 ≤ BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        ((layout.yPort (t.keyHosts i).second (t.keyHosts i).first).xi+1) := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posZ := by simp [hk, PluginKind.wedgeFree]
  have hx := hu.2 0
  simp only [hd, Dir.axis, Axis.tangent, reduceCtorEq, if_false] at hx
  have hb := key_column_x_bounds t i (t.keyHosts i).second (t.keyHosts i).first
    (Or.inr (Or.inl ⟨hk, rfl, rfl⟩))
  exact ⟨hb.1.trans hx.1, hx.2.trans hb.2⟩

/- -/
theorem rootYZ_front_misses_Y_route (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ) (v : V) (hv : (frame.rectangle v).normal = .y) :
    Disjoint (r.finalRoute v).carrier
      (FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
        .y (frame.rectangle v).support layout.h) := by
  classical
  have hy : (frame.rectangle (t.keyHosts i).first).normal = .y := by
    simpa [hk, PluginKind.firstAxis] using (t.keyHosts i).normal_first
  have hz : (frame.rectangle (t.keyHosts i).second).normal = .z := by
    simpa [hk, PluginKind.secondAxis] using (t.keyHosts i).normal_second
  have hdist : layout.distinguishedRootHost (t.keyHosts i).first (t.keyHosts i).second := by
    have hm := t.keyHosts_menuFacts i
    simp only [KeyMenuFacts, hk] at hm
    exact hm.2.2.1
  have hchoice := (t.key_rootYZ_menu i hk).2
  apply Set.disjoint_left.mpr
  intro u hu hs
  simp only [XYLayout.RoutedCores.finalRoute, hv, reduceCtorEq, if_false,
    BlockGeom.stretchProfile, BlockGeom.mapProfile_carrier] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  have hx := rootYZ_shadow_column t i hk hs
  have hheight := rootYZ_shadow_height t i hk hs
  change _ ≤ w 1 at hheight
  have hm := BlockGeom.leftStretch_strictMono (L := globalCut frame)
    (lt_trans zero_lt_one (globalScale_gt_one frame layout.hpos layout.hsmall))
  have hwl : (layout.yPort (t.keyHosts i).second (t.keyHosts i).first).xi-1 ≤ w 0 :=
    hm.le_iff_le.mp hx.1
  have hwu : w 0 ≤ (layout.yPort (t.keyHosts i).second (t.keyHosts i).first).xi+1 :=
    hm.le_iff_le.mp hx.2
  have hwindow : w ∈ layout.capReferenceWindow (t.keyHosts i).second (t.keyHosts i).first := by
    rw [GlobalLayout.capReferenceWindow, if_pos ⟨hy, hdist⟩]
    exact ⟨hwl, hwu, by linarith [layout.hpos]⟩
  have hgate := (hroute.cap (t.keyHosts i).second (t.keyHosts i).first v hz
    (t.keyHosts i).edge.symm (hv.trans hy.symm) _ hchoice w hw hwindow).2
  have htop := (hgate 1).2
  change w 1 ≤ (frame.rectangle (t.keyHosts i).second).support-99/100 at htop
  linarith [layout.hpos]

theorem rootYZRoot_profile_z_upper (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (reach : ℝ) (hr : reach < -1) {u : PlanePoint}
    (hu : u ∈ (rootYZRootProfile o h hh hs reach hr).carrier) : u 1 ≤ o .z+6*h := by
  obtain ⟨q, hq, huq⟩ := hu
  have hb := (huq 1).2
  simp only [rootYZRootProfile_rectangles, rootYZRootRects,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Gadgets.rawRect, Gadgets.uv] at hb <;> linarith

theorem rootY_cap_patch_z_upper (z v : V) {u : PlanePoint}
    (hu : u ∈ (layout.capHostPatch z v (.rootY ⟨layout.yPort z v, true⟩)).profile.carrier) :
    u 1 ≤ (frame.rectangle z).support+6*layout.h := by
  change u ∈ (BlockGeom.stretchProfile (globalCut frame) (globalScale frame layout.h)
    (by linarith [globalScale_gt_one frame layout.hpos layout.hsmall])
    (rootYZRootProfile (Gadgets.xyz (layout.yPort z v).xi (layout.yPort z v).b
      (frame.rectangle z).support) layout.h layout.hpos layout.hsmall (-2) (by norm_num))).carrier at hu
  rw [BlockGeom.stretchProfile, BlockGeom.mapProfile_carrier] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  exact rootYZRoot_profile_z_upper _ _ _ _ _ _ hw

theorem rootYZ_front_misses_cap_patch (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ) (v : V) (hv : (frame.rectangle v).normal = .y)
    (q : CapHosts.Patch layout.h) (hq : q ∈ layout.capHostPatches v) :
    Disjoint q.profile.carrier
      (FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
        .y (frame.rectangle v).support layout.h) := by
  obtain ⟨z, _, p, hp, rfl⟩ := (layout.mem_capHostPatches v q).mp hq
  apply Set.disjoint_left.mpr
  intro u hu hs
  have hb := layout.capChoice_patch_in_referenceBox z v hp hu
  simp only [hv, reduceCtorEq, if_false] at hb
  have hcolumn := hb 0
  change BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
      ((layout.yPort z v).xi-1) ≤ u 0 ∧
    u 0 ≤ BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
      ((layout.yPort z v).xi+1) at hcolumn
  obtain ⟨heZ, heV⟩ := stretched_cap_columns_owner_eq (t.keyHosts i).second
    (t.keyHosts i).first z v (rootYZ_shadow_column t i hk hs) hcolumn
  subst z
  subst v
  have he : p = .rootY ⟨layout.yPort (t.keyHosts i).second (t.keyHosts i).first, true⟩ :=
    Option.some.inj (hp.symm.trans (t.key_rootYZ_menu i hk).2)
  subst p
  have hupper := rootY_cap_patch_z_upper _ _ hu
  have hlower := rootYZ_shadow_height t i hk hs
  linarith [layout.hpos]

theorem rootYZ_front_misses_macro (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ) (v : V) :
    Disjoint (t.macroPatch v).profile.carrier
      (FrontShadow (key_frontShape t i).envelope (t.keyHosts i).kind.wedgeFree
        .y (frame.rectangle v).support layout.h) := by
  apply Set.disjoint_left.mpr
  rintro u ⟨q, hq, hu⟩ hs
  have hb := (t.final_rect_bounds v hq).2.2
  have hu' := (hu 1).2.trans hb
  have hl := rootYZ_shadow_height t i hk hs
  linarith [t.band_below_all_caps v (t.keyHosts i).second, layout.hpos]

/-- A fully instantiated global exclusion: every root-Y/X or ordinary-X/Y
key has its whole infinite front clear of EVERY complete cap, irrespective
of cap depth, support, tree, or removal order. The caps here are U's actual
whole cap plates, including all permanent receivers and bridge frames. -/
theorem rootZ_X_port_right {d : BlockGeom.Caps.Data} (p : BlockGeom.Caps.XPort d)
    {a : Rect} (ha : a ∈ BlockGeom.Caps.keyX d p) : a.hi 0 ≤ p.a+6*d.h := by
  simp only [BlockGeom.Caps.keyX, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    dsimp [BlockGeom.Caps.keyXArm, BlockGeom.Caps.keyXBar, BlockGeom.Caps.keyXLeft,
      BlockGeom.Caps.keyXRight, BlockGeom.rectangle] <;> linarith [d.hpos]

theorem rootZ_Y_port_top {d : BlockGeom.Caps.Data} (p : BlockGeom.Caps.YPort d)
    {a : Rect} (ha : a ∈ BlockGeom.Caps.keyY d p) : a.hi 1 ≤ p.b+6*d.h := by
  simp only [BlockGeom.Caps.keyY, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl <;>
    dsimp [BlockGeom.Caps.keyYArm, BlockGeom.Caps.keyYBar, BlockGeom.Caps.keyYLow,
      BlockGeom.Caps.keyYHigh, BlockGeom.rectangle] <;> linarith [d.hpos]

theorem row_key_front_plane (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (cap host : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ cap = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ cap = (t.keyHosts i).second ∧ host = (t.keyHosts i).first)) :
    (key_frontShape t i).envelope.hi .x = (frame.rectangle host).support +
      (if (t.keyHosts i).kind = .rootZX then 8 else 6)*layout.h := by
  have hh := layout.hpos
  have hm := globalSupportMin_le frame host
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  all_goals
    simp only [key_frontShape, placedPluginWedge_shape_envelope, hk, reduceCtorEq, if_false,
      if_true, BlockGeom.mapBox, BlockGeom.xStretchAxes, BlockGeom.leftStretchOrderIso_apply,
      wedgeEnvelope, envelopeHi, XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin,
      hk, Pi.add_apply, Gadgets.xyz]
    rw [BlockGeom.leftStretch_of_ge (by dsimp [globalCut]; linarith)]

theorem posY_key_front_plane (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZY ∨ (t.keyHosts i).kind = .bridgeYZ) :
    (key_frontShape t i).envelope.hi .y = (frame.rectangle (t.keyHosts i).second).support+8*layout.h := by
  rcases hk with hk | hk <;>
    simp only [key_frontShape, placedPluginWedge_shape_envelope, hk, reduceCtorEq, if_false,
      if_true, BlockGeom.mapBox, BlockGeom.xStretchAxes, OrderIso.refl_apply,
      wedgeEnvelope, envelopeHi, XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin,
      hk, Pi.add_apply, Gadgets.xyz]

/-- Exact selected cap port, including its permanent frame, ends strictly
before the row key's front. Ordinary XZ has 4h material versus a 6h front. -/
theorem row_key_port_before_front (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (cap host : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ cap = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ cap = (t.keyHosts i).second ∧ host = (t.keyHosts i).first))
    (p : GlobalLayout.CapPort (layout.capData cap)) (hp : layout.capChoice cap host = some p)
    {a : Rect} (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame layout.h)
      (globalScale_gt_one frame layout.hpos layout.hsmall)) :
    a.hi 0 < (key_frontShape t i).envelope.hi .x := by
  rw [row_key_front_plane t i cap host hk]
  rcases hk with ⟨hk, rfl, rfl⟩ | ⟨hk, rfl, rfl⟩
  · have he := Option.some.inj (hp.symm.trans (t.key_rootZX_menu i hk).2.1)
    subst p
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hb' := rootZ_X_port_right (layout.xPort _ _) hb
    have hs := BlockGeom.leftStretch_le_self (L := globalCut frame) (x := b.hi 0)
      (globalScale_gt_one frame layout.hpos layout.hsmall).le
    change b.hi 0 ≤ (frame.rectangle (t.keyHosts i).second).support+6*layout.h at hb'
    simp only [hk, if_true]
    change BlockGeom.leftStretch _ _ (b.hi 0) < _
    linarith [layout.hpos]
  · have he := Option.some.inj (hp.symm.trans (t.key_bridgeXZ_menu i hk).2)
    subst p
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hb' := (GlobalCaps.xzBridgeProfile_row_bounds _ (layout.xPort _ _) hb).2.1
    have hs := BlockGeom.leftStretch_le_self (L := globalCut frame) (x := b.hi 0)
      (globalScale_gt_one frame layout.hpos layout.hsmall).le
    change b.hi 0 ≤ (frame.rectangle (t.keyHosts i).first).support+4*layout.h at hb'
    simp only [hk, reduceCtorEq, if_false]
    change BlockGeom.leftStretch _ _ (b.hi 0) < _
    linarith [layout.hpos]

theorem posY_key_port_before_front (t : XYLayout layout) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZY ∨ (t.keyHosts i).kind = .bridgeYZ)
    (p : GlobalLayout.CapPort (layout.capData (t.keyHosts i).first))
    (hp : layout.capChoice (t.keyHosts i).first (t.keyHosts i).second = some p)
    {a : Rect} (ha : a ∈ p.finalRectangles (globalCut frame) (globalScale frame layout.h)
      (globalScale_gt_one frame layout.hpos layout.hsmall)) :
    a.hi 1 < (key_frontShape t i).envelope.hi .y := by
  rw [posY_key_front_plane t i hk]
  rcases hk with hk | hk
  · have he := Option.some.inj (hp.symm.trans (t.key_rootZY_menu i hk).2.1)
    subst p
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hb' := rootZ_Y_port_top (layout.yPort _ _) hb
    change b.hi 1 ≤ (frame.rectangle (t.keyHosts i).second).support+6*layout.h at hb'
    change b.hi 1 < _
    linarith [layout.hpos]
  · have he := Option.some.inj (hp.symm.trans (t.key_bridgeYZ_menu i hk).2)
    subst p
    have hb := (GlobalCaps.yzBridgeProfile_column_bounds _ _ _ _ (layout.yPort _ _)
      (layout.every_yPort_left_of_cut _ _) ha).2.2.2
    change a.hi 1 ≤ (frame.rectangle (t.keyHosts i).second).support+6*layout.h at hb
    linarith [layout.hpos]

theorem row_key_front_empty_own_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (cap host : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ cap = (t.keyHosts i).first ∧ host = (t.keyHosts i).second) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ cap = (t.keyHosts i).second ∧ host = (t.keyHosts i).first)) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate cap).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hk with ⟨hk, _, _⟩ | ⟨hk, _, _⟩ <;> simp [hk, PluginKind.wedgeFree]
  have hkind : (t.keyHosts i).kind = .rootZX ∨ (t.keyHosts i).kind = .rootYX ∨
      (t.keyHosts i).kind = .bridgeXY ∨ (t.keyHosts i).kind = .bridgeXZ := by
    rcases hk with ⟨hk, _, _⟩ | ⟨hk, _, _⟩
    · exact Or.inl hk
    · exact Or.inr (Or.inr (Or.inr hk))
  apply Set.disjoint_left.mpr
  intro u hu hc
  have hf := (key_frontShape t i).front_subset hu
  have hxp : (key_frontShape t i).envelope.hi .x ≤ u .x := by simpa only [hd] using hf.1
  have hx := (key_posX_front_above_min t i hkind).trans hxp
  have hw := row_key_shadow_subset_cap_box t i cap host hk (u .x)
    (frontPrism_project hf (by linarith [layout.hpos]) (by linarith [layout.hpos]))
  obtain ⟨_, _, a, ha, hua⟩ := (mem_solid_iff (layout.capPlate cap) u).mp hc
  rcases layout.cap_rect_source cap ha with rfl | ⟨v, p, hp, hap⟩
  · have hup := (hua 0).2
    change u .x ≤ BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
      (layout.capData cap).rx at hup
    have hls := BlockGeom.leftStretch_le_self (L := globalCut frame) (x := (layout.capData cap).rx)
      (globalScale_gt_one frame layout.hpos layout.hsmall).le
    have hfar := globalCapOrigin_far frame (layout.depth cap).val
    change (layout.capData cap).rx < globalSupportMin frame-90 at hfar
    linarith [layout.hsmall]
  · obtain ⟨_, hlo, hhi⟩ := layout.capPort_x_entry cap p hap hua hx
    rw [layout.capChoice_hostSlot cap v hp] at hlo hhi
    obtain ⟨_, he⟩ := GlueStaticJoints.privateSlot_eq_of_common_unit (hw 0) ⟨hlo, hhi⟩
    have hev : host = v := layout.index.injective he
    subst v
    have hb := row_key_port_before_front t i cap host hk p hp hap
    have hu' : u .x ≤ a.hi 0 := (hua 0).2
    linarith

theorem posY_key_front_empty_own_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootZY ∨ (t.keyHosts i).kind = .bridgeYZ) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate (t.keyHosts i).first).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posY := by
    rcases hk with hk | hk <;> simp [hk, PluginKind.wedgeFree]
  have hcol := key_column_x_bounds t i (t.keyHosts i).first (t.keyHosts i).second
    (by rcases hk with hk | hk
        · exact Or.inl ⟨hk, rfl, rfl⟩
        · exact Or.inr (Or.inr ⟨hk, rfl, rfl⟩))
  apply Set.disjoint_left.mpr
  intro u hu hc
  have hf := (key_frontShape t i).front_subset hu
  have hyp : (key_frontShape t i).envelope.hi .y ≤ u .y := by simpa only [hd] using hf.1
  have hy : globalSupportMin frame-layout.h ≤ u .y := by
    rw [posY_key_front_plane t i hk] at hyp
    linarith [globalSupportMin_le frame (t.keyHosts i).second, layout.hpos]
  have hux := hf.2 .x (by simp [hd, Dir.axis])
  obtain ⟨_, _, a, ha, hua⟩ := (mem_solid_iff (layout.capPlate (t.keyHosts i).first) u).mp hc
  rcases layout.cap_rect_source (t.keyHosts i).first ha with rfl | ⟨v, p, hp, hap⟩
  · have hup : u .y ≤ (layout.capData (t.keyHosts i).first).ry := (hua 1).2
    have hfar := globalCapOrigin_far frame (layout.depth (t.keyHosts i).first).val
    change (layout.capData (t.keyHosts i).first).ry < globalSupportMin frame-90 at hfar
    linarith [layout.hsmall]
  · obtain ⟨_, hlo, hhi⟩ := layout.capPort_y_entry (t.keyHosts i).first p hap hua hy
    rw [layout.capChoice_hostSlot (t.keyHosts i).first v hp] at hlo hhi
    obtain ⟨_, he⟩ := stretched_cap_columns_owner_eq (t.keyHosts i).first
      (t.keyHosts i).second (t.keyHosts i).first v
      ⟨hcol.1.trans hux.1, hux.2.trans hcol.2⟩ ⟨hlo, hhi⟩
    subst v
    have hb := posY_key_port_before_front t i hk p hp hap
    have hu' : u .y ≤ a.hi 1 := (hua 1).2
    linarith

theorem low_key_front_empty_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYX ∨ (t.keyHosts i).kind = .bridgeXY)
    (z : V) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate z).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hk with hk | hk <;> simp [hk, PluginKind.wedgeFree]
  have hx : globalCut frame < (key_frontShape t i).envelope.hi .x := by
    change globalCut frame < (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x
    rw [placedPluginWedge_shape_envelope]
    have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
    have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
    have hh := layout.hpos
    rcases hk with hk | hk
    all_goals
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      rw [BlockGeom.leftStretch_of_ge (by dsimp [globalCut]; linarith)]
      dsimp [globalCut]
      linarith
  have hy : globalSupportMin frame - 90 ≤ (key_frontShape t i).envelope.lo .y := by
    change globalSupportMin frame - 90 ≤
      (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y
    rw [placedPluginWedge_shape_envelope]
    have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
    have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
    have hh := layout.hpos
    have hs := layout.hsmall
    rcases hk with hk | hk
    all_goals
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      linarith
  apply (key_frontShape t i).front_empty
  intro b hb
  simp only [hd]
  exact all_caps_posX_clear_above_rows frame
    (globalScale_gt_one frame layout.hpos layout.hsmall).le _ hx hy
    (cap_boxes_envelope frame (globalScale frame layout.h) (layout.depth z).val
      (layout.capPlate z) (layout.capPlate_normal z) (layout.capPlate_region z) b hb)

/- -/
theorem row_key_front_empty_foreign_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (owner z : V)
    (hk : ((t.keyHosts i).kind = .rootZX ∧ owner = (t.keyHosts i).first) ∨
      ((t.keyHosts i).kind = .bridgeXZ ∧ owner = (t.keyHosts i).second))
    (hne : owner ≠ z) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate z).solid := by
  have hd : (t.keyHosts i).kind.wedgeFree = .posX := by
    rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩ <;> simp [hk, PluginKind.wedgeFree]
  have hx : globalCut frame < (key_frontShape t i).envelope.hi .x := by
    change globalCut frame < (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x
    rw [placedPluginWedge_shape_envelope]
    have hmin1 := globalSupportMin_le frame (t.keyHosts i).first
    have hmin2 := globalSupportMin_le frame (t.keyHosts i).second
    have hh := layout.hpos
    rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
    all_goals
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      rw [BlockGeom.leftStretch_of_ge (by dsimp [globalCut]; linarith)]
      dsimp [globalCut]
      linarith
  have hy : globalCapOrigin frame (layout.depth owner).val ≤
      (key_frontShape t i).envelope.lo .y ∧
      (key_frontShape t i).envelope.hi .y ≤
        globalCapOrigin frame (layout.depth owner).val + globalWidth frame := by
    have hh := layout.hpos
    have hs := layout.hsmall
    rcases hk with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    · have hb := globalPrivateSlot_inside frame (layout.depth (t.keyHosts i).first).val
        (layout.index (t.keyHosts i).second)
      change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ∧
        (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y ≤ _
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.xPort, globalXPort]
      constructor <;> linarith [hb.1, hb.2]
    · have hb := globalPrivateSlot_inside frame (layout.depth (t.keyHosts i).second).val
        (layout.index (t.keyHosts i).first)
      change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y ∧
        (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y ≤ _
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.xPort, globalXPort]
      constructor <;> linarith [hb.1, hb.2]
  apply (key_frontShape t i).front_empty
  intro b hb
  simp only [hd]
  exact foreign_cap_posX_clear frame
    (globalScale_gt_one frame layout.hpos layout.hsmall).le
    (fun he => hne (layout.depth_injective he)) _ hx hy.1 hy.2
    (cap_boxes_envelope frame (globalScale frame layout.h) (layout.depth z).val
      (layout.capPlate z) (layout.capPlate_normal z) (layout.capPlate_region z) b hb)

theorem rootZY_key_front_empty_foreign_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .rootZY)
    (z : V) (hne : (t.keyHosts i).first ≠ z) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate z).solid := by
  have hb := globalPrivateSlot_inside frame (layout.depth (t.keyHosts i).first).val
    (layout.index (t.keyHosts i).second)
  have hh := layout.hpos
  have hs := layout.hsmall
  have hmono := BlockGeom.leftStretch_strictMono
    (L := globalCut frame) (lt_trans zero_lt_one (globalScale_gt_one frame hh hs))
  have hxl : BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
      (globalCapOrigin frame (layout.depth (t.keyHosts i).first).val) ≤
      (key_frontShape t i).envelope.lo .x := by
    change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x
    rw [placedPluginWedge_shape_envelope]
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
      BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz, GlobalLayout.yPort, globalYPort]
    exact hmono.monotone (by linarith [hb.1])
  have hxu : (key_frontShape t i).envelope.hi .x ≤
      BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        (globalCapOrigin frame (layout.depth (t.keyHosts i).first).val + globalWidth frame) := by
    change (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
    rw [placedPluginWedge_shape_envelope]
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
      BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz, GlobalLayout.yPort, globalYPort]
    exact hmono.monotone (by linarith [hb.2])
  have hy : globalSupportMin frame - 90 ≤ (key_frontShape t i).envelope.hi .y := by
    change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y
    rw [placedPluginWedge_shape_envelope]
    simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
      OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz]
    linarith [globalSupportMin_le frame (t.keyHosts i).second]
  apply (key_frontShape t i).front_empty
  intro b hm
  simp only [hk, PluginKind.wedgeFree]
  exact foreign_cap_posY_clear frame (globalScale_gt_one frame hh hs).le
    (fun he => hne (layout.depth_injective he)) _ hy hxl hxu
    (cap_boxes_envelope frame (globalScale frame layout.h) (layout.depth z).val
      (layout.capPlate z) (layout.capPlate_normal z) (layout.capPlate_region z) b hm)

/-- The root-Y/Z upward front is protected against every foreign cap by
depth separation, even if that cap has a higher z support. -/
theorem rootYZ_key_front_empty_foreign_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .rootYZ)
    (z : V) (hne : (t.keyHosts i).second ≠ z) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate z).solid := by
  have hb := globalPrivateSlot_inside frame (layout.depth (t.keyHosts i).second).val
    (layout.index (t.keyHosts i).first)
  have hh := layout.hpos
  have hs := layout.hsmall
  have hmono := BlockGeom.leftStretch_strictMono
    (L := globalCut frame) (lt_trans zero_lt_one (globalScale_gt_one frame hh hs))
  have he : CapEnvelope frame (globalScale frame layout.h)
      (layout.depth (t.keyHosts i).second).val (key_frontShape t i).envelope := by
    refine ⟨?_, ?_, Or.inl ?_⟩
    · change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.yPort, globalYPort]
      exact hmono.monotone (by linarith [hb.1])
    · change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .y
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeLo,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      linarith [globalCapOrigin_far frame (layout.depth (t.keyHosts i).second).val,
        globalWidth_pos frame, globalSupportMin_le frame (t.keyHosts i).first]
    · change (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        BlockGeom.leftStretchOrderIso_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz, GlobalLayout.yPort, globalYPort]
      exact hmono.monotone (by linarith [hb.2])
  apply (key_frontShape t i).front_empty
  intro b hm
  simp only [hk, PluginKind.wedgeFree]
  exact foreign_cap_posZ_clear frame (globalScale_gt_one frame hh hs).le
    (fun he' => hne (layout.depth_injective he')) he
    (cap_boxes_envelope frame (globalScale frame layout.h) (layout.depth z).val
      (layout.capPlate z) (layout.capPlate_normal z) (layout.capPlate_region z) b hm)

theorem rootYZ_key_front_empty_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .rootYZ)
    (z : V) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate z).solid := by
  by_cases hz : z = (t.keyHosts i).second
  · subst z
    apply (key_frontShape t i).front_empty_of_rear_slab
    · simp only [GlobalLayout.capPlate_normal, hk, PluginKind.wedgeFree]
      rfl
    · simp only [GlobalLayout.capPlate_support, GlobalLayout.capPlate_thickness,
        hk, PluginKind.wedgeFree, Dir.posZ]
      change _ < (placedPluginWedge_shape _ _ _ _ _).envelope.hi .z
      rw [placedPluginWedge_shape_envelope]
      simp only [hk, reduceCtorEq, if_false, BlockGeom.mapBox, BlockGeom.xStretchAxes,
        OrderIso.refl_apply, wedgeEnvelope, envelopeHi,
        XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
        Pi.add_apply, Gadgets.xyz]
      linarith [layout.hpos]
  · exact rootYZ_key_front_empty_foreign_cap t i hk z (Ne.symm hz)

/-- Ordinary YZ uses the direct-final thin wedge, not a stretched X slab.
Its actual shifted column still excludes every foreign cap in both depth
orders, including all foreign permanent bridge material. -/
theorem bridgeYZ_key_front_empty_foreign_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (hk : (t.keyHosts i).kind = .bridgeYZ)
    (z : V) (hne : (t.keyHosts i).first ≠ z) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate z).solid := by
  have hb := globalPrivateSlot_inside frame (layout.depth (t.keyHosts i).first).val
    (layout.index (t.keyHosts i).second)
  have hs := globalScale_gt_one frame layout.hpos layout.hsmall
  have hc := shifted_column_bounds (globalCut frame) (globalScale frame layout.h)
    (globalCapOrigin frame (layout.depth (t.keyHosts i).first).val)
    (globalPrivateSlot frame (layout.depth (t.keyHosts i).first).val
      (layout.index (t.keyHosts i).second))
    (globalCapOrigin frame (layout.depth (t.keyHosts i).first).val + globalWidth frame)
    layout.h hs layout.hpos layout.hsmall hb.1.le hb.2.le
    (globalCapOrigin_below_cut frame _)
  have hx : BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
      (globalCapOrigin frame (layout.depth (t.keyHosts i).first).val) ≤
      (key_frontShape t i).envelope.lo .x ∧
      (key_frontShape t i).envelope.hi .x ≤
      BlockGeom.leftStretch (globalCut frame) (globalScale frame layout.h)
        (globalCapOrigin frame (layout.depth (t.keyHosts i).first).val + globalWidth frame) := by
    change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.lo .x ∧
      (placedPluginWedge_shape _ _ _ _ _).envelope.hi .x ≤ _
    rw [placedPluginWedge_shape_envelope]
    simpa only [hk, if_true, wedgeEnvelope, envelopeLo, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz, GlobalCaps.yzOriginX,
      GlobalLayout.yPort, globalYPort, GlobalLayout.capData, globalCapData,
      sub_eq_add_neg] using hc
  have hy : globalSupportMin frame - 90 ≤ (key_frontShape t i).envelope.hi .y := by
    change _ ≤ (placedPluginWedge_shape _ _ _ _ _).envelope.hi .y
    rw [placedPluginWedge_shape_envelope]
    simp only [hk, if_true, wedgeEnvelope, envelopeHi,
      XYLayout.keySite, XYLayout.pluginSite, XYLayout.pluginOrigin, hk,
      Pi.add_apply, Gadgets.xyz]
    linarith [globalSupportMin_le frame (t.keyHosts i).second, layout.hpos]
  apply (key_frontShape t i).front_empty
  intro b hm
  simp only [hk, PluginKind.wedgeFree]
  exact foreign_cap_posY_clear frame hs.le
    (fun he => hne (layout.depth_injective he)) _ hy hx.1 hx.2
    (cap_boxes_envelope frame (globalScale frame layout.h) (layout.depth z).val
      (layout.capPlate z) (layout.capPlate_normal z) (layout.capPlate_region z) b hm)

/-- Merely the sum of U's SAME actual originals and SAME actual keys. It makes
the complete-part quantifier explicit; no second roots/site choice is made. -/
noncomputable def fullAssembly (t : XYLayout layout) (r : t.RoutedCores) :
    V ⊕ Fin (numBlocks frame.graph) → Plate :=
  r.allPlates

@[simp] theorem fullAssembly_eq_allPlates (t : XYLayout layout) (r : t.RoutedCores) :
    fullAssembly t r = r.allPlates := rfl

@[simp] theorem fullAssembly_original (t : XYLayout layout) (r : t.RoutedCores) (v : V) :
    fullAssembly t r (.inl v) = r.originalPlate v := rfl

@[simp] theorem fullAssembly_key (t : XYLayout layout) (r : t.RoutedCores)
    (i : Fin (numBlocks frame.graph)) :
    fullAssembly t r (.inr i) = t.keyPlate i := rfl

theorem fullAssembly_thickness (t : XYLayout layout) (r : t.RoutedCores)
    (p : V ⊕ Fin (numBlocks frame.graph)) : (fullAssembly t r p).halfThickness = layout.h := by
  cases p with
  | inl v => exact r.originalPlate_thickness v
  | inr i => exact t.keyPlate_thickness i

/-- Route and fixed-profile avoidance on U's complete original constructor.
All cap patches and every low XY patch stay in the exhaustive actual list. -/
theorem original_front_empty {w : Plate} {d : Dir} (shape : FrontShape w d)
    (t : XYLayout layout) (r : t.RoutedCores) (v : V)
    (hv : (frame.rectangle v).normal ≠ .z)
    (hroute : Disjoint (r.finalRoute v).carrier
      (FrontShadow shape.envelope d (frame.rectangle v).normal
        (frame.rectangle v).support layout.h))
    (hfixed : ∀ p ∈ t.fixedPatches v, Disjoint p.profile.carrier
      (FrontShadow shape.envelope d (frame.rectangle v).normal
        (frame.rectangle v).support layout.h)) :
    Disjoint (FrontRegion w d) (r.originalPlate v).solid := by
  apply shape.front_empty_of_shadow
  rw [r.originalPlate_profile v hv]
  simp only [r.originalPlate_normal, r.originalPlate_support, r.originalPlate_thickness]
  apply Set.disjoint_left.mpr
  rintro y ⟨q, hq, hy⟩ hs
  rcases (r.mem_hostProfile_rectangles v q).mp hq with hq | ⟨p, hp, hq⟩
  · exact Set.disjoint_left.mp hroute ⟨q, hq, hy⟩ hs
  · exact Set.disjoint_left.mp (hfixed p hp) ⟨q, hq, hy⟩ hs

theorem rootYZ_front_empty_Y (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (hk : (t.keyHosts i).kind = .rootYZ) (v : V) (hv : (frame.rectangle v).normal = .y) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  apply original_front_empty (key_frontShape t i) t r v (by simp [hv])
  · simpa only [hv] using rootYZ_front_misses_Y_route t r hroute i hk v hv
  · intro p hp
    classical
    have hm : p ∈ layout.capHostPatches v ∨ p = t.macroPatch v := by
      by_cases hb : t.hasMacro v
      · simpa [XYLayout.fixedPatches, hv, hb] using hp
      · exact Or.inl (by simpa [XYLayout.fixedPatches, hv, hb] using hp)
    rcases hm with hp | rfl
    · simpa only [hv] using rootYZ_front_misses_cap_patch t i hk v hv p hp
    · simpa only [hv] using rootYZ_front_misses_macro t i hk v

/-- All seven actual keys against all complete Y originals. The upward
root-Y/Z case explicitly consumes its genuine infinite routing strip. -/
theorem key_front_empty_Y (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph))
    (v : V) (hv : (frame.rectangle v).normal = .y) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  cases hk : (t.keyHosts i).kind with
  | rootZX => simpa only [hk] using row_key_front_empty_Y t r i (Or.inl hk) v hv
  | rootZY => simpa only [hk] using key_posY_front_empty_Y t r hroute i (Or.inl hk) v hv
  | rootYX => simpa only [hk] using low_key_front_empty_Y t r hroute i _ _ v (Or.inl ⟨hk, rfl, rfl⟩) hv
  | rootYZ => simpa only [hk] using rootYZ_front_empty_Y t r hroute i hk v hv
  | bridgeXY => simpa only [hk] using low_key_front_empty_Y t r hroute i _ _ v (Or.inr ⟨hk, rfl, rfl⟩) hv
  | bridgeXZ => simpa only [hk] using row_key_front_empty_Y t r i (Or.inr hk) v hv
  | bridgeYZ => simpa only [hk] using key_posY_front_empty_Y t r hroute i (Or.inr hk) v hv

/-- All seven kinds against EVERY actual cap, including all permanent ports
on the key's own cap and all remote depth bands. -/
theorem key_front_empty_cap (t : XYLayout layout)
    (i : Fin (numBlocks frame.graph)) (z : V) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (layout.capPlate z).solid := by
  cases hk : (t.keyHosts i).kind with
  | rootZX =>
    by_cases hz : z = (t.keyHosts i).first
    · subst z
      simpa only [hk] using row_key_front_empty_own_cap t i _ _ (Or.inl ⟨hk, rfl, rfl⟩)
    · simpa only [hk] using row_key_front_empty_foreign_cap t i (t.keyHosts i).first z
        (Or.inl ⟨hk, rfl⟩) (Ne.symm hz)
  | rootZY =>
    by_cases hz : z = (t.keyHosts i).first
    · subst z
      simpa only [hk] using posY_key_front_empty_own_cap t i (Or.inl hk)
    · simpa only [hk] using rootZY_key_front_empty_foreign_cap t i hk z (Ne.symm hz)
  | rootYX => simpa only [hk] using low_key_front_empty_cap t i (Or.inl hk) z
  | rootYZ => simpa only [hk] using rootYZ_key_front_empty_cap t i hk z
  | bridgeXY => simpa only [hk] using low_key_front_empty_cap t i (Or.inr hk) z
  | bridgeXZ =>
    by_cases hz : z = (t.keyHosts i).second
    · subst z
      simpa only [hk] using row_key_front_empty_own_cap t i _ _ (Or.inr ⟨hk, rfl, rfl⟩)
    · simpa only [hk] using row_key_front_empty_foreign_cap t i (t.keyHosts i).second z
        (Or.inr ⟨hk, rfl⟩) (Ne.symm hz)
  | bridgeYZ =>
    by_cases hz : z = (t.keyHosts i).first
    · subst z
      simpa only [hk] using posY_key_front_empty_own_cap t i (Or.inr hk)
    · simpa only [hk] using bridgeYZ_key_front_empty_foreign_cap t i hk z (Ne.symm hz)

/-- Unconditional pointwise producer on the actual routed construction:
all seven key fronts avoid EVERY WHOLE original plate. The only premise is
the raw route-window contract on the very same routed cores. -/
theorem key_front_empty_original (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference) (i : Fin (numBlocks frame.graph)) (v : V) :
    Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree)
      (r.originalPlate v).solid := by
  cases hv : (frame.rectangle v).normal with
  | x => exact key_front_empty_X t r hroute i v hv
  | y => exact key_front_empty_Y t r hroute i v hv
  | z => rw [r.originalPlate_eq_cap v hv]; exact key_front_empty_cap t i v

/- -/
theorem actual_key_front_of_other_keys (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference)
    (hother : ∀ i j : Fin (numBlocks frame.graph), i ≠ j →
      Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree) (t.keyPlate j).solid)
    (i : Fin (numBlocks frame.graph)) (p : V ⊕ Fin (numBlocks frame.graph))
    (hp : p ≠ .inr i) :
    Disjoint (FrontRegion (r.allPlates (.inr i)) (t.keyHosts i).kind.wedgeFree)
      (r.allPlates p).solid := by
  cases p with
  | inl v => exact key_front_empty_original t r hroute i v
  | inr j => exact hother i j (by intro he; exact hp (congrArg Sum.inr he.symm))

theorem actual_key_freeRays_of_other_keys (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference)
    (hstatic : UpperBound.StaticRealized r.assemblyData)
    (hother : ∀ i j : Fin (numBlocks frame.graph), i ≠ j →
      Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree) (t.keyPlate j).solid)
    (i : Fin (numBlocks frame.graph)) :
    FreeRays r.allPlates (.inr i) = {(t.keyHosts i).kind.wedgeFree} := by
  have hlocal := key_localKey t i
  have hself : OpenBoxesCover (t.keyPlate i) (t.keyPlate i) := fun b hb x hx => ⟨b, hb, hx⟩
  ext d
  constructor
  · intro hd
    have hA := (mem_FreeRays.mp hd) (Sum.inl (t.keyHosts i).first) (by simp)
    have hB := (mem_FreeRays.mp hd) (Sum.inl (t.keyHosts i).second) (by simp)
    exact hlocal.blockers (Finset.mem_inter.mpr
      ⟨freeRays_subset_of_openCover hself (r.keyFirst_openCover i) hA,
        freeRays_subset_of_openCover hself (r.keySecond_openCover i) hB⟩)
  · intro hd
    have he := Finset.mem_singleton.mp hd
    subst d
    apply mem_FreeRays.mpr
    intro p hp
    exact frontRegion_disjoint_mem_F
      (not_collision_of_clear (hstatic.2.2.2.1 (.inr i) p hp.symm))
      (actual_key_front_of_other_keys t r hroute hother i p hp)

theorem actual_keysRealized_of_other_keys (t : XYLayout layout) (r : t.RoutedCores)
    (hroute : t.RouteWindows r.reference)
    (hstatic : UpperBound.StaticRealized r.assemblyData)
    (hother : ∀ i j : Fin (numBlocks frame.graph), i ≠ j →
      Disjoint (FrontRegion (t.keyPlate i) (t.keyHosts i).kind.wedgeFree) (t.keyPlate j).solid) :
    UpperBound.KeysRealized r.assemblyData := by
  constructor
  · intro i
    change (FreeRays r.allPlates (.inr i)).card = 1
    rw [actual_key_freeRays_of_other_keys t r hroute hstatic hother i]
    simp
  · exact actual_key_front_of_other_keys t r hroute hother

/- -/
theorem actual_key_freeRays_of_bounds (t : XYLayout layout) (r : t.RoutedCores)
    (hstatic : UpperBound.StaticRealized r.assemblyData)
    (i : Fin (numBlocks frame.graph))
    (hfirst : OpenBoxesCover (t.keyFirst i) (r.originalPlate (t.keyHosts i).first))
    (hsecond : OpenBoxesCover (t.keySecond i) (r.originalPlate (t.keyHosts i).second))
    (hfront : ∀ p, p ≠ Sum.inr i → ∀ b ∈ (r.allPlates p).boxes,
      FrontClear (key_frontShape t i).envelope b (t.keyHosts i).kind.wedgeFree) :
    FreeRays r.allPlates (.inr i) = {(t.keyHosts i).kind.wedgeFree} := by
  have hlocal := key_localKey t i
  have hself : OpenBoxesCover (t.keyPlate i) (t.keyPlate i) :=
    fun b hb x hx => ⟨b, hb, hx⟩
  ext d
  constructor
  · intro hd
    have hA := (mem_FreeRays.mp hd) (Sum.inl (t.keyHosts i).first) (by simp)
    have hB := (mem_FreeRays.mp hd) (Sum.inl (t.keyHosts i).second) (by simp)
    exact hlocal.blockers (Finset.mem_inter.mpr
      ⟨freeRays_subset_of_openCover hself hfirst hA,
        freeRays_subset_of_openCover hself hsecond hB⟩)
  · intro hd
    have he := Finset.mem_singleton.mp hd
    subst d
    apply mem_FreeRays.mpr
    intro p hp
    exact frontRegion_disjoint_mem_F
      (not_collision_of_clear (hstatic.2.2.2.1 (.inr i) p hp.symm))
      ((key_frontShape t i).front_empty (hfront p hp))

/-- Exact UpperBound consumer, conditionally reduced to retained local
material and seven-class scalar front exclusions on the actual family.
No existential family, roots, or masks are changed by this adapter. -/
theorem actual_keysRealized_of_bounds (t : XYLayout layout) (r : t.RoutedCores)
    (hstatic : UpperBound.StaticRealized r.assemblyData)
    (hfirst : ∀ i, OpenBoxesCover (t.keyFirst i) (r.originalPlate (t.keyHosts i).first))
    (hsecond : ∀ i, OpenBoxesCover (t.keySecond i) (r.originalPlate (t.keyHosts i).second))
    (hfront : ∀ i p, p ≠ Sum.inr i → ∀ b ∈ (r.allPlates p).boxes,
      FrontClear (key_frontShape t i).envelope b (t.keyHosts i).kind.wedgeFree) :
    UpperBound.KeysRealized r.assemblyData := by
  constructor
  · intro i
    change (FreeRays r.allPlates (.inr i)).card = 1
    rw [actual_key_freeRays_of_bounds t r hstatic i (hfirst i) (hsecond i) (hfront i)]
    simp
  · intro i p hp
    exact (key_frontShape t i).front_empty (hfront i p hp)

/-- Static locality has a useful direct consequence on this very family:
two distinct actual keys cannot touch, since every host is an original. -/
theorem actual_keys_pairwise_nontouching (t : XYLayout layout) (r : t.RoutedCores)
    (hstatic : UpperBound.StaticRealized r.assemblyData)
    (i j : Fin (numBlocks frame.graph)) (hij : i ≠ j) :
    ¬ Touching (t.keyPlate i) (t.keyPlate j) := by
  intro ht
  have hn : (Sum.inr j : V ⊕ Fin (numBlocks frame.graph)) ≠ Sum.inr i := by
    intro he
    exact hij (Sum.inr.inj he).symm
  rcases hstatic.2.2.2.2.2.2.2 i (.inr j) hn ht with h | h <;> cases h

/-- Positive faces supplied by the local gadgets survive closed-solid
inclusion in the final originals. Together with the static locality theorem
this gives exactly the assigned two hosts, not merely at most two. -/
theorem actual_key_touching_iff (t : XYLayout layout) (r : t.RoutedCores)
    (hstatic : UpperBound.StaticRealized r.assemblyData)
    (i : Fin (numBlocks frame.graph))
    (hfirst : (t.keyFirst i).solid ⊆ (r.originalPlate (t.keyHosts i).first).solid)
    (hsecond : (t.keySecond i).solid ⊆ (r.originalPlate (t.keyHosts i).second).solid)
    (p : V ⊕ Fin (numBlocks frame.graph)) (hp : p ≠ .inr i) :
    Touching (t.keyPlate i) (r.allPlates p) ↔
      p = .inl (t.keyHosts i).first ∨ p = .inl (t.keyHosts i).second := by
  constructor
  · exact hstatic.2.2.2.2.2.2.2 i p hp
  · rintro (rfl | rfl)
    · exact Gadgets.faceContact_touching
        (faceContact_of_solid_subset (fun _ hx => hx) hfirst (key_localKey t i).faceA)
    · exact Gadgets.faceContact_touching
        (faceContact_of_solid_subset (fun _ hx => hx) hsecond (key_localKey t i).faceB)

end ActualKeys

#print axioms key_frontShape
#print axioms key_localKey
#print axioms key_posX_front_misses_Y_route
#print axioms row_key_front_empty_foreign_X
#print axioms low_key_front_empty_foreign_X
#print axioms key_posX_front_empty_X
#print axioms row_key_front_empty_Y
#print axioms low_key_front_empty_foreign_Y
#print axioms low_key_front_empty_Y
#print axioms column_key_front_empty_X
#print axioms key_front_empty_X
#print axioms key_posY_front_empty_Y
#print axioms rootYZ_front_empty_Y
#print axioms key_front_empty_Y
#print axioms row_key_front_empty_own_cap
#print axioms posY_key_front_empty_own_cap
#print axioms key_front_empty_cap
#print axioms key_front_empty_original
#print axioms actual_key_front_of_other_keys
#print axioms actual_key_freeRays_of_other_keys
#print axioms actual_keysRealized_of_other_keys
#print axioms low_key_front_empty_cap
#print axioms row_key_front_empty_foreign_cap
#print axioms rootZY_key_front_empty_foreign_cap
#print axioms rootYZ_key_front_empty_foreign_cap
#print axioms rootYZ_key_front_empty_cap
#print axioms bridgeYZ_key_front_empty_foreign_cap
#print axioms shifted_column_bounds
#print axioms fullAssembly_thickness
#print axioms original_front_empty
#print axioms actual_key_freeRays_of_bounds
#print axioms actual_keysRealized_of_bounds
#print axioms actual_keys_pairwise_nontouching
#print axioms actual_key_touching_iff

#print axioms wedge_bounds
#print axioms raw_frontShape
#print axioms FrontShape.map

#print axioms full_key_properties
#print axioms keys_pairwise_nontouching
#print axioms wedge_forward

end GlueKeyFront
end Conj1
