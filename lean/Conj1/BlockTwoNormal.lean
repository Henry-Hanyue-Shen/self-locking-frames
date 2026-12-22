import Mathlib
import Conj1.Model
import Conj1.LockComb
import Conj1.Separation
import Conj1.BlockGeom
import Conj1.GlueGeomProfiles
import Conj1.BlockAxisPerm
import Conj1.BlockGeomProfileJoin
import Conj1.GadgetsCore

/-!
R7B GENERAL_TWO_NORMALS, prescribed original key, no wedges.
The target is an actual Design for every two-normal nontrivial block.  The
unconditional profile-routing/construction theorem is not assumed here.
This file proves the original-key lock specialization and the literal
12h-lift/extraction paths, and records the explicit local rectangle data.
-/

namespace Conj1
namespace BlockTwoNormal

noncomputable section

open LockComb

section Lock

variable {P : Type*} {E : LockComb.Digraph P} {N : Set P} {K H : P}

/-- The four horizontal rays use only ordinary edges; no root-return wedge
is present.  Vertical return uses the prescribed key itself and its host. -/
theorem twoNormal_six_strong (o : STOrder E N K H) {F : Masks P}
    (hF : AntisymmetricMasks F)
    (hordinary : ∀ a b, o.Ordinary a b → F a b = {Ray.pz})
    (hroot : ∀ b, b ∈ N → E K b → F K b = {Ray.px}) :
    ∀ d, TerminalStrong (Blocks F d) (N \ {K}) := by
  apply six_of_positive hF
  · intro a b ha hb
    have hab (x y : P) (h : o.Ordinary x y) : Blocks F .px x y :=
      blocks_of_singleton (hordinary x y h) (by decide)
    have hba (x y : P) (h : o.Ordinary x y) : Blocks F .px y x :=
      blocks_reverse_singleton hF (hordinary x y h) (by decide)
    exact .join ((o.to_host a ha.1 ha.2).map hab)
      ((o.to_host b hb.1 hb.2).reverse_map hba)
  · intro a b ha hb
    have hab (x y : P) (h : o.Ordinary x y) : Blocks F .py x y :=
      blocks_of_singleton (hordinary x y h) (by decide)
    have hba (x y : P) (h : o.Ordinary x y) : Blocks F .py y x :=
      blocks_reverse_singleton hF (hordinary x y h) (by decide)
    exact .join ((o.to_host a ha.1 ha.2).map hab)
      ((o.to_host b hb.1 hb.2).reverse_map hba)
  · intro a b ha hb
    have hdown (x y : P) (h : o.Ordinary x y) : Blocks F .pz y x :=
      blocks_reverse_singleton hF (hordinary x y h) (by decide)
    obtain ⟨r, hr, _, hKr, hp⟩ := o.from_root_neighbor a ha.1 ha.2
    have har : Walk (Blocks F .pz) a r := hp.reverse_map hdown
    have hrK : Blocks F .pz r K :=
      blocks_reverse_singleton hF (hroot r hr hKr) (by decide)
    have hKH : Blocks F .pz K H :=
      blocks_of_singleton (hroot H o.host_mem o.root_host) (by decide)
    have hHb : Walk (Blocks F .pz) H b :=
      (o.to_host b hb.1 hb.2).reverse_map hdown
    exact .join har (.join (.single hrK) (.join (.single hKH) hHb))

theorem twoNormal_mask_lock (o : STOrder E Set.univ K H) {F : Masks P}
    (hF : AntisymmetricMasks F)
    (hordinary : ∀ a b, o.Ordinary a b → F a b = {Ray.pz})
    (hroot : ∀ b, E K b → F K b = {Ray.px}) :
    LockComb.LocalLock F {K} := by
  apply localLock_of_terminalStrong
  intro d a b ha hb
  exact twoNormal_six_strong o hF hordinary (fun b _ h => hroot b h)
    d a b ⟨Set.mem_univ a, ha⟩ ⟨Set.mem_univ b, hb⟩

end Lock

/-- Exact Model adapter: ordinary singleton +z masks and key singleton +x
masks give ALL admissible cuts, including cuts with the key on either shore. -/
theorem localLock_of_twoNormal_masks {P : Type*} [Fintype P] [DecidableEq P]
    (plates : P → Plate) {E : LockComb.Digraph P} {K H : P}
    (o : STOrder E Set.univ K H)
    (hordinary : ∀ a b, o.Ordinary a b → F (plates a) (plates b) = {Dir.posZ})
    (hroot : ∀ b, E K b → F (plates K) (plates b) = {Dir.posX}) :
    Conj1.LocalLock plates {K} := by
  apply BlockGeom.localLock_of_mask_lock
  rw [Finset.coe_singleton]
  apply twoNormal_mask_lock o (BlockGeom.masks_antisymmetric plates)
  · intro a b hab
    ext d
    rw [BlockGeom.mem_masks, hordinary a b hab]
    cases d <;> simp [BlockGeom.dirOfRay]
  · intro b hb
    ext d
    rw [BlockGeom.mem_masks, hroot b hb]
    cases d <;> simp [BlockGeom.dirOfRay]

/-- For a two-label bridge every cut has a key-only shore. -/
theorem bridge_localLock {P : Type*} [Fintype P] [DecidableEq P]
    (plates : P → Plate) (K H : P) (hall : ∀ p, p = K ∨ p = H) :
    Conj1.LocalLock plates {K} := by
  intro S _ _ hs ht
  have hHS : H ∈ S := by
    by_contra hn
    apply hs
    intro p hp
    rcases hall p with rfl | rfl
    · exact Finset.mem_singleton_self _
    · exact (hn hp).elim
  apply (ht ?_).elim
  intro p hp
  rcases hall p with rfl | rfl
  · exact Finset.mem_singleton_self _
  · exact ((Finset.mem_sdiff.mp hp).2 hHS).elim

def extractionPath (h : ℝ) (hh : 0 < h) (isX : Bool) : AxisPath where
  segments := [⟨.posZ, 12 * h, by positivity⟩]
  finalDirection := if isX then .posX else .negX

theorem extractionPath_trace (h : ℝ) (hh : 0 < h) (isX : Bool) {u : Point}
    (hu : u ∈ (extractionPath h hh isX).trace) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 12 * h ∧ u = Dir.posZ.displacement t) ∨
    (∃ t : ℝ, 0 ≤ t ∧ u = Dir.posZ.displacement (12 * h) +
      (if isX then Dir.posX else Dir.negX).displacement t) := by
  rcases hu with hpre | htail
  · rcases hpre with hseg | hend
    · exact Or.inl hseg
    · right
      have heq : u - Dir.posZ.displacement (12 * h) = 0 := hend
      refine ⟨0, le_rfl, ?_⟩
      simpa using sub_eq_zero.mp heq
  · right
    simpa only [extractionPath, prefixEnd, AxisSegment.offset, add_zero] using htail

theorem extractionPath_free {p q : Plate} {h : ℝ} (hh : 0 < h) (isX : Bool)
    (hlift : ∀ t : ℝ, 0 ≤ t → t ≤ 12*h → ¬ Collision p q (Dir.posZ.displacement t))
    (htail : ∀ t : ℝ, 0 ≤ t → ¬ Collision p q
      (Dir.posZ.displacement (12*h) +
        (if isX then Dir.posX else Dir.negX).displacement t)) :
    ∀ u ∈ (extractionPath h hh isX).trace, ¬ Collision p q u := by
  intro u hu
  rcases extractionPath_trace h hh isX hu with hseg | htail'
  · obtain ⟨t, ht, htop, rfl⟩ := hseg
    exact hlift t ht htop
  · obtain ⟨t, ht, rfl⟩ := htail'
    exact htail t ht

/-- This is the literal R7B T/U data, before extrusion or attachment.
No protection box is silently filled with material. -/
def rectangle (q₀ q₁ z₀ z₁ : ℝ) (hq : q₀ < q₁) (hz : z₀ < z₁) : Rect where
  lo j := if j = 0 then q₀ else z₀
  hi j := if j = 0 then q₁ else z₁
  positive j := by split_ifs <;> assumption

def tPort (h : ℝ) (hh : 0 < h) : List Rect :=
  [rectangle (-3*h) (3*h) (10*h) (11*h) (by linarith) (by linarith),
   rectangle (-h) h h (11*h) (by linarith) (by linarith),
   rectangle (-2*h) (-h) 0 (11*h) (by linarith) (by linarith),
   rectangle h (2*h) 0 (11*h) (by linarith) (by linarith)]

def uPort (h : ℝ) (hh : 0 < h) : List Rect :=
  [rectangle (-3*h) (3*h) 0 h (by linarith) hh,
   rectangle (-2*h) (-h) 0 (11*h) (by linarith) (by linarith),
   rectangle h (2*h) 0 (11*h) (by linarith) (by linarith)]

def keyPort (h : ℝ) (hh : 0 < h) : List Rect :=
  [rectangle (-3*h) (3/5) 0 h (by linarith) hh,
   rectangle (-2*h) (-h) (-h) (2*h) (by linarith) (by linarith),
   rectangle h (2*h) (-h) (2*h) (by linarith) (by linarith)]

def keyHostPort (a x₀ h : ℝ) (hh : 0 < h) (hx : x₀ < a - h) : List Rect :=
  [rectangle (a-2*h) (a-h) (-h) (2*h) (by linarith) (by linarith),
   rectangle (a-h) a (-h) 0 (by linarith) (by linarith),
   rectangle (a-h) a h (2*h) (by linarith) (by linarith),
   rectangle x₀ (a-h) (-h) 0 hx (by linarith)]

/-- All raised activity stays strictly inside the half-unit protection
window, uniformly in the (possibly repeated) normal supports. -/
theorem port_lift_window {h z t : ℝ} (hh : 0 < h) (hsmall : h < 1/1000)
    (hz : -h ≤ z ∧ z ≤ 11*h) (ht : 0 ≤ t ∧ t ≤ 12*h) :
    -(1/10 : ℝ) < z + t ∧ z + t < 1/10 := by
  constructor <;> linarith [hz.1, hz.2, ht.1, ht.2]

theorem raised_T_above_U {h z w : ℝ} (hh : 0 < h)
    (hz : 0 ≤ z) (hw : w ≤ 11*h) : w < z + 12*h := by linarith

#print axioms twoNormal_six_strong
#print axioms localLock_of_twoNormal_masks
#print axioms bridge_localLock
#print axioms extractionPath_free

theorem singleton_key_free {P : Type*} [Fintype P] [DecidableEq P]
    (plates : P → Plate) {K H : P} (hHK : H ≠ K)
    (hhost : F (plates K) (plates H) = {Dir.posX})
    (hnc : ∀ q, q ≠ K → ¬ Collision (plates K) (plates q) 0)
    (hfront : ∀ q, q ≠ K → Disjoint (FrontRegion (plates K) .posX) (plates q).solid) :
    FreeRays plates K = {Dir.posX} := by
  apply BlockGeom.freeRays_eq_singleton plates hHK hhost
  intro q hq
  exact frontRegion_disjoint_mem_F (hnc q hq) (hfront q hq)

/-- The key comes out first by the proved Separation theorem, then the
literal complete paths remove the non-key list. All later plates occur in
the safety premise, not merely the remaining graph neighbors. -/
theorem separable_of_twoNormal_schedule {P : Type*} [Fintype P] [DecidableEq P]
    (plates : P → Plate) (K : P) (h : ℝ) (hh : 0 < h) (isX : P → Bool)
    (order : List P) (hnd : order.Nodup) (hne : order ≠ [])
    (hcover : order.toFinset = Finset.univ \ {K})
    (hnc : ∀ p q, p ≠ q → ¬ Collision (plates p) (plates q) 0)
    (hhand : HandRule plates K)
    (hsafe : order.Pairwise (fun p q =>
      (∀ t : ℝ, 0 ≤ t → t ≤ 12*h →
        ¬ Collision (plates p) (plates q) (Dir.posZ.displacement t)) ∧
      (∀ t : ℝ, 0 ≤ t → ¬ Collision (plates p) (plates q)
        (Dir.posZ.displacement (12*h) +
          (if isX p then Dir.posX else Dir.negX).displacement t)))) :
    Separable plates Finset.univ := by
  have hrem : Separable plates (Finset.univ \ {K}) := by
    rw [← hcover]
    apply BlockGeom.separable_of_schedule plates (fun p => extractionPath h hh (isX p))
      order hnd hne
    exact hsafe.imp (fun {p q} hpq => extractionPath_free hh (isX p) hpq.1 hpq.2)
  apply (separable_iff_separable_sdiff_keys (K := {K}) hnc ?_ hrem.nonempty).mpr hrem
  intro k hk
  have hk' : k = K := Finset.mem_singleton.mp hk
  simpa only [hk'] using hhand

theorem profileSet_cons (r : Rect) (rs : List Rect) :
    profileSet (r :: rs) = r.closed ∪ profileSet rs := by
  ext x
  simp [profileSet, or_and_right, exists_or]

theorem profileSet_regular (rs : List Rect) :
    closure (interior (profileSet rs)) = profileSet rs := by
  induction rs with
  | nil => simp [profileSet]
  | cons r rs ih =>
      rw [profileSet_cons]
      apply GlueGeom.regular_union _ ih
      simpa only [← GlueGeom.rectangleProfile_carrier r] using (GlueGeom.rectangleProfile r).regular

theorem head_connected (r : Rect) (rs : List Rect)
    (hov : ∀ q ∈ rs, (interior r.closed ∩ interior q.closed).Nonempty) :
    IsConnected (interior (profileSet (r :: rs))) := by
  induction rs with
  | nil =>
      simpa only [← GlueGeom.rectangleProfile_carrier r] using
        (GlueGeom.rectangleProfile r).connected_interior
  | cons q rs ih =>
      have hc := ih (fun q hq => hov q (List.mem_cons_of_mem _ hq))
      have hsub : r.closed ⊆ profileSet (r :: rs) := by
        rw [profileSet_cons]
        exact Set.subset_union_left
      have ho : (interior (profileSet (r :: rs)) ∩ interior q.closed).Nonempty := by
        obtain ⟨x, hx, hy⟩ := hov q List.mem_cons_self
        exact ⟨x, interior_mono hsub hx, hy⟩
      have he : profileSet (r :: q :: rs) = profileSet (r :: rs) ∪ q.closed := by
        simp only [profileSet_cons]
        ext x
        simp only [Set.mem_union]
        tauto
      rw [he]
      apply GlueGeom.connected_interior_union (profileSet_regular _) _ hc _ ho
      · simpa only [← GlueGeom.rectangleProfile_carrier q] using (GlueGeom.rectangleProfile q).regular
      · simpa only [← GlueGeom.rectangleProfile_carrier q] using
          (GlueGeom.rectangleProfile q).connected_interior

def headProfile (r : Rect) (rs : List Rect)
    (hov : ∀ q ∈ rs, (interior r.closed ∩ interior q.closed).Nonempty) : Profile where
  rectangles := r :: rs
  connected_interior := head_connected r rs hov
  regular := profileSet_regular _

theorem rectangle_interior (r : Rect) (x : PlanePoint) :
    x ∈ interior r.closed ↔ ∀ j, r.lo j < x j ∧ x j < r.hi j := by
  rw [GlueGeom.rect_interior_eq_pi]
  simp

def pp (q z : ℝ) : PlanePoint := fun j => if j = 0 then q else z

theorem rectangle_overlap {a b c d e f g k : ℝ}
    (hab : a < b) (hcd : c < d) (hef : e < f) (hgk : g < k)
    (q z : ℝ) (hq : a < q ∧ q < b ∧ e < q ∧ q < f)
    (hz : c < z ∧ z < d ∧ g < z ∧ z < k) :
    (interior (rectangle a b c d hab hcd).closed ∩
      interior (rectangle e f g k hef hgk).closed).Nonempty := by
  refine ⟨pp q z, ?_, ?_⟩ <;> rw [rectangle_interior] <;>
    intro j <;> fin_cases j <;> simp [rectangle, pp] <;> tauto

def tProfile (h : ℝ) (hh : 0 < h) : Profile :=
  headProfile (rectangle (-3*h) (3*h) (10*h) (11*h) (by linarith) (by linarith))
    [rectangle (-h) h h (11*h) (by linarith) (by linarith),
     rectangle (-2*h) (-h) 0 (11*h) (by linarith) (by linarith),
     rectangle h (2*h) 0 (11*h) (by linarith) (by linarith)] (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · apply rectangle_overlap _ _ _ _ 0 (21*h/2) <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · apply rectangle_overlap _ _ _ _ (-3*h/2) (21*h/2) <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · apply rectangle_overlap _ _ _ _ (3*h/2) (21*h/2) <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

def uProfile (h : ℝ) (hh : 0 < h) : Profile :=
  headProfile (rectangle (-3*h) (3*h) 0 h (by linarith) hh)
    [rectangle (-2*h) (-h) 0 (11*h) (by linarith) (by linarith),
     rectangle h (2*h) 0 (11*h) (by linarith) (by linarith)] (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · apply rectangle_overlap _ _ _ _ (-3*h/2) (h/2) <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · apply rectangle_overlap _ _ _ _ (3*h/2) (h/2) <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

def keyProfile (h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000) : Profile :=
  headProfile (rectangle (-3*h) (3/5) 0 h (by linarith) hh)
    [rectangle (-2*h) (-h) (-h) (2*h) (by linarith) (by linarith),
     rectangle h (2*h) (-h) (2*h) (by linarith) (by linarith)] (by
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · apply rectangle_overlap _ _ _ _ (-3*h/2) (h/2) <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · apply rectangle_overlap _ _ _ _ (3*h/2) (h/2) <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

@[simp] theorem tProfile_rectangles (h : ℝ) (hh : 0 < h) :
    (tProfile h hh).rectangles = tPort h hh := rfl
@[simp] theorem uProfile_rectangles (h : ℝ) (hh : 0 < h) :
    (uProfile h hh).rectangles = uPort h hh := rfl
@[simp] theorem keyProfile_rectangles (h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000) :
    (keyProfile h hh hsmall).rectangles = keyPort h hh := rfl

#print axioms tProfile
#print axioms uProfile
#print axioms keyProfile
#print axioms separable_of_twoNormal_schedule

/-- Extrusion is monotone up to its positive normal face; this is a fact
about the actual finite box list, not an extra key-shape assumption. -/
theorem normal_positive_mono (p : Plate) (d : Dir) (hd : d.axis = p.normal)
    (hsign : d.sign = 1) (x : Point) (hx : x ∈ p.solid)
    (t : ℝ) (ht : 0 ≤ t) (hbound : x d.axis + t ≤ p.support + p.halfThickness) :
    x + d.displacement t ∈ p.solid := by
  obtain ⟨b, hb, hx⟩ := hx
  refine ⟨b, hb, ?_⟩
  intro i
  change b.lo i ≤ x i + d.displacement t i ∧ x i + d.displacement t i ≤ b.hi i
  by_cases hi : i = p.normal
  · subst i
    have hdisp : d.displacement t p.normal = t := by
      rw [← hd, Dir.displacement_axis, hsign, mul_one]
    rw [hdisp, BlockGeom.box_normal_hi p b hb]
    have hlo := (hx p.normal).1
    rw [hd] at hbound
    exact ⟨by linarith, hbound⟩
  · have hid : i ≠ d.axis := by simpa only [hd] using hi
    rw [Dir.displacement_of_ne d t hid]
    simpa using hx i

/-- Every point of the entire closed front projects into the actual profile,
including patch edges and every arbitrarily distant point of the front ray. -/
theorem normal_front_projection (p : Plate) (d : Dir) (hd : d.axis = p.normal)
    {x : Point} (hx : x ∈ FrontRegion p d) : p.normal.project x ∈ p.profile.carrier := by
  obtain ⟨y, ⟨f, hf, hy⟩, t, _, rfl⟩ := hx
  obtain ⟨b, hb, hby⟩ := hf.1 hy
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  refine ⟨r, hr, ?_⟩
  intro j
  have hj := hby (p.normal.tangent j)
  rw [BlockAxisPerm.extrude_lo_tangent, BlockAxisPerm.extrude_hi_tangent] at hj
  have ht : d.displacement t (p.normal.tangent j) = 0 := by
    apply Dir.displacement_of_ne
    simpa only [hd] using Axis.tangent_ne p.normal j
  change r.lo j ≤ y (p.normal.tangent j) + d.displacement t (p.normal.tangent j) ∧
    y (p.normal.tangent j) + d.displacement t (p.normal.tangent j) ≤ r.hi j
  simpa only [ht, add_zero] using hj

theorem normal_positive_front_contained (p : Plate) (d : Dir) (hd : d.axis = p.normal)
    (hsign : d.sign = 1) :
    FrontRegion p d ⊆ {x | p.support + p.halfThickness ≤ x p.normal ∧
      p.normal.project x ∈ p.profile.carrier} := by
  intro x hx
  have hb := Gadgets.frontRegion_lower p d (p.support + p.halfThickness) hsign
    (normal_positive_mono p d hd hsign) x hx
  exact ⟨by simpa only [hd] using hb, normal_front_projection p d hd hx⟩

/-- R7B section 5's exact geometric alternatives: every foreign point is
strictly behind the front plane or absent from the key's full projection.
Supports in front of the key are allowed by the second alternative. -/
theorem key_front_empty_of_material {p q : Plate} (hp : p.normal = .x)
    (hmaterial : ∀ x ∈ q.solid, x .x < p.support + p.halfThickness ∨
      p.normal.project x ∉ p.profile.carrier) :
    Disjoint (FrontRegion p .posX) q.solid := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hf := normal_positive_front_contained p .posX hp.symm rfl hx
  rcases hmaterial x hy with hrear | hproj
  · rw [hp] at hf
    exact (not_lt_of_ge hf.1) hrear
  · exact hproj hf.2

#print axioms normal_positive_front_contained
#print axioms key_front_empty_of_material

@[simp] private theorem bridge_vec3_last {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 2 = c := rfl

def bridgeSenderRect (o : Point) (h : ℝ) (hh : 0 < h) (i : Fin 3) : Rect :=
  ![rectangle (o .x - 3*h) (o .x + 6*h) (o .y + 21*h) (o .y + 22*h)
      (by linarith) (by linarith),
    rectangle (o .x - 2*h) (o .x - h) (o .y + 20*h) (o .y + 23*h)
      (by linarith) (by linarith),
    rectangle (o .x + h) (o .x + 2*h) (o .y + 20*h) (o .y + 23*h)
      (by linarith) (by linarith)] i

def bridgeReceiverRect (o : Point) (h : ℝ) (hh : 0 < h) (i : Fin 3) : Rect :=
  ![rectangle (o .y + 20*h) (o .y + 23*h) (o .z - 2*h) (o .z - h)
      (by linarith) (by linarith),
    rectangle (o .y + 20*h) (o .y + 21*h) (o .z - h) (o .z)
      (by linarith) (by linarith),
    rectangle (o .y + 22*h) (o .y + 23*h) (o .z - h) (o .z)
      (by linarith) (by linarith)] i

theorem bridgeSender_join (o : Point) (h : ℝ) (hh : 0 < h) (i : Fin 3) :
    BlockGeom.RectJoin (bridgeSenderRect o h hh 0) (bridgeSenderRect o h hh i) := by
  apply BlockGeom.RectJoin.of_overlap
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [bridgeSenderRect, rectangle] <;>
    (repeat' constructor) <;> linarith

theorem bridgeReceiver_join (o : Point) (h : ℝ) (hh : 0 < h) (i : Fin 3) (hi : i ≠ 0) :
    BlockGeom.RectJoin (bridgeReceiverRect o h hh 0) (bridgeReceiverRect o h hh i) := by
  right
  left
  refine ⟨1, ?_, ?_⟩
  · fin_cases i <;> simp_all [bridgeReceiverRect, rectangle]
  · intro j hj
    fin_cases i <;> fin_cases j <;>
      simp_all [bridgeReceiverRect, rectangle, max_lt_iff, lt_min_iff] <;>
      (repeat' constructor) <;> linarith

theorem bridgeSender_chain (o : Point) (h : ℝ) (hh : 0 < h) :
    BlockGeom.RectChain [bridgeSenderRect o h hh 0, bridgeSenderRect o h hh 1,
      bridgeSenderRect o h hh 2] := by
  have h₂ : BlockGeom.RectChain [bridgeSenderRect o h hh 0, bridgeSenderRect o h hh 1] := by
    simpa using BlockGeom.RectChain.append (.singleton (bridgeSenderRect o h hh 0))
      (bridgeSenderRect o h hh 1) ⟨_, by simp, bridgeSender_join o h hh 1⟩
  simpa using BlockGeom.RectChain.append h₂ (bridgeSenderRect o h hh 2)
    ⟨bridgeSenderRect o h hh 0, by simp, bridgeSender_join o h hh 2⟩

theorem bridgeReceiver_chain (o : Point) (h : ℝ) (hh : 0 < h) :
    BlockGeom.RectChain [bridgeReceiverRect o h hh 0, bridgeReceiverRect o h hh 1,
      bridgeReceiverRect o h hh 2] := by
  have h₂ : BlockGeom.RectChain [bridgeReceiverRect o h hh 0, bridgeReceiverRect o h hh 1] := by
    simpa using BlockGeom.RectChain.append (.singleton (bridgeReceiverRect o h hh 0))
      (bridgeReceiverRect o h hh 1) ⟨_, by simp, bridgeReceiver_join o h hh 1 (by decide)⟩
  simpa using BlockGeom.RectChain.append h₂ (bridgeReceiverRect o h hh 2)
    ⟨bridgeReceiverRect o h hh 0, by simp, bridgeReceiver_join o h hh 2 (by decide)⟩

def bridgeSender (o : Point) (h : ℝ) (hh : 0 < h) : Plate where
  normal := .z
  support := o .z
  halfThickness := h
  thickness_pos := hh
  profile := BlockGeom.profileOfChain _ (bridgeSender_chain o h hh)

def bridgeReceiver (o : Point) (h : ℝ) (hh : 0 < h) : Plate where
  normal := .x
  support := o .x
  halfThickness := h
  thickness_pos := hh
  profile := BlockGeom.profileOfChain _ (bridgeReceiver_chain o h hh)

theorem bridgeSender_boxes (o : Point) (h : ℝ) (hh : 0 < h) :
    (bridgeSender o h hh).boxes = Gadgets.slotSender o h hh := by
  simp only [Plate.boxes, bridgeSender, BlockGeom.profileOfChain_rectangles,
    List.map_cons, List.map_nil, Gadgets.slotSender, List.cons.injEq]
  refine ⟨?_, ?_, ?_, True.intro⟩ <;> apply BlockAxisPerm.box_ext <;>
    funext a <;> cases a <;>
    norm_num [bridgeSenderRect, rectangle, Rect.extrude, Axis.tangent,
      Gadgets.brick, Gadgets.xyz] <;> ring

theorem bridgeReceiver_boxes (o : Point) (h : ℝ) (hh : 0 < h) :
    (bridgeReceiver o h hh).boxes = Gadgets.slotReceiver o h hh := by
  simp only [Plate.boxes, bridgeReceiver, BlockGeom.profileOfChain_rectangles,
    List.map_cons, List.map_nil, Gadgets.slotReceiver, List.cons.injEq]
  refine ⟨?_, ?_, ?_, True.intro⟩ <;> apply BlockAxisPerm.box_ext <;>
    funext a <;> cases a <;>
    norm_num [bridgeReceiverRect, rectangle, Rect.extrude, Axis.tangent,
      Gadgets.brick, Gadgets.xyz] <;> ring

theorem bridge_pair_mask (o : Point) (h : ℝ) (hh : 0 < h) :
    F (bridgeSender o h hh) (bridgeReceiver o h hh) = {Dir.posZ} :=
  (Gadgets.slotSender_slotReceiver_rays o h hh).exact_mask hh _ _
    (bridgeSender_boxes o h hh) (bridgeReceiver_boxes o h hh)

theorem bridge_pair_escape (o : Point) (h : ℝ) (hh : 0 < h)
    (t : ℝ) (ht : 0 ≤ t) :
    ¬ Collision (bridgeSender o h hh) (bridgeReceiver o h hh) (Dir.posZ.displacement t) := by
  change ¬ Gadgets.Hits _ _ _
  rw [bridgeSender_boxes, bridgeReceiver_boxes]
  exact (Gadgets.slotSender_slotReceiver_rays o h hh).escape t ht

theorem bridge_pair_face (o : Point) (h : ℝ) (hh : 0 < h) :
    FaceContact (bridgeSender o h hh) (bridgeReceiver o h hh) :=
  Gadgets.slotSender_slotReceiver_face o h hh _ _
    (bridgeSender_boxes o h hh) (bridgeReceiver_boxes o h hh)

theorem bridge_receiver_behind (o : Point) (h : ℝ) (hh : 0 < h) {x : Point}
    (hx : x ∈ (bridgeReceiver o h hh).solid) : x .z ≤ o .z := by
  obtain ⟨b, hb, hx⟩ := hx
  rw [bridgeReceiver_boxes] at hb
  simp only [Gadgets.slotReceiver, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
    have hz := (hx Axis.z).2 <;>
    norm_num [Gadgets.brick, Gadgets.xyz] at hz <;> linarith

theorem bridge_pair_front (o : Point) (h : ℝ) (hh : 0 < h) :
    Disjoint (FrontRegion (bridgeSender o h hh) .posZ) (bridgeReceiver o h hh).solid := by
  apply Gadgets.frontRegion_disjoint_of_upper _ _ _ (o .z + h) rfl
  · exact normal_positive_mono (bridgeSender o h hh) .posZ rfl rfl
  · intro x hx
    have hz := bridge_receiver_behind o h hh hx
    change x Axis.z < o Axis.z + h
    linarith

#print axioms bridge_pair_mask
#print axioms bridge_pair_front

section BridgeDesign

variable {V : Type*} [Fintype V] [DecidableEq V]

def pairPlates (K : V) (p q : Plate) : V ⊕ Fin 0 → Plate
  | Sum.inl v => if v = K then p else q
  | Sum.inr w => Fin.elim0 w

theorem pair_labels (K H : V) (hall : ∀ v, v = K ∨ v = H) (a : V ⊕ Fin 0) :
    a = Sum.inl K ∨ a = Sum.inl H := by
  cases a with
  | inl v => rcases hall v with rfl | rfl <;> simp
  | inr w => exact Fin.elim0 w

/-- Assembly of two already realised plates.  The unconditional bridge
constructor below supplies every geometric premise using actual slot boxes. -/
def pairDesign (frame : EndpointFrame V) (K H : V) (hne : K ≠ H)
    (hall : ∀ v, v = K ∨ v = H) (hedge : frame.graph.Adj K H)
    (p q : Plate) (d : Dir)
    (hnp : p.normal = (frame.rectangle K).normal)
    (hnq : q.normal = (frame.rectangle H).normal)
    (hsp : p.support = (frame.rectangle K).support)
    (hsq : q.support = (frame.rectangle H).support)
    (hthick : q.halfThickness = p.halfThickness)
    (hface : FaceContact p q) (hmask : F p q = {d})
    (hfront : Disjoint (FrontRegion p d) q.solid)
    (hescape : ∀ t : ℝ, 0 ≤ t → ¬ Collision p q (d.displacement t)) : Design frame := by
  let plates := pairPlates K p q
  have hHK : H ≠ K := hne.symm
  have hkp : plates (Sum.inl K) = p := by simp [plates, pairPlates]
  have hhq : plates (Sum.inl H) = q := by simp [plates, pairPlates, hHK]
  have hnc : ¬ Collision p q 0 := by simpa using hescape 0 le_rfl
  have hncr : ¬ Collision q p 0 := fun hc => hnc ((collision_symm p q).mpr hc)
  have hmaskr : F q p = {-d} := by rw [F_reverse p q, hmask]; simp
  have hreal : RealJoint p q := BlockGeom.realJoint_of_singleton hmask
  have hrealr : RealJoint q p := BlockGeom.realJoint_of_singleton hmaskr
  have hHKedge := hedge.symm
  have hpartne : (Sum.inl H : V ⊕ Fin 0) ≠ Sum.inl K := by simpa using hHK
  have hcover : ([Sum.inl K, Sum.inl H] : List (V ⊕ Fin 0)).toFinset = Finset.univ := by
    ext a
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_univ, iff_true]
    exact pair_labels K H hall a
  have hsafe : Separable plates Finset.univ := by
    rw [← hcover]
    apply BlockGeom.separable_of_schedule plates (fun _ => AxisPath.straight d)
      [Sum.inl K, Sum.inl H] (by simp [hne]) (by simp)
    apply List.Pairwise.cons
    · intro b hb u hu
      have hb' : b = Sum.inl H := by simpa using hb
      subst b
      obtain ⟨t, ht, rfl⟩ := (AxisPath.mem_trace_straight d u).mp hu
      simpa only [hkp, hhq] using hescape t ht
    · simp
  have hfree : FreeRays plates (Sum.inl K) = {d} := by
    apply BlockGeom.freeRays_eq_singleton plates hpartne
    · simpa only [hkp, hhq] using hmask
    · intro a ha
      rcases pair_labels K H hall a with rfl | rfl
      · exact (ha rfl).elim
      · simpa only [hkp, hhq] using frontRegion_disjoint_mem_F hnc hfront
  refine {
    numAux := 0
    plate := plates
    h := p.halfThickness
    h_pos := p.thickness_pos
    common_thickness := ?_
    original_normal := ?_
    original_support := ?_
    interior_disjoint := ?_
    contacts := ?_
    nonedges_disjoint := ?_
    real_joint := ?_
    hostLeft := fun w => Fin.elim0 w
    hostRight := fun w => Fin.elim0 w
    host_edge := fun w => Fin.elim0 w
    auxiliary_contact := fun w => Fin.elim0 w
    keys := {Sum.inl K}
    auxiliary_key := fun w => Fin.elim0 w
    unique_free := ?_
    keys_nontouching := ?_
    hand_rule := ?_
    separable := hsafe
    locked := bridge_localLock plates (Sum.inl K) (Sum.inl H) (pair_labels K H hall) }
  · intro a
    rcases pair_labels K H hall a with rfl | rfl <;> simp only [hkp, hhq]
    exact hthick
  · intro v
    rcases hall v with rfl | rfl
    · simpa only [hkp] using hnp
    · simpa only [hhq] using hnq
  · intro v
    rcases hall v with rfl | rfl
    · simpa only [hkp] using hsp
    · simpa only [hhq] using hsq
  · intro a b hab
    rcases pair_labels K H hall a with rfl | rfl <;>
      rcases pair_labels K H hall b with rfl | rfl <;>
      simp_all only [hkp, hhq, ne_self_iff_false, not_false_eq_true]
  · intro u v huv
    rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl <;>
      simp_all only [hkp, hhq, ne_self_iff_false, not_false_eq_true,
        faceContact_symm]
  · intro u v huv hnot
    rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl <;>
      simp_all
  · intro u v huv
    have hneq := huv.ne
    rcases hall u with rfl | rfl <;> rcases hall v with rfl | rfl <;>
      simp_all only [hkp, hhq, ne_self_iff_false, not_false_eq_true]
  · intro k hk
    have hk' := Finset.mem_singleton.mp hk
    subst k
    rw [hfree]
    simp
  · intro k hk l hl hkl
    have hk' := Finset.mem_singleton.mp hk
    have hl' := Finset.mem_singleton.mp hl
    exact (hkl (hk'.trans hl'.symm)).elim
  · intro k hk
    have hk' := Finset.mem_singleton.mp hk
    subst k
    refine ⟨d, ?_⟩
    intro a ha
    rcases pair_labels K H hall a with rfl | rfl
    · exact (ha rfl).elim
    · simpa only [hkp, hhq] using hfront

theorem canonical_bridge_design (frame : EndpointFrame V) (K H : V) (hne : K ≠ H)
    (hall : ∀ v, v = K ∨ v = H) (hedge : frame.graph.Adj K H)
    (hK : (frame.rectangle K).normal = .z) (hH : (frame.rectangle H).normal = .x) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K := by
  let o : Point := fun a => match a with
    | .x => (frame.rectangle H).support
    | .y => 0
    | .z => (frame.rectangle K).support
  let p := bridgeSender o 1 (by norm_num)
  let q := bridgeReceiver o 1 (by norm_num)
  let D := pairDesign frame K H hne hall hedge p q .posZ hK.symm hH.symm rfl rfl rfl
    (bridge_pair_face o 1 (by norm_num)) (bridge_pair_mask o 1 (by norm_num))
    (bridge_pair_front o 1 (by norm_num)) (bridge_pair_escape o 1 (by norm_num))
  refine ⟨D, rfl, ?_⟩
  change ∀ a, a ∈ ({Sum.inl K} : Finset (V ⊕ Fin 0)) ↔ a = Sum.inl K
  simp

def renamePair (a b : Axis) : BlockAxisPerm.Symmetry where
  perm := (Equiv.swap a .z).trans (Equiv.swap ((Equiv.swap a .z) b) .x)
  flip _ := false

theorem renamePair_first (a b : Axis) (hne : a ≠ b) : (renamePair a b).perm a = .z := by
  have hbz : (Equiv.swap a Axis.z) b ≠ Axis.z := by
    intro he
    have he' : (Equiv.swap a Axis.z) b = (Equiv.swap a Axis.z) a := by simpa using he
    exact hne ((Equiv.swap a Axis.z).injective he').symm
  change (Equiv.swap ((Equiv.swap a Axis.z) b) Axis.x) ((Equiv.swap a Axis.z) a) = Axis.z
  rw [Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hbz) (by decide)

theorem renamePair_second (a b : Axis) : (renamePair a b).perm b = .x := by
  simp [renamePair]

/-- Every actual two-vertex bridge, with arbitrary prescribed original key,
arbitrary distinct normal axes and arbitrary supports, has a zero-wedge
Design. There are no geometry or routing premises in this theorem. -/
theorem bridge_design (frame : EndpointFrame V) (K H : V)
    (hall : ∀ v, v = K ∨ v = H) (hedge : frame.graph.Adj K H) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K := by
  have hn := ((frame.adjacency K H).mp hedge).1
  let s := renamePair (frame.rectangle K).normal (frame.rectangle H).normal
  apply (BlockAxisPerm.exists_prescribed_key_map_iff s frame K).mp
  apply canonical_bridge_design (BlockAxisPerm.mapFrame s frame) K H hedge.ne hall hedge
  · exact renamePair_first _ _ hn
  · exact renamePair_second _ _

#print axioms bridge_design

end BridgeDesign

end
end BlockTwoNormal
end Conj1
