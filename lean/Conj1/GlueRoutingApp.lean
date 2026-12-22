import Mathlib
import Conj1.GlueRoutingHooks

namespace Conj1
namespace GlueRoutingApp

noncomputable section
attribute [local instance] Classical.propDecidable

theorem terminalK_disjoint_of_components {n : ℕ} (isB fin : Fin n → Prop)
    (x u v r len : Fin n → ℝ) (w Y : ℝ)
    (hx : ∀ i j : Fin n, i < j → x i + 2*w < x j)
    (hcross : ∀ i j : Fin n, i < j → u i < x j-w ∨ v j+2*w < v i)
    (hLO : ∀ i j : Fin n, i ≠ j →
      Disjoint (Routing.lLead x u v w Y i) (Routing.tOb isB fin x u v r len w j))
    (hOO : ∀ i j : Fin n, i ≠ j →
      Disjoint (Routing.tOb isB fin x u v r len w i) (Routing.tOb isB fin x u v r len w j)) :
    ∀ i j : Fin n, i ≠ j →
      Disjoint (Routing.lLead x u v w Y i ∪ Routing.tOb isB fin x u v r len w i)
        (Routing.lLead x u v w Y j ∪ Routing.tOb isB fin x u v r len w j) := by
  have hLL : ∀ i j : Fin n, i ≠ j →
      Disjoint (Routing.lLead x u v w Y i) (Routing.lLead x u v w Y j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hp hq
    rcases lt_or_gt_of_ne hij with h | h
    · exact Routing.lLead_false (hx i j h) (hcross i j h) hp hq
    · exact Routing.lLead_false (hx j i h) (hcross j i h) hq hp
  intro i j hij
  rw [Set.disjoint_left]
  rintro p (hpL | hpO) (hqL | hqO)
  · exact Set.disjoint_left.mp (hLL i j hij) hpL hqL
  · exact Set.disjoint_left.mp (hLO i j hij) hpL hqO
  · exact Set.disjoint_left.mp (hLO j i hij.symm) hqL hpO
  · exact Set.disjoint_left.mp (hOO i j hij) hpO hqO

theorem terminalK_disjoint_of_numeric {n : ℕ} (isB fin : Fin n → Prop)
    (x u v r len : Fin n → ℝ) (w Y : ℝ)
    (hx : ∀ i j : Fin n, i < j → x i + 2*w < x j) (hu : ∀ i, x i+w ≤ u i)
    (hcross : ∀ i j : Fin n, i < j → u i < x j-w ∨ v j+2*w < v i)
    (hOb : ∀ i j : Fin n, i ≠ j →
      (isB j → u i < x j-r j ∨ x j+r j < x i-w ∨ v i < v j ∨
        (fin j ∧ v j+w+len j < v i-w ∧ x i+w < x j-r j)) ∧
      (¬ isB j → (x i+w < u j ∨ v i+w < v j-r j ∨ (fin j ∧ u j+len j < x i-w)) ∧
        (u i < u j ∨ v i+w < v j-r j ∨ v j+r j < v i-w ∨
          (fin j ∧ u j+len j < x i-w))))
    (hOO : ∀ i j : Fin n, i ≠ j →
      Disjoint (Routing.tOb isB fin x u v r len w i) (Routing.tOb isB fin x u v r len w j)) :
    ∀ i j : Fin n, i ≠ j →
      Disjoint (Routing.lLead x u v w Y i ∪ Routing.tOb isB fin x u v r len w i)
        (Routing.lLead x u v w Y j ∪ Routing.tOb isB fin x u v r len w j) := by
  apply terminalK_disjoint_of_components isB fin x u v r len w Y hx hcross
  · intro i j hij
    exact Routing.lLead_disjoint_tOb (hu i) (hOb i j hij).1 (hOb i j hij).2
  · exact hOO

/-! ## Numeric application of the general routing theorem

All protected regions will be terminal rectangles or strips. There is no
additional forbidden-rectangle list in this application. This explicit
numeric input is to be constructed from the actual layout below; its
existence is not assumed as the conclusion of the frame theorem.
-/

structure ChannelInput (L : Type*) where
  n : ℕ
  label : Fin n → L
  isB : Fin n → Prop
  finite : Fin n → Prop
  core : Fin n → Prop
  x : Fin n → ℝ
  u : Fin n → ℝ
  v : Fin n → ℝ
  radius : Fin n → ℝ
  length : Fin n → ℝ
  w : ℝ
  busDepth : ℝ
  busY : ℝ
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  width_pos : 0 < w
  depth_pos : 0 < busDepth
  slots : ∀ i j : Fin n, i < j → x i+2*w < x j
  nonalternating : ∀ i j k l : Fin n, core i → core j → core k → core l →
    i < j → j < k → k < l → label i = label k → label j = label l → label i = label j
  boxes : ∀ e, ¬ core e → finite e ∧ w ≤ radius e ∧ 0 ≤ length e ∧
    ∃ g, core g ∧ label g = label e
  vertical : ∀ i, busY < v i-w
  side_vertical : ∀ i, ¬ isB i → busY < v i-radius i
  horizontal : ∀ i, x i+w ≤ u i
  bottom_gate : ∀ i, isB i → u i = x i+w
  left_gate : ∀ i, ¬ isB i → x i+w < u i
  crossing : ∀ i j : Fin n, i < j → u i < x j-w ∨ v j+2*w < v i
  obstacle_test : ∀ i j : Fin n, i ≠ j →
    (isB j → u i < x j-radius j ∨ x j+radius j < x i-w ∨ v i < v j ∨
      (finite j ∧ v j+w+length j < v i-w ∧ x i+w < x j-radius j)) ∧
    (¬ isB j → (x i+w < u j ∨ v i+w < v j-radius j ∨
      (finite j ∧ u j+length j < x i-w)) ∧
      (u i < u j ∨ v i+w < v j-radius j ∨ v j+radius j < v i-w ∨
        (finite j ∧ u j+length j < x i-w)))
  obstacles_disjoint : ∀ i j : Fin n, i ≠ j →
    Disjoint (Routing.tOb isB finite x u v radius length w i)
      (Routing.tOb isB finite x u v radius length w j)
  interior_bounds : ∀ e, ¬ core e → ∀ p ∈ Routing.lLead x u v w busY e ∪
    Routing.tOb isB finite x u v radius length w e, left < p.1 ∧ p.1 < right ∧ p.2 < top
  left_bound : ∀ i, left ≤ x i-w
  right_bound : ∀ i, u i ≤ right
  bottom_bound : bottom ≤ busY-busDepth
  top_bound : ∀ i, v i+w ≤ top
  represented : ∀ a, ∃ i, label i = a

def ChannelInput.lead {L : Type*} (d : ChannelInput L) (i : Fin d.n) : Set PlanePoint :=
  GlueGeom.routingPlane ⁻¹' Routing.lLead d.x d.u d.v d.w d.busY i

def ChannelInput.obstacle {L : Type*} (d : ChannelInput L) (i : Fin d.n) : Set PlanePoint :=
  GlueGeom.routingPlane ⁻¹' Routing.tOb d.isB d.finite d.x d.u d.v d.radius d.length d.w i

def ChannelInput.virtualGate {L : Type*} (d : ChannelInput L) (i : Fin d.n) : Set PlanePoint :=
  GlueGeom.routingPlane ⁻¹' Routing.tGate d.isB d.x d.u d.v d.w i

structure ChannelProfiles {L : Type*} (d : ChannelInput L) where
  profile : L → Profile
  lead_subset : ∀ i, d.lead i ⊆ (profile (d.label i)).carrier
  gate_subset : ∀ i, d.virtualGate i ⊆ (profile (d.label i)).carrier
  disjoint : ∀ a b, a ≠ b → Disjoint (profile a).carrier (profile b).carrier
  entry : ∀ a i p, p ∈ (profile a).carrier → p ∈ d.obstacle i → p ∈ d.virtualGate i
  foreign : ∀ a i, a ≠ d.label i → Disjoint (profile a).carrier (d.obstacle i)
  contained : ∀ a, (profile a).carrier ⊆
    GlueGeom.routingPlane ⁻¹' Routing.rect d.left d.right d.bottom d.top
  separated : ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ a b, a ≠ b →
    ∀ p ∈ (profile a).carrier, ∀ q ∈ (profile b).carrier,
      epsilon ≤ dist (GlueGeom.routingPlane p) (GlueGeom.routingPlane q)

theorem channelProfiles_exists {L : Type*} (d : ChannelInput L) : Nonempty (ChannelProfiles d) := by
  classical
  have hK := terminalK_disjoint_of_numeric d.isB d.finite d.x d.u d.v d.radius d.length
    d.w d.busY d.slots d.horizontal d.crossing d.obstacle_test d.obstacles_disjoint
  let noRect : Fin 0 → ℝ := Fin.elim0
  obtain ⟨_, _, C, hrect, hfat, hconn, _, hdisj, hlead, hgate, hentry, hforeign,
      _, hdom, _, hsep, _⟩ :=
    Routing.routing_for_glue_general_of_disjoint d.label d.isB d.finite d.core
      d.x d.u d.v d.radius d.length noRect noRect noRect noRect
      d.w d.busDepth d.busY d.left d.right d.bottom d.top
      d.width_pos d.depth_pos d.slots d.nonalternating d.boxes
      d.vertical d.side_vertical d.horizontal d.bottom_gate d.left_gate
      (fun i j hij _ => d.crossing i j hij) d.obstacle_test
      (fun _ j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (fun e _ i hie => hK e i hie.symm) (fun _ _ j => Fin.elim0 j)
      d.interior_bounds d.left_bound d.right_bound d.bottom_bound d.top_bound
  have hne : ∀ a, (C a).Nonempty := fun a => (hconn a (d.represented a)).nonempty
  let profile : L → Profile := fun a => GlueGeom.routingProfile (hrect a) (hfat a) (hne a)
  have hcarrier : ∀ a, (profile a).carrier = GlueGeom.routingPlane ⁻¹' C a :=
    fun a => GlueGeom.routingProfile_carrier (hrect a) (hfat a) (hne a)
  refine ⟨{
    profile := profile
    lead_subset := ?_
    gate_subset := ?_
    disjoint := ?_
    entry := ?_
    foreign := ?_
    contained := ?_
    separated := ?_ }⟩
  · intro i p hp
    rw [hcarrier]
    exact hlead i hp
  · intro i p hp
    rw [hcarrier]
    exact hgate i hp
  · intro a b hab
    rw [hcarrier, hcarrier]
    exact (hdisj a b hab).preimage _
  · intro a i p hp hw
    rw [hcarrier] at hp
    exact hentry a i ⟨hp, hw⟩
  · intro a i hai
    rw [hcarrier]
    exact (hforeign a i hai).preimage _
  · intro a p hp
    rw [hcarrier] at hp
    exact hdom a hp
  · obtain ⟨epsilon, hepsilon, hsep⟩ := hsep
    refine ⟨epsilon, hepsilon, ?_⟩
    intro a b hab p hp q hq
    rw [hcarrier] at hp hq
    exact hsep a b hab (GlueGeom.routingPlane p) hp (GlueGeom.routingPlane q) hq

def channelProfiles {L : Type*} (d : ChannelInput L) : ChannelProfiles d :=
  Classical.choice (channelProfiles_exists d)

/-- An actual increasing enumeration of distinct real slot positions.
The index type may be empty; no artificial Nonempty assumption is used. -/
structure SortedSlots (I : Type*) (x : I → ℝ) where
  size : ℕ
  item : Fin size → I
  onto : Function.Surjective item
  increasing : StrictMono (fun i => x (item i))

theorem sortedSlots_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (hx : Function.Injective x) : Nonempty (SortedSlots I x) := by
  classical
  let positions : Finset ℝ := Finset.univ.image x
  let e := positions.orderEmbOfFin rfl
  have hex : ∀ i : Fin positions.card, ∃ t : I, x t = e i := by
    intro i
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem positions rfl i)
    exact ⟨t, ht⟩
  choose pick hpick using hex
  refine ⟨{
    size := positions.card
    item := pick
    onto := ?_
    increasing := ?_ }⟩
  · intro t
    have hm : x t ∈ positions := Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩
    have hr : x t ∈ Set.range e := by
      dsimp [e]
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr hm
    obtain ⟨i, hi⟩ := hr
    exact ⟨i, hx ((hpick i).trans hi)⟩
  · intro i j hij
    change x (pick i) < x (pick j)
    rw [hpick, hpick]
    exact e.strictMono hij

def sortSlots {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (hx : Function.Injective x) : SortedSlots I x :=
  Classical.choice (sortedSlots_nonempty x hx)

def SortedSlots.index {I : Type*} {x : I → ℝ} (e : SortedSlots I x) (t : I) : Fin e.size :=
  Classical.choose (e.onto t)

@[simp] theorem SortedSlots.item_index {I : Type*} {x : I → ℝ} (e : SortedSlots I x) (t : I) :
    e.item (e.index t) = t := Classical.choose_spec (e.onto t)

theorem SortedSlots.item_injective {I : Type*} {x : I → ℝ} (e : SortedSlots I x) :
    Function.Injective e.item := by
  intro i j hij
  exact e.increasing.injective (congrArg x hij)

theorem SortedSlots.separated {I : Type*} {x : I → ℝ} (e : SortedSlots I x)
    (w : ℝ) (hw : 0 < w)
    (hgap : ∀ i j : I, i ≠ j → x i+2*w < x j ∨ x j+2*w < x i) :
    ∀ i j : Fin e.size, i < j → x (e.item i)+2*w < x (e.item j) := by
  intro i j hij
  have hm := e.increasing hij
  rcases hgap (e.item i) (e.item j) (fun h => (ne_of_lt hij) (e.item_injective h)) with h | h
  · exact h
  · linarith only [hm, h, hw]

/-! ## Free bus slots for actual low XY terminals

The bus position depends on the band/slot pair, NOT on the support b of the
physical gate. Repeated physical x coordinates therefore cause no slot
collision. Increasing physical height means decreasing bus position.
-/

def xyBusCode {N : ℕ} (p : Fin N × Fin N) : ℕ := p.1.val * N + p.2.val

theorem xyBusCode_lt_square {N : ℕ} (p : Fin N × Fin N) : xyBusCode p < N^2 := by
  calc
    xyBusCode p < p.1.val*N+N := Nat.add_lt_add_left p.2.isLt _
    _ = (p.1.val+1)*N := by ring
    _ ≤ N*N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt p.1.isLt)
    _ = N^2 := by ring

theorem xyBusCode_lt_of_band_lt {N : ℕ} {p q : Fin N × Fin N} (h : p.1 < q.1) :
    xyBusCode p < xyBusCode q := by
  calc
    xyBusCode p < p.1.val*N+N := Nat.add_lt_add_left p.2.isLt _
    _ = (p.1.val+1)*N := by ring
    _ ≤ q.1.val*N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
    _ ≤ xyBusCode q := by dsimp [xyBusCode]; omega

theorem xyBusCode_lt_cases {N : ℕ} {p q : Fin N × Fin N} (h : xyBusCode p < xyBusCode q) :
    p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rcases lt_trichotomy p.1 q.1 with hpq | heq | hqp
  · exact Or.inl hpq
  · right
    refine ⟨heq, ?_⟩
    have hb : p.1.val = q.1.val := congrArg Fin.val heq
    change p.2.val < q.2.val
    dsimp [xyBusCode] at h
    rw [hb] at h
    omega
  · have h' := xyBusCode_lt_of_band_lt hqp
    omega

theorem xyBusCode_injective {N : ℕ} : Function.Injective (@xyBusCode N) := by
  intro p q h
  have hb : p.1 = q.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hpq | hqp
    · exact (ne_of_lt (xyBusCode_lt_of_band_lt hpq)) h
    · exact (ne_of_gt (xyBusCode_lt_of_band_lt hqp)) h
  have hs : p.2 = q.2 := by
    apply Fin.ext
    have hb' : p.1.val = q.1.val := congrArg Fin.val hb
    dsimp [xyBusCode] at h
    rw [hb'] at h
    omega
  exact Prod.ext hb hs

def xyBusX {N : ℕ} (m : ℝ) (p : Fin N × Fin N) : ℝ :=
  m-20 + ((N : ℝ)^2 - (xyBusCode p : ℝ))/((N : ℝ)^2+1)

def xyBusWidth (N : ℕ) : ℝ := 1/(1000*((N : ℝ)^2+(N : ℝ)+1))

/-- Literal global XY height, written independently of the unbuilt full family. -/
def xyBusHeight {N : ℕ} (m : ℝ) (p : Fin N × Fin N) : ℝ :=
  m-1000-100*((N : ℝ)+1)*((N : ℝ)-(p.1.val : ℝ))+10*((p.2.val : ℝ)+1)

theorem xyBusWidth_pos (N : ℕ) : 0 < xyBusWidth N := by dsimp [xyBusWidth]; positivity

theorem xyBusWidth_lt (N : ℕ) : xyBusWidth N < (1/200 : ℝ) := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hden : 0 < 1000*((N : ℝ)^2+(N : ℝ)+1) := by positivity
  dsimp [xyBusWidth]
  apply (div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 200)).2
  nlinarith [sq_nonneg (N : ℝ)]

theorem xyBusX_bounds {N : ℕ} (m : ℝ) (p : Fin N × Fin N) :
    m-20 < xyBusX m p ∧ xyBusX m p < m-19 := by
  have hden : 0 < (N : ℝ)^2+1 := by positivity
  have hk0 : (0 : ℝ) ≤ (xyBusCode p : ℝ) := Nat.cast_nonneg _
  have hk : (xyBusCode p : ℝ) < (N : ℝ)^2 := by exact_mod_cast xyBusCode_lt_square p
  have hf0 : 0 < ((N : ℝ)^2-(xyBusCode p : ℝ))/((N : ℝ)^2+1) :=
    div_pos (by linarith only [hk]) hden
  have hf1 : ((N : ℝ)^2-(xyBusCode p : ℝ))/((N : ℝ)^2+1) < 1 := by
    apply (div_lt_iff₀ hden).2
    linarith only [hk0]
  dsimp [xyBusX]
  constructor <;> linarith only [hf0, hf1]

theorem xyBusWidth_twice_lt_code_step (N : ℕ) :
    2*xyBusWidth N < 1/((N : ℝ)^2+1) := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlarge : 0 < 1000*((N : ℝ)^2+(N : ℝ)+1) := by positivity
  have hsmall : 0 < (N : ℝ)^2+1 := by positivity
  calc
    2*xyBusWidth N = 2/(1000*((N : ℝ)^2+(N : ℝ)+1)) := by dsimp [xyBusWidth]; ring
    _ < 1/((N : ℝ)^2+1) := by
      apply (div_lt_div_iff₀ hlarge hsmall).2
      nlinarith [sq_nonneg (N : ℝ)]

theorem xyBusX_gap {N : ℕ} (m : ℝ) {p q : Fin N × Fin N} (h : xyBusCode p < xyBusCode q) :
    xyBusX m q + 2*xyBusWidth N < xyBusX m p := by
  have hden : 0 < (N : ℝ)^2+1 := by positivity
  have hc : (xyBusCode p : ℝ)+1 ≤ (xyBusCode q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  have heq : xyBusX m p-xyBusX m q =
      ((xyBusCode q : ℝ)-(xyBusCode p : ℝ))/((N : ℝ)^2+1) := by dsimp [xyBusX]; ring
  have hstep : 1/((N : ℝ)^2+1) ≤ xyBusX m p-xyBusX m q := by
    rw [heq]
    exact div_le_div_of_nonneg_right (by linarith only [hc]) hden.le
  have hw := xyBusWidth_twice_lt_code_step N
  linarith only [hstep, hw]

theorem xyBusX_distinct_gap {N : ℕ} (m : ℝ) {p q : Fin N × Fin N} (hne : p ≠ q) :
    xyBusX m p+2*xyBusWidth N < xyBusX m q ∨ xyBusX m q+2*xyBusWidth N < xyBusX m p := by
  have hk : xyBusCode p ≠ xyBusCode q := fun h => hne (xyBusCode_injective h)
  rcases lt_or_gt_of_ne hk with hpq | hqp
  · exact Or.inr (xyBusX_gap m hpq)
  · exact Or.inl (xyBusX_gap m hqp)

theorem xyBusHeight_gap {N : ℕ} (m : ℝ) {p q : Fin N × Fin N} (h : xyBusCode p < xyBusCode q) :
    xyBusHeight m p+10 ≤ xyBusHeight m q := by
  rcases xyBusCode_lt_cases h with hb | ⟨hb, hs⟩
  · have hband : (p.1.val : ℝ)+1 ≤ (q.1.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hb
    have hpSlot : (p.2.val : ℝ)+1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt p.2.isLt
    have hqSlot : (0 : ℝ) ≤ (q.2.val : ℝ) := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hprod : (N : ℝ)+1 ≤ ((N : ℝ)+1)*((q.1.val : ℝ)-(p.1.val : ℝ)) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (N : ℝ)+1 by linarith only [hn])
        (show (0 : ℝ) ≤ (q.1.val : ℝ)-(p.1.val : ℝ)-1 by linarith only [hband])]
    dsimp [xyBusHeight]
    nlinarith only [hprod, hpSlot, hqSlot, hn]
  · have hslot : (p.2.val : ℝ)+1 ≤ (q.2.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hs
    have hb' : (p.1.val : ℝ) = (q.1.val : ℝ) := by exact_mod_cast congrArg Fin.val hb
    dsimp [xyBusHeight]
    rw [hb']
    linarith only [hslot]

theorem xyBusHeight_distinct_gap {N : ℕ} (m : ℝ) {p q : Fin N × Fin N} (hne : p ≠ q) :
    xyBusHeight m p+10 ≤ xyBusHeight m q ∨ xyBusHeight m q+10 ≤ xyBusHeight m p := by
  have hk : xyBusCode p ≠ xyBusCode q := fun h => hne (xyBusCode_injective h)
  rcases lt_or_gt_of_ne hk with hpq | hqp
  · exact Or.inl (xyBusHeight_gap m hpq)
  · exact Or.inr (xyBusHeight_gap m hqp)

theorem xyBusX_lt_height_reverse {N : ℕ} (m : ℝ) {p q : Fin N × Fin N}
    (h : xyBusX m p < xyBusX m q) : xyBusHeight m q+10 ≤ xyBusHeight m p := by
  have hk : xyBusCode q < xyBusCode p := by
    by_contra hn
    have hle : xyBusCode p ≤ xyBusCode q := le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hg := xyBusX_gap m hlt
      have hw := xyBusWidth_pos N
      linarith only [h, hg, hw]
    · have hpq : p = q := xyBusCode_injective heq
      subst q
      exact lt_irrefl _ h
  exact xyBusHeight_gap m hk

theorem bandSlot_injective {V : Type*} {N : ℕ} (band : V ≃ Fin N)
    (slot : V → (V ≃ Fin N)) :
    Function.Injective (fun p : V × V => (band p.1, slot p.1 p.2)) := by
  intro p q h
  have hy : p.1 = q.1 := band.injective (congrArg Prod.fst h)
  have hx : p.2 = q.2 := by
    apply (slot q.1).injective
    have hs := congrArg Prod.snd h
    simpa only [hy] using hs
  exact Prod.ext hy hx

/-! ## Actual private-column separation, without distinct-support assumptions -/

theorem privateSlot_gap {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (frame : EndpointFrame V) (d e : ℕ) (i j : Fin (Fintype.card V))
    (hne : (d, i) ≠ (e, j)) :
    GlueGeom.globalPrivateSlot frame d i + 5 < GlueGeom.globalPrivateSlot frame e j ∨
      GlueGeom.globalPrivateSlot frame e j + 5 < GlueGeom.globalPrivateSlot frame d i := by
  rcases lt_trichotomy d e with hde | rfl | hed
  · right
    have hgap := GlueGeom.globalCapOrigin_gap frame hde
    have hlo := (GlueGeom.globalPrivateSlot_inside frame d i).1
    have hhi := (GlueGeom.globalPrivateSlot_inside frame e j).2
    have hD := GlueGeom.globalDelta_one_le frame
    linarith only [hgap, hlo, hhi, hD]
  · have hij : i ≠ j := fun he => hne (by subst j; rfl)
    rcases lt_or_gt_of_ne hij with hij | hji
    · left
      have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (Nat.succ_le_iff.mpr hij)
      dsimp [GlueGeom.globalPrivateSlot]
      linarith only [hcast]
    · right
      have hcast : (j : ℝ) + 1 ≤ (i : ℝ) := by
        exact_mod_cast (Nat.succ_le_iff.mpr hji)
      dsimp [GlueGeom.globalPrivateSlot]
      linarith only [hcast]
  · left
    have hgap := GlueGeom.globalCapOrigin_gap frame hed
    have hlo := (GlueGeom.globalPrivateSlot_inside frame e j).1
    have hhi := (GlueGeom.globalPrivateSlot_inside frame d i).2
    have hD := GlueGeom.globalDelta_one_le frame
    linarith only [hgap, hlo, hhi, hD]

/-! ## Actual terminals, including singleton anchors for missing X cores -/

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}

abbrev XLabel (frame : EndpointFrame V) :=
  {v : V // (frame.rectangle v).normal = .x}

abbrev YLabel (frame : EndpointFrame V) :=
  {v : V // (frame.rectangle v).normal = .y}

abbrev CapTerminal (frame : EndpointFrame V) (a : Axis) :=
  {p : V × V // (frame.rectangle p.1).normal = .z ∧
    (frame.rectangle p.2).normal = a ∧ frame.graph.Adj p.1 p.2}

abbrev XYTerminal (frame : EndpointFrame V) :=
  {p : V × V // (frame.rectangle p.1).normal = .y ∧
    (frame.rectangle p.2).normal = .x ∧ frame.graph.Adj p.2 p.1}

def HasSelectedY (s : GlueGeom.GlobalLayout frame) (x : V) : Prop :=
  ∃ y : V, (frame.rectangle y).normal = .y ∧
    y ∈ s.orderData.roots.selected ∧ frame.graph.Adj x y

abbrev XDummy (s : GlueGeom.GlobalLayout frame) :=
  {x : XLabel frame // ¬ HasSelectedY s x.val}

abbrev XTerm (s : GlueGeom.GlobalLayout frame) :=
  (CapTerminal frame .x ⊕ XYTerminal frame) ⊕ XDummy s

abbrev YTerm (frame : EndpointFrame V) := CapTerminal frame .y ⊕ YLabel frame

noncomputable instance xTermFintype (s : GlueGeom.GlobalLayout frame) : Fintype (XTerm s) := by
  classical
  infer_instance

noncomputable instance yTermFintype : Fintype (YTerm frame) := by
  classical
  infer_instance

def xTermLabel (s : GlueGeom.GlobalLayout frame) : XTerm s → XLabel frame
  | .inl (.inl p) => ⟨p.val.2, p.property.2.1⟩
  | .inl (.inr p) => ⟨p.val.2, p.property.2.1⟩
  | .inr p => p.val

def yTermLabel : YTerm frame → YLabel frame
  | .inl p => ⟨p.val.2, p.property.2.1⟩
  | .inr y => y

structure RawTerminal where
  x : ℝ
  u : ℝ
  v : ℝ
  r : ℝ
  len : ℝ
  isB : Prop
  finite : Prop
  core : Prop

def routeWidth (frame : EndpointFrame V) : ℝ := xyBusWidth (Fintype.card V)

def routeBusY (frame : EndpointFrame V) : ℝ :=
  GlueGeom.globalSupportMin frame - 2000 - 200*((Fintype.card V : ℝ)+1)^2

def privateCenter (s : GlueGeom.GlobalLayout frame) (p : V × V) : ℝ :=
  GlueGeom.globalPrivateSlot frame (s.depth p.1).val (s.index p.2)

@[simp] theorem privateCenter_eq_xPort (s : GlueGeom.GlobalLayout frame) (z v : V) :
    privateCenter s (z,v) = (s.xPort z v).eta := rfl

@[simp] theorem privateCenter_eq_yPort (s : GlueGeom.GlobalLayout frame) (z v : V) :
    privateCenter s (z,v) = (s.yPort z v).xi := rfl

def finiteCapCoordinates (a c : ℝ) : RawTerminal where
  x := a-9/4
  u := a-2
  v := c
  r := 2
  len := 4
  isB := False
  finite := True
  core := False

def dummyX (s : GlueGeom.GlobalLayout frame) (v : V) : ℝ :=
  GlueGeom.globalCapOrigin frame (Fintype.card V)-10*(((s.index v).val : ℝ)+1)

def xTermCoordinates (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) :
    XTerm s → RawTerminal
  | .inl (.inl p) => finiteCapCoordinates (privateCenter s p.val) (frame.rectangle p.val.1).support
  | .inl (.inr p) => {
      x := xyBusX (GlueGeom.globalSupportMin frame) (t.band p.val.1,t.slot p.val.1 p.val.2)
      u := (frame.rectangle p.val.1).support-2
      v := xyBusHeight (GlueGeom.globalSupportMin frame) (t.band p.val.1,t.slot p.val.1 p.val.2)
      r := 2
      len := 4
      isB := False
      finite := p.val.1 ∉ s.orderData.roots.selected
      core := p.val.1 ∈ s.orderData.roots.selected }
  | .inr p => {
      x := dummyX s p.val.val
      u := dummyX s p.val.val+routeWidth frame
      v := routeBusY frame+2-routeWidth frame
      r := 2
      len := 0
      isB := True
      finite := False
      core := True }

def yTermCoordinates (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) :
    YTerm frame → RawTerminal := by
  classical
  exact fun
    | .inl p => if s.distinguishedRootHost p.val.2 p.val.1 then {
        x := privateCenter s p.val
        u := privateCenter s p.val+routeWidth frame
        v := (frame.rectangle p.val.1).support-2-routeWidth frame
        r := 2
        len := 0
        isB := True
        finite := False
        core := True }
      else finiteCapCoordinates (privateCenter s p.val) (frame.rectangle p.val.1).support
    | .inr y => {
        x := xyBusX (GlueGeom.globalSupportMin frame) (t.band y.val,⟨0,Fintype.card_pos⟩)
        u := GlueGeom.globalCut frame-11/10
        v := (t.bandData y.val).B+8
        r := 10*(Fintype.card V : ℝ)+2
        len := 0
        isB := False
        finite := False
        core := True }

theorem xLabel_has_core (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    (x : XLabel frame) :
    ∃ e : XTerm s, (xTermCoordinates s t e).core ∧ xTermLabel s e = x := by
  classical
  by_cases h : HasSelectedY s x.val
  · obtain ⟨y,hy,hsel,hedge⟩ := h
    let p : XYTerminal frame := ⟨(y,x.val),hy,x.property,hedge⟩
    exact ⟨.inl (.inr p),hsel,Subtype.ext rfl⟩
  · exact ⟨.inr ⟨x,h⟩,True.intro,rfl⟩

theorem yLabel_has_core (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    (y : YLabel frame) :
    ∃ e : YTerm frame, (yTermCoordinates s t e).core ∧ yTermLabel e = y :=
  ⟨.inr y,True.intro,rfl⟩

theorem xTerm_has_core_ancestor (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    (e : XTerm s) :
    ∃ g : XTerm s, (xTermCoordinates s t g).core ∧ xTermLabel s g = xTermLabel s e :=
  xLabel_has_core s t (xTermLabel s e)

theorem yTerm_has_core_ancestor (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    (e : YTerm frame) :
    ∃ g : YTerm frame, (yTermCoordinates s t g).core ∧ yTermLabel g = yTermLabel e :=
  yLabel_has_core s t (yTermLabel e)

theorem privateCenterKey_injective (s : GlueGeom.GlobalLayout frame) :
    Function.Injective (fun p : V × V => ((s.depth p.1).val,s.index p.2)) := by
  intro p q h
  apply Prod.ext
  · apply s.depth.injective
    apply Fin.ext
    exact congrArg Prod.fst h
  · exact s.index.injective (congrArg Prod.snd h)

theorem privateCenter_gap (s : GlueGeom.GlobalLayout frame) {p q : V × V} (hne : p ≠ q) :
    privateCenter s p+5 < privateCenter s q ∨ privateCenter s q+5 < privateCenter s p :=
  privateSlot_gap frame (s.depth p.1).val (s.depth q.1).val (s.index p.2) (s.index q.2)
    (fun h => hne (privateCenterKey_injective s h))

theorem privateCenter_injective (s : GlueGeom.GlobalLayout frame) :
    Function.Injective (privateCenter s) := by
  intro p q h
  by_contra hn
  rcases privateCenter_gap s hn with h' | h' <;> linarith only [h,h']

theorem xyTerminal_height (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    (y x : V) : xyBusHeight (GlueGeom.globalSupportMin frame) (t.band y,t.slot y x) =
      (t.port y x).placement.height := by
  simp [xyBusHeight, GlueGeom.XYLayout.port, GlueGeom.XYLayout.bandData,
    BlockGeom.xyBandBase, BlockGeom.XYBandPort.height]

theorem routeWidth_pos (frame : EndpointFrame V) : 0 < routeWidth frame :=
  xyBusWidth_pos (Fintype.card V)

theorem routeWidth_lt (frame : EndpointFrame V) : routeWidth frame < 1/200 :=
  xyBusWidth_lt (Fintype.card V)

theorem routeWidth_twice_lt_five (frame : EndpointFrame V) : 2*routeWidth frame < 5 := by
  linarith only [routeWidth_lt frame]

theorem privateCenter_far (s : GlueGeom.GlobalLayout frame) (p : V × V) :
    privateCenter s p+1 < GlueGeom.globalSupportMin frame-90 :=
  (GlueGeom.globalPrivateSlot_inside frame (s.depth p.1).val (s.index p.2)).2.trans
    (GlueGeom.globalCapOrigin_far frame (s.depth p.1).val)

theorem dummyX_far (s : GlueGeom.GlobalLayout frame) (v : V) :
    dummyX s v < GlueGeom.globalSupportMin frame-90 := by
  have hfar := GlueGeom.globalCapOrigin_far frame (Fintype.card V)
  have hW := GlueGeom.globalWidth_pos frame
  have hi : (0 : ℝ) ≤ ((s.index v).val : ℝ) := Nat.cast_nonneg _
  dsimp [dummyX]
  linarith only [hfar,hW,hi]

theorem dummy_left_caps (s : GlueGeom.GlobalLayout frame) (v : V) (p : V × V) :
    dummyX s v+5 < privateCenter s p-9/4 := by
  have hgap := GlueGeom.globalCapOrigin_gap frame (s.depth p.1).isLt
  have hlo := (GlueGeom.globalPrivateSlot_inside frame (s.depth p.1).val (s.index p.2)).1
  change GlueGeom.globalCapOrigin frame (s.depth p.1).val+1 < privateCenter s p at hlo
  have hW := GlueGeom.globalWidth_pos frame
  have hD := GlueGeom.globalDelta_one_le frame
  have hi : (0 : ℝ) ≤ ((s.index v).val : ℝ) := Nat.cast_nonneg _
  dsimp [dummyX]
  linarith only [hgap,hlo,hW,hD,hi]

theorem dummyX_gap (s : GlueGeom.GlobalLayout frame) {u v : V} (hne : u ≠ v) :
    dummyX s u+5 < dummyX s v ∨ dummyX s v+5 < dummyX s u := by
  have hi : s.index u ≠ s.index v := fun h => hne (s.index.injective h)
  rcases lt_or_gt_of_ne hi with huv | hvu
  · right
    have hcast : ((s.index u).val : ℝ)+1 ≤ ((s.index v).val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt huv
    dsimp [dummyX]
    linarith only [hcast]
  · left
    have hcast : ((s.index v).val : ℝ)+1 ≤ ((s.index u).val : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hvu
    dsimp [dummyX]
    linarith only [hcast]

theorem capSlot_before_xy (s : GlueGeom.GlobalLayout frame) (p : V × V)
    (q : Fin (Fintype.card V) × Fin (Fintype.card V)) :
    privateCenter s p-9/4+2*routeWidth frame < xyBusX (GlueGeom.globalSupportMin frame) q := by
  have hc := privateCenter_far s p
  have hx := (xyBusX_bounds (GlueGeom.globalSupportMin frame) q).1
  linarith only [hc,hx,routeWidth_twice_lt_five frame]

theorem dummyX_before_xy (s : GlueGeom.GlobalLayout frame) (v : V)
    (q : Fin (Fintype.card V) × Fin (Fintype.card V)) :
    dummyX s v+2*routeWidth frame < xyBusX (GlueGeom.globalSupportMin frame) q := by
  have hd := dummyX_far s v
  have hx := (xyBusX_bounds (GlueGeom.globalSupportMin frame) q).1
  linarith only [hd,hx,routeWidth_twice_lt_five frame]

theorem xTerm_slot_gap (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    {e f : XTerm s} (hne : e ≠ f) :
    (xTermCoordinates s t e).x+2*routeWidth frame < (xTermCoordinates s t f).x ∨
      (xTermCoordinates s t f).x+2*routeWidth frame < (xTermCoordinates s t e).x := by
  classical
  have hw := routeWidth_twice_lt_five frame
  rcases e with (p | p) | p <;> rcases f with (q | q) | q
  · have hpq : p.val ≠ q.val := by
      intro h
      have h' : p = q := Subtype.ext h
      cases h'
      exact hne rfl
    change privateCenter s p.val-9/4+2*routeWidth frame < privateCenter s q.val-9/4 ∨
      privateCenter s q.val-9/4+2*routeWidth frame < privateCenter s p.val-9/4
    rcases privateCenter_gap s hpq with h | h
    · left; linarith only [h,hw]
    · right; linarith only [h,hw]
  · exact Or.inl (capSlot_before_xy s p.val (t.band q.val.1,t.slot q.val.1 q.val.2))
  · right
    change dummyX s q.val.val+2*routeWidth frame < privateCenter s p.val-9/4
    linarith only [dummy_left_caps s q.val.val p.val,hw]
  · exact Or.inr (capSlot_before_xy s q.val (t.band p.val.1,t.slot p.val.1 p.val.2))
  · have hpair : (t.band p.val.1,t.slot p.val.1 p.val.2) ≠
        (t.band q.val.1,t.slot q.val.1 q.val.2) := by
      intro h
      have h' : p = q := Subtype.ext (bandSlot_injective t.band t.slot h)
      cases h'
      exact hne rfl
    exact xyBusX_distinct_gap (GlueGeom.globalSupportMin frame) hpair
  · exact Or.inr (dummyX_before_xy s q.val.val (t.band p.val.1,t.slot p.val.1 p.val.2))
  · left
    change dummyX s p.val.val+2*routeWidth frame < privateCenter s q.val-9/4
    linarith only [dummy_left_caps s p.val.val q.val,hw]
  · exact Or.inl (dummyX_before_xy s p.val.val (t.band q.val.1,t.slot q.val.1 q.val.2))
  · have hpq : p.val.val ≠ q.val.val := by
      intro h
      have h' : p = q := Subtype.ext (Subtype.ext h)
      cases h'
      exact hne rfl
    change dummyX s p.val.val+2*routeWidth frame < dummyX s q.val.val ∨
      dummyX s q.val.val+2*routeWidth frame < dummyX s p.val.val
    rcases dummyX_gap s hpq with h | h
    · left; linarith only [h,hw]
    · right; linarith only [h,hw]

theorem xTerm_slot_injective (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) :
    Function.Injective (fun e : XTerm s => (xTermCoordinates s t e).x) := by
  intro e f h
  by_contra hne
  rcases xTerm_slot_gap s t hne with hg | hg <;> linarith only [h,routeWidth_pos frame,hg]

theorem shifted_slots_gap {a b x y w : ℝ} (hsep : a+5 < b ∨ b+5 < a) (hw : w ≤ 1/200)
    (hx : a-9/4 ≤ x ∧ x ≤ a) (hy : b-9/4 ≤ y ∧ y ≤ b) :
    x+2*w < y ∨ y+2*w < x := by
  rcases hsep with h | h
  · left; linarith only [h,hw,hx.1,hx.2,hy.1,hy.2]
  · right; linarith only [h,hw,hx.1,hx.2,hy.1,hy.2]

theorem yCap_slot_bounds (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    (p : CapTerminal frame .y) :
    privateCenter s p.val-9/4 ≤ (yTermCoordinates s t (.inl p)).x ∧
      (yTermCoordinates s t (.inl p)).x ≤ privateCenter s p.val := by
  classical
  by_cases h : s.distinguishedRootHost p.val.2 p.val.1 <;>
    simp [yTermCoordinates,finiteCapCoordinates,h] <;> linarith

theorem yTerm_slot_gap (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    {p q : YTerm frame} (hne : p ≠ q) :
    (yTermCoordinates s t p).x+2*routeWidth frame < (yTermCoordinates s t q).x ∨
      (yTermCoordinates s t q).x+2*routeWidth frame < (yTermCoordinates s t p).x := by
  classical
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have hpq : p.val ≠ q.val := fun h => hne (congrArg Sum.inl (Subtype.ext h))
      exact shifted_slots_gap (privateCenter_gap s hpq) (routeWidth_lt frame).le
        (yCap_slot_bounds s t p) (yCap_slot_bounds s t q)
    | inr q =>
      left
      have hc := (yCap_slot_bounds s t p).2
      have hf := privateCenter_far s p.val
      have hb := (xyBusX_bounds (GlueGeom.globalSupportMin frame)
        (t.band q.val,(⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)))).1
      have hw := routeWidth_lt frame
      change (yTermCoordinates s t (.inl p)).x+2*routeWidth frame <
        xyBusX (GlueGeom.globalSupportMin frame) (t.band q.val,⟨0,Fintype.card_pos⟩)
      linarith only [hc,hf,hb,hw]
  | inr p =>
    cases q with
    | inl q =>
      right
      have hc := (yCap_slot_bounds s t q).2
      have hf := privateCenter_far s q.val
      have hb := (xyBusX_bounds (GlueGeom.globalSupportMin frame)
        (t.band p.val,(⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)))).1
      have hw := routeWidth_lt frame
      change (yTermCoordinates s t (.inl q)).x+2*routeWidth frame <
        xyBusX (GlueGeom.globalSupportMin frame) (t.band p.val,⟨0,Fintype.card_pos⟩)
      linarith only [hc,hf,hb,hw]
    | inr q =>
      have hcode : (t.band p.val,(⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V))) ≠
          (t.band q.val,(⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V))) := by
        intro he
        apply hne
        apply congrArg Sum.inr
        apply Subtype.ext
        exact t.band.injective (congrArg Prod.fst he)
      simpa only [yTermCoordinates,routeWidth] using
        xyBusX_distinct_gap (GlueGeom.globalSupportMin frame) hcode

theorem yTerm_slot_injective (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) :
    Function.Injective (fun e : YTerm frame => (yTermCoordinates s t e).x) := by
  intro e f h
  by_contra hn
  rcases yTerm_slot_gap s t hn with hg | hg <;> linarith only [h,routeWidth_pos frame,hg]

def xSlots (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) :
    SortedSlots (XTerm s) (fun e => (xTermCoordinates s t e).x) := by
  classical
  exact sortSlots _ (xTerm_slot_injective s t)

def ySlots (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) :
    SortedSlots (YTerm frame) (fun e => (yTermCoordinates s t e).x) := by
  classical
  exact sortSlots _ (yTerm_slot_injective s t)

/-! The upward core is an actual cycle host. In particular it cannot take the
bridge/left-gate branch of the real menu. -/

open GlueGeom GlueGeom.GlobalLayout BlockGeom BlockGeom.Caps

theorem distinguishedRootHost_routing_facts (s : GlobalLayout frame)
    {r z : V} (h : s.distinguishedRootHost r z) :
    r ∈ s.orderData.roots.selected ∧ z ∉ s.orderData.roots.selected ∧
      frame.graph.Adj z r ∧ ¬ frame.graph.IsBridge s(z,r) := by
  classical
  obtain ⟨B,hr,hz⟩ := h
  have hrB : r ∈ B.val := by simpa only [hr] using s.orderData.roots.root_mem B
  have hzB : z ∈ B.val := by simpa only [hz] using s.orderData.roots.host_mem B
  have hrS : r ∈ s.orderData.roots.selected := by
    have hroot := (s.orderData.roots.exact_one B _ (s.orderData.roots.root_mem B)).mpr rfl
    simpa only [hr] using hroot
  have hzS : z ∉ s.orderData.roots.selected := by
    simpa only [hz] using RootSelection.host_not_selected frame.graph s.orderData.roots B
  have hzr : frame.graph.Adj z r := by simpa only [hr,hz] using (s.orderData.roots.edge B).symm
  refine ⟨hrS,hzS,hzr,?_⟩
  intro hb
  obtain ⟨p,hp,he⟩ := exists_cycle_of_adj_in_twoConnected frame.graph
    B.property.1.1 B.property.2 hzB hrB hzr
  exact (SimpleGraph.isBridge_iff_adj_and_forall_cycle_notMem.mp hb).2 p hp he

theorem capChoice_distinguishedRootHostY (s : GlobalLayout frame)
    {r z : V} (h : s.distinguishedRootHost r z) (hrY : (frame.rectangle r).normal = .y) :
    s.capChoice z r = some (.rootY ⟨s.yPort z r,true⟩) := by
  classical
  obtain ⟨hrS,hzS,hzr,hnb⟩ := distinguishedRootHost_routing_facts s h
  simp [capChoice,hzr,hzS,hnb,hrY,hrS,h]

theorem capHostReferenceGate_distinguishedRootHostY (s : GlobalLayout frame)
    {r z : V} (h : s.distinguishedRootHost r z) (hrY : (frame.rectangle r).normal = .y)
    {p : CapPort (s.capData z)} (hp : s.capChoice z r = some p) :
    s.capHostReferenceGate z p = rootHostGate (s.yPort z r).xi (frame.rectangle z).support := by
  have hp' : p = .rootY ⟨s.yPort z r,true⟩ :=
    Option.some.inj (hp.symm.trans (capChoice_distinguishedRootHostY s h hrY))
  rw [hp']
  rfl

theorem capHostReferenceGate_normalX (s : GlobalLayout frame) {z v : V}
    (hv : (frame.rectangle v).normal = .x) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) :
    s.capHostReferenceGate z p = if z ∈ s.orderData.roots.selected then
      rootHostGate (s.xPort z v).eta (frame.rectangle z).support else
      ordinaryHostGate .xBeforeZ (s.xPort z v).eta (frame.rectangle z).support := by
  classical
  have he : frame.graph.Adj z v := by
    by_contra hn
    simp [capChoice,hn] at hp
  by_cases hzS : z ∈ s.orderData.roots.selected
  <;> by_cases hb : frame.graph.IsBridge s(z,v)
  <;> by_cases ho : s.orderData.order.idxOf v < s.orderData.order.idxOf z
  <;> simp [capChoice,he,hzS,hb,hv,ho] at hp
  <;> subst p
  <;> simp [capHostReferenceGate,hzS,ordinaryHostGate]

theorem capHostReferenceGate_normalY (s : GlobalLayout frame) {z v : V}
    (hv : (frame.rectangle v).normal = .y) {p : CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) :
    s.capHostReferenceGate z p =
      if z ∈ s.orderData.roots.selected ∨
          (v ∈ s.orderData.roots.selected ∧ ¬ frame.graph.IsBridge s(z,v)) then
        rootHostGate (s.yPort z v).xi (frame.rectangle z).support else
        ordinaryHostGate .yBeforeZ (s.yPort z v).xi (frame.rectangle z).support := by
  classical
  have he : frame.graph.Adj z v := by
    by_contra hn
    simp [capChoice,hn] at hp
  by_cases hzS : z ∈ s.orderData.roots.selected
  <;> by_cases hvS : v ∈ s.orderData.roots.selected
  <;> by_cases hb : frame.graph.IsBridge s(z,v)
  <;> by_cases ho : s.orderData.order.idxOf v < s.orderData.order.idxOf z
  <;> simp [capChoice,he,hzS,hvS,hb,hv,ho] at hp
  <;> subst p
  <;> simp [capHostReferenceGate,hzS,hvS,hb,ordinaryHostGate]

/-! Numeric checks on actual terminals, before reindexing by `SortedSlots`. -/

def RawTerminal.lead (a : RawTerminal) (w Y : ℝ) : Set RoutePoint :=
  Routing.rect (a.x-w) (a.x+w) Y (a.v+w) ∪
    Routing.rect (a.x-w) a.u (a.v-w) (a.v+w)

def RawTerminal.obstacle (a : RawTerminal) (w : ℝ) : Set RoutePoint :=
  {p | (a.isB ∧ a.x-a.r ≤ p.1 ∧ p.1 ≤ a.x+a.r ∧ a.v+w ≤ p.2 ∧
      (a.finite → p.2 ≤ a.v+w+a.len)) ∨
    (¬ a.isB ∧ a.u ≤ p.1 ∧ (a.finite → p.1 ≤ a.u+a.len) ∧
      a.v-a.r ≤ p.2 ∧ p.2 ≤ a.v+a.r)}

def RawTerminal.ObstacleTest (a b : RawTerminal) (w : ℝ) : Prop :=
  (b.isB → a.u < b.x-b.r ∨ b.x+b.r < a.x-w ∨ a.v < b.v ∨
    (b.finite ∧ b.v+w+b.len < a.v-w ∧ a.x+w < b.x-b.r)) ∧
  (¬ b.isB → (a.x+w < b.u ∨ a.v+w < b.v-b.r ∨ (b.finite ∧ b.u+b.len < a.x-w)) ∧
    (a.u < b.u ∨ a.v+w < b.v-b.r ∨ b.v+b.r < a.v-w ∨
      (b.finite ∧ b.u+b.len < a.x-w)))

structure RawTerminal.XBounds (a : RawTerminal) (w lo hi : ℝ) : Prop where
  slot_lower : lo ≤ a.x-w
  gate_upper : a.u ≤ hi
  bottom : a.isB → lo ≤ a.x-a.r ∧ a.x+a.r ≤ hi
  side : ¬ a.isB → a.finite ∧ a.u+a.len ≤ hi

theorem RawTerminal.x_bounds {a : RawTerminal} {w Y lo hi : ℝ}
    (hw : 0 ≤ w) (hu : a.x+w ≤ a.u) (hb : a.XBounds w lo hi)
    {p : RoutePoint} (hp : p ∈ a.lead w Y ∪ a.obstacle w) : lo ≤ p.1 ∧ p.1 ≤ hi := by
  rcases hp with hp | hp
  · rcases hp with hp | hp
    · rw [Routing.mem_rect] at hp
      exact ⟨hb.slot_lower.trans hp.1,hp.2.1.trans (hu.trans hb.gate_upper)⟩
    · rw [Routing.mem_rect] at hp
      exact ⟨hb.slot_lower.trans hp.1,hp.2.1.trans hb.gate_upper⟩
  · rcases hp with ⟨hB,hxl,hxu,_,_⟩ | ⟨hA,hxl,hxu,_,_⟩
    · exact ⟨(hb.bottom hB).1.trans hxl,hxu.trans (hb.bottom hB).2⟩
    · refine ⟨?_,(hxu (hb.side hA).1).trans (hb.side hA).2⟩
      linarith only [hb.slot_lower,hw,hu,hxl]

theorem disjoint_of_fst_gap {S T : Set RoutePoint} {a b : ℝ}
    (hS : ∀ p ∈ S, p.1 ≤ a) (hT : ∀ p ∈ T, b ≤ p.1) (hgap : a < b) : Disjoint S T := by
  rw [Set.disjoint_left]
  intro p hp hq
  linarith only [hS p hp,hT p hq,hgap]

theorem RawTerminal.left_x_lower {a : RawTerminal} {w Y : ℝ}
    (ha : ¬ a.isB) (hw : 0 ≤ w) (hu : a.x+w ≤ a.u)
    {p : RoutePoint} (hp : p ∈ a.lead w Y ∪ a.obstacle w) : a.x-w ≤ p.1 := by
  rcases hp with (hp | hp) | hp
  · exact (Routing.mem_rect.mp hp).1
  · exact (Routing.mem_rect.mp hp).1
  · rcases hp with ⟨hB,_,_,_,_⟩ | ⟨_,hx,_,_,_⟩
    · exact (ha hB).elim
    · linarith only [hw,hu,hx]

theorem RawTerminal.left_y_bounds {a : RawTerminal} {w : ℝ} (ha : ¬ a.isB)
    {p : RoutePoint} (hp : p ∈ a.obstacle w) : a.v-a.r ≤ p.2 ∧ p.2 ≤ a.v+a.r := by
  rcases hp with ⟨hB,_,_,_,_⟩ | ⟨_,_,_,hlo,hhi⟩
  · exact (ha hB).elim
  · exact ⟨hlo,hhi⟩

theorem RawTerminal.left_pair_numeric {a b : RawTerminal} {w : ℝ}
    (ha : ¬ a.isB) (hb : ¬ b.isB) (hw : 0 ≤ w)
    (hslots : a.x+2*w < b.x) (hub : b.x+w ≤ b.u)
    (hra : w ≤ a.r) (hrb : w ≤ b.r) (hheight : b.v+b.r < a.v-a.r) :
    (a.u < b.x-w ∨ b.v+2*w < a.v) ∧ a.ObstacleTest b w ∧ b.ObstacleTest a w ∧
      Disjoint (a.obstacle w) (b.obstacle w) := by
  have hcol : a.x+w < b.u := by linarith only [hw,hslots,hub]
  have hbelow : b.v+w < a.v-a.r := by linarith only [hheight,hrb]
  have habove : b.v+b.r < a.v-w := by linarith only [hheight,hra]
  have hcross : b.v+2*w < a.v := by linarith only [hheight,hra,hrb]
  refine ⟨Or.inr hcross,?_,?_,?_⟩
  · exact ⟨fun h => (hb h).elim,fun _ => ⟨Or.inl hcol,Or.inr (Or.inr (Or.inl habove))⟩⟩
  · exact ⟨fun h => (ha h).elim,fun _ => ⟨Or.inr (Or.inl hbelow),Or.inr (Or.inl hbelow)⟩⟩
  · rw [Set.disjoint_left]
    intro p hpa hpb
    have hpa' := RawTerminal.left_y_bounds ha hpa
    have hpb' := RawTerminal.left_y_bounds hb hpb
    linarith only [hheight,hpa'.1,hpb'.2]

theorem RawTerminal.tests_of_x_bands {a b : RawTerminal} {w La Ra Lb Rb : ℝ}
    (hw : 0 ≤ w) (hua : a.x+w ≤ a.u) (hub : b.x+w ≤ b.u)
    (ha : a.XBounds w La Ra) (hb : b.XBounds w Lb Rb) (hgap : Ra < Lb) :
    a.ObstacleTest b w ∧ b.ObstacleTest a w := by
  have hLb : Lb ≤ b.u := by linarith only [hw,hub,hb.slot_lower]
  have huab : a.u < b.u := by linarith only [ha.gate_upper,hgap,hLb]
  have hcol : a.x+w < b.u := lt_of_le_of_lt hua huab
  have hright : Ra < b.x-w := lt_of_lt_of_le hgap hb.slot_lower
  constructor
  · refine ⟨?_,fun _ => ⟨Or.inl hcol,Or.inl huab⟩⟩
    intro hB
    left
    linarith only [ha.gate_upper,hgap,(hb.bottom hB).1]
  · refine ⟨?_,?_⟩
    · intro hB
      exact Or.inr (Or.inl (lt_of_le_of_lt (ha.bottom hB).2 hright))
    · intro hA
      have hf := (ha.side hA).1
      have hend : a.u+a.len < b.x-w := lt_of_le_of_lt (ha.side hA).2 hright
      exact ⟨Or.inr (Or.inr ⟨hf,hend⟩),Or.inr (Or.inr (Or.inr ⟨hf,hend⟩))⟩

theorem RawTerminal.tests_band_before_left {a b : RawTerminal} {w La Ra : ℝ}
    (hw : 0 ≤ w) (hua : a.x+w ≤ a.u) (hub : b.x+w ≤ b.u)
    (ha : a.XBounds w La Ra) (hb : ¬ b.isB) (hgap : Ra < b.x-w) :
    a.ObstacleTest b w ∧ b.ObstacleTest a w := by
  have huab : a.u < b.u := by linarith only [hw,ha.gate_upper,hgap,hub]
  have hcol := lt_of_le_of_lt hua huab
  constructor
  · exact ⟨fun h => (hb h).elim,fun _ => ⟨Or.inl hcol,Or.inl huab⟩⟩
  · refine ⟨?_,?_⟩
    · intro hB
      exact Or.inr (Or.inl (lt_of_le_of_lt (ha.bottom hB).2 hgap))
    · intro hA
      have hf := (ha.side hA).1
      have hend : a.u+a.len < b.x-w := lt_of_le_of_lt (ha.side hA).2 hgap
      exact ⟨Or.inr (Or.inr ⟨hf,hend⟩),Or.inr (Or.inr (Or.inr ⟨hf,hend⟩))⟩

structure RawElementary (w Y : ℝ) (d : RawTerminal) : Prop where
  vertical : Y < d.v-w
  side_vertical : ¬ d.isB → Y < d.v-d.r
  horizontal : d.x+w ≤ d.u
  bottom_gate : d.isB → d.u = d.x+w
  left_gate : ¬ d.isB → d.x+w < d.u

theorem rawElementary_of_left (w Y : ℝ) (d : RawTerminal) (hA : ¬ d.isB)
    (hv : Y < d.v-w) (hvr : Y < d.v-d.r) (hu : d.x+w < d.u) : RawElementary w Y d where
  vertical := hv
  side_vertical := fun _ => hvr
  horizontal := hu.le
  bottom_gate := fun hB => (hA hB).elim
  left_gate := fun _ => hu

theorem rawElementary_of_bottom (w Y : ℝ) (d : RawTerminal) (hB : d.isB)
    (hv : Y < d.v-w) (hu : d.u = d.x+w) : RawElementary w Y d where
  vertical := hv
  side_vertical := fun hA => (hA hB).elim
  horizontal := le_of_eq hu.symm
  bottom_gate := fun _ => hu
  left_gate := fun hA => (hA hB).elim

theorem finiteCap_elementary (a c Y w : ℝ) (hw : w ≤ (1/200 : ℝ)) (hY : Y+3 < c) :
    RawElementary w Y (finiteCapCoordinates a c) := by
  refine rawElementary_of_left w Y (finiteCapCoordinates a c)
    (by simp [finiteCapCoordinates]) ?_ ?_ ?_ <;>
    dsimp [finiteCapCoordinates] <;> linarith only [hw,hY]

theorem routeBusY_below_support (v : V) : routeBusY frame+10 < (frame.rectangle v).support := by
  have hm := GlueGeom.globalSupportMin_le frame v
  have hs : 0 ≤ ((Fintype.card V : ℝ)+1)^2 := sq_nonneg _
  dsimp [routeBusY]
  linarith only [hm,hs]

theorem routeBusY_below_band (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) (y : V) :
    routeBusY frame+10*(Fintype.card V : ℝ)+12 < (t.bandData y).B := by
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hj : (0 : ℝ) ≤ ((t.band y).val : ℝ) := Nat.cast_nonneg _
  have hp : 0 ≤ ((Fintype.card V : ℝ)+1)*((t.band y).val : ℝ) := mul_nonneg (by linarith) hj
  dsimp [routeBusY,GlueGeom.XYLayout.bandData,BlockGeom.xyBandBase]
  nlinarith only [hp,hn,sq_nonneg (Fintype.card V : ℝ)]

theorem routeBusY_below_xyHeight (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s)
    (y x : V) : routeBusY frame+3 <
      xyBusHeight (GlueGeom.globalSupportMin frame) (t.band y,t.slot y x) := by
  have hb := routeBusY_below_band s t y
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hi : (0 : ℝ) ≤ ((t.slot y x).val : ℝ) := Nat.cast_nonneg _
  have he : xyBusHeight (GlueGeom.globalSupportMin frame) (t.band y,t.slot y x) =
      (t.bandData y).B+10*(((t.slot y x).val : ℝ)+1) := rfl
  rw [he]
  linarith only [hb,hn,hi]

theorem xTerm_elementary (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) (e : XTerm s) :
    RawElementary (routeWidth frame) (routeBusY frame) (xTermCoordinates s t e) := by
  classical
  have hw := routeWidth_lt frame
  rcases e with (p | p) | p
  · exact finiteCap_elementary _ _ _ _ hw.le (by
      have h := routeBusY_below_support (frame := frame) p.val.1
      linarith only [h])
  · have hh := routeBusY_below_xyHeight s t p.val.1 p.val.2
    have hx := (xyBusX_bounds (GlueGeom.globalSupportMin frame)
      (t.band p.val.1,t.slot p.val.1 p.val.2)).2
    have hm := GlueGeom.globalSupportMin_le frame p.val.1
    refine rawElementary_of_left (routeWidth frame) (routeBusY frame)
      (xTermCoordinates s t (.inl (.inr p))) (by simp [xTermCoordinates]) ?_ ?_ ?_ <;>
      dsimp [xTermCoordinates] <;> linarith only [hw,hh,hx,hm]
  · refine rawElementary_of_bottom (routeWidth frame) (routeBusY frame)
      (xTermCoordinates s t (.inr p)) (by simp [xTermCoordinates]) ?_ rfl
    dsimp [xTermCoordinates]
    linarith only [hw]

theorem yTerm_elementary (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) (e : YTerm frame) :
    RawElementary (routeWidth frame) (routeBusY frame) (yTermCoordinates s t e) := by
  classical
  have hw := routeWidth_lt frame
  cases e with
  | inl p =>
    have hs := routeBusY_below_support (frame := frame) p.val.1
    by_cases hd : s.distinguishedRootHost p.val.2 p.val.1
    · refine rawElementary_of_bottom (routeWidth frame) (routeBusY frame)
        (yTermCoordinates s t (.inl p)) (by simp [yTermCoordinates,hd]) ?_ ?_
      · simp only [yTermCoordinates,if_pos hd]
        linarith only [hs,hw]
      · simp [yTermCoordinates,hd]
    · simpa only [yTermCoordinates,if_neg hd] using
        finiteCap_elementary (privateCenter s p.val) (frame.rectangle p.val.1).support
          (routeBusY frame) (routeWidth frame) hw.le (by linarith only [hs])
  | inr y =>
    have hb := routeBusY_below_band s t y.val
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hx := (xyBusX_bounds (GlueGeom.globalSupportMin frame)
      (t.band y.val,(⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)))).2
    refine rawElementary_of_left (routeWidth frame) (routeBusY frame)
      (yTermCoordinates s t (.inr y)) (by simp [yTermCoordinates]) ?_ ?_ ?_
    · change routeBusY frame < (t.bandData y.val).B+8-routeWidth frame
      linarith only [hb,hn,hw]
    · change routeBusY frame < (t.bandData y.val).B+8-(10*(Fintype.card V : ℝ)+2)
      linarith only [hb]
    · change xyBusX (GlueGeom.globalSupportMin frame) (t.band y.val,⟨0,Fintype.card_pos⟩)+
        routeWidth frame < GlueGeom.globalCut frame-11/10
      dsimp only [GlueGeom.globalCut]
      linarith only [hx,hw]

theorem xTerm_boxes (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) (e : XTerm s)
    (hne : ¬ (xTermCoordinates s t e).core) :
    (xTermCoordinates s t e).finite ∧ routeWidth frame ≤ (xTermCoordinates s t e).r ∧
      0 ≤ (xTermCoordinates s t e).len ∧ ∃ g : XTerm s,
        (xTermCoordinates s t g).core ∧ xTermLabel s g = xTermLabel s e := by
  have hw := routeWidth_lt frame
  rcases e with (p | p) | p
  · refine ⟨True.intro,?_,?_,xTerm_has_core_ancestor s t (.inl (.inl p))⟩
    · change routeWidth frame ≤ 2; linarith only [hw]
    · change (0 : ℝ) ≤ 4; norm_num
  · refine ⟨hne,?_,?_,xTerm_has_core_ancestor s t (.inl (.inr p))⟩
    · change routeWidth frame ≤ 2; linarith only [hw]
    · change (0 : ℝ) ≤ 4; norm_num
  · exact (hne True.intro).elim

theorem yTerm_boxes (s : GlueGeom.GlobalLayout frame) (t : GlueGeom.XYLayout s) (e : YTerm frame)
    (hne : ¬ (yTermCoordinates s t e).core) :
    (yTermCoordinates s t e).finite ∧ routeWidth frame ≤ (yTermCoordinates s t e).r ∧
      0 ≤ (yTermCoordinates s t e).len ∧ ∃ g : YTerm frame,
        (yTermCoordinates s t g).core ∧ yTermLabel g = yTermLabel e := by
  classical
  have hw : routeWidth frame ≤ 2 := by linarith only [routeWidth_lt frame]
  cases e with
  | inl p =>
    by_cases hd : s.distinguishedRootHost p.val.2 p.val.1
    · exact (hne (by simp [yTermCoordinates,hd])).elim
    · refine ⟨?_,?_,?_,yTerm_has_core_ancestor s t (.inl p)⟩
      · simp [yTermCoordinates,hd,finiteCapCoordinates]
      · simpa [yTermCoordinates,hd,finiteCapCoordinates] using hw
      · simp [yTermCoordinates,hd,finiteCapCoordinates]
  | inr y => exact (hne (by simp [yTermCoordinates])).elim

structure RawPair (w : ℝ) (a b : RawTerminal) : Prop where
  test : a.ObstacleTest b w
  reverse_test : b.ObstacleTest a w
  disjoint : Disjoint (a.obstacle w) (b.obstacle w)
  crossing : a.x < b.x → a.u < b.x-w ∨ b.v+2*w < a.v
  reverse_crossing : b.x < a.x → b.u < a.x-w ∨ a.v+2*w < b.v

theorem RawPair.symm {w : ℝ} {a b : RawTerminal} (h : RawPair w a b) : RawPair w b a :=
  ⟨h.reverse_test,h.test,h.disjoint.symm,h.reverse_crossing,h.crossing⟩

theorem rawPair_of_x_bands {a b : RawTerminal} {w La Ra Lb Rb : ℝ}
    (hw : 0 ≤ w) (hua : a.x+w ≤ a.u) (hub : b.x+w ≤ b.u)
    (ha : a.XBounds w La Ra) (hb : b.XBounds w Lb Rb) (hgap : Ra < Lb) : RawPair w a b := by
  have ht := RawTerminal.tests_of_x_bands hw hua hub ha hb hgap
  have hcross : a.u < b.x-w := lt_of_le_of_lt ha.gate_upper (hgap.trans_le hb.slot_lower)
  refine ⟨ht.1,ht.2,?_,fun _ => Or.inl hcross,?_⟩
  · apply disjoint_of_fst_gap (a := Ra) (b := Lb)
    · intro p hp
      exact (RawTerminal.x_bounds (Y := 0) hw hua ha (Or.inr hp)).2
    · intro p hp
      exact (RawTerminal.x_bounds (Y := 0) hw hub hb (Or.inr hp)).1
    · exact hgap
  · intro h
    exfalso
    linarith only [h,hcross,hw,hua]

theorem rawPair_band_before_left {a b : RawTerminal} {w La Ra : ℝ}
    (hw : 0 ≤ w) (hua : a.x+w ≤ a.u) (hub : b.x+w ≤ b.u)
    (ha : a.XBounds w La Ra) (hb : ¬ b.isB) (hgap : Ra < b.x-w) : RawPair w a b := by
  have ht := RawTerminal.tests_band_before_left hw hua hub ha hb hgap
  have hcross : a.u < b.x-w := ha.gate_upper.trans_lt hgap
  refine ⟨ht.1,ht.2,?_,fun _ => Or.inl hcross,?_⟩
  · apply disjoint_of_fst_gap (a := Ra) (b := b.x-w)
    · intro p hp
      exact (RawTerminal.x_bounds (Y := 0) hw hua ha (Or.inr hp)).2
    · intro p hp
      exact RawTerminal.left_x_lower (Y := 0) hb hw hub (Or.inr hp)
    · exact hgap
  · intro h
    exfalso
    linarith only [h,hcross,hw,hua]

theorem rawPair_of_left_heights {a b : RawTerminal} {w : ℝ}
    (ha : ¬ a.isB) (hb : ¬ b.isB) (hw : 0 ≤ w) (hslots : a.x+2*w < b.x)
    (hub : b.x+w ≤ b.u) (hra : w ≤ a.r) (hrb : w ≤ b.r)
    (hheight : b.v+b.r < a.v-a.r) : RawPair w a b := by
  obtain ⟨hc,ht,hr,hd⟩ := RawTerminal.left_pair_numeric ha hb hw hslots hub hra hrb hheight
  refine ⟨ht,hr,hd,fun _ => hc,?_⟩
  intro h
  exfalso
  linarith only [h,hw,hslots]

theorem finiteCap_xBounds (a c w : ℝ) (hw : 0 ≤ w) :
    (finiteCapCoordinates a c).XBounds w (a-9/4-w) (a+2) := by
  constructor
  · exact le_rfl
  · dsimp [finiteCapCoordinates]; linarith
  · exact False.elim
  · intro _
    exact ⟨True.intro,by dsimp [finiteCapCoordinates]; linarith⟩

theorem xCap_xBounds (s : GlobalLayout frame) (t : XYLayout s) (p : CapTerminal frame .x) :
    (xTermCoordinates s t (.inl (.inl p))).XBounds (routeWidth frame)
      (privateCenter s p.val-9/4-routeWidth frame) (privateCenter s p.val+2) :=
  finiteCap_xBounds _ _ _ (routeWidth_pos frame).le

theorem yCap_xBounds (s : GlobalLayout frame) (t : XYLayout s) (p : CapTerminal frame .y) :
    (yTermCoordinates s t (.inl p)).XBounds (routeWidth frame)
      (privateCenter s p.val-9/4-routeWidth frame) (privateCenter s p.val+2) := by
  classical
  by_cases hd : s.distinguishedRootHost p.val.2 p.val.1
  · simp only [yTermCoordinates,if_pos hd]
    constructor
    · dsimp; linarith
    · dsimp; linarith only [routeWidth_lt frame]
    · intro _
      constructor <;> dsimp <;> linarith only [routeWidth_pos frame]
    · intro hn; exact (hn True.intro).elim
  · simpa only [yTermCoordinates,if_neg hd] using
      finiteCap_xBounds (privateCenter s p.val) (frame.rectangle p.val.1).support
        (routeWidth frame) (routeWidth_pos frame).le

theorem xDummy_xBounds (s : GlobalLayout frame) (t : XYLayout s) (p : XDummy s) :
    (xTermCoordinates s t (.inr p)).XBounds (routeWidth frame)
      (dummyX s p.val.val-2) (dummyX s p.val.val+2) := by
  constructor
  · dsimp [xTermCoordinates]; linarith only [routeWidth_lt frame]
  · dsimp [xTermCoordinates]; linarith only [routeWidth_lt frame]
  · intro _; exact ⟨le_rfl,le_rfl⟩
  · intro hn; exact (hn True.intro).elim

theorem xyBusX_same_slot_band_reverse {N : ℕ} (m : ℝ) (z : Fin N) {p q : Fin N}
    (hx : xyBusX m (p,z) < xyBusX m (q,z)) : q < p := by
  rcases lt_trichotomy q p with hqp | heq | hpq
  · exact hqp
  · subst q; exact False.elim (lt_irrefl _ hx)
  · exfalso
    have hc : xyBusCode (p,z) < xyBusCode (q,z) := xyBusCode_lt_of_band_lt hpq
    have hg := xyBusX_gap m hc
    linarith only [hx,hg,xyBusWidth_pos N]

theorem macroBand_radius_gap {N : ℕ} (m : ℝ) {p q : Fin N} (hqp : q < p) :
    (BlockGeom.xyBandBase m N N q+8)+(10*(N : ℝ)+2) <
      (BlockGeom.xyBandBase m N N p+8)-(10*(N : ℝ)+2) := by
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hstep : (q.val : ℝ)+1 ≤ (p.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hqp
  have hdiff : (1 : ℝ) ≤ (p.val : ℝ)-(q.val : ℝ) := by linarith only [hstep]
  have hprod : (N : ℝ)+1 ≤ ((N : ℝ)+1)*((p.val : ℝ)-(q.val : ℝ)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiff
      (show (0 : ℝ) ≤ (N : ℝ)+1 by positivity)
  dsimp [BlockGeom.xyBandBase]
  nlinarith only [hprod,hn]

theorem yMacro_height_reverse (s : GlobalLayout frame) (t : XYLayout s) {p q : YLabel frame}
    (hx : (yTermCoordinates s t (.inr p)).x < (yTermCoordinates s t (.inr q)).x) :
    (yTermCoordinates s t (.inr q)).v+(yTermCoordinates s t (.inr q)).r <
      (yTermCoordinates s t (.inr p)).v-(yTermCoordinates s t (.inr p)).r := by
  have hband : t.band q.val < t.band p.val := xyBusX_same_slot_band_reverse
    (GlueGeom.globalSupportMin frame) (⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)) hx
  simpa only [yTermCoordinates,GlueGeom.XYLayout.bandData] using
    (macroBand_radius_gap (GlueGeom.globalSupportMin frame) hband)

theorem xXY_height_reverse (s : GlobalLayout frame) (t : XYLayout s) {p q : XYTerminal frame}
    (hx : (xTermCoordinates s t (.inl (.inr p))).x < (xTermCoordinates s t (.inl (.inr q))).x) :
    (xTermCoordinates s t (.inl (.inr q))).v+(xTermCoordinates s t (.inl (.inr q))).r <
      (xTermCoordinates s t (.inl (.inr p))).v-(xTermCoordinates s t (.inl (.inr p))).r := by
  have hg := xyBusX_lt_height_reverse (GlueGeom.globalSupportMin frame) hx
  change xyBusHeight (GlueGeom.globalSupportMin frame) (t.band q.val.1,t.slot q.val.1 q.val.2)+2 <
    xyBusHeight (GlueGeom.globalSupportMin frame) (t.band p.val.1,t.slot p.val.1 p.val.2)-2
  linarith only [hg]

theorem rawPair_private (s : GlobalLayout frame) {p q : V × V} (hne : p ≠ q)
    {a b : RawTerminal} (hua : a.x+routeWidth frame ≤ a.u) (hub : b.x+routeWidth frame ≤ b.u)
    (ha : a.XBounds (routeWidth frame) (privateCenter s p-9/4-routeWidth frame) (privateCenter s p+2))
    (hb : b.XBounds (routeWidth frame) (privateCenter s q-9/4-routeWidth frame) (privateCenter s q+2)) :
    RawPair (routeWidth frame) a b := by
  rcases privateCenter_gap s hne with h | h
  · exact rawPair_of_x_bands (routeWidth_pos frame).le hua hub ha hb
      (by linarith only [h,routeWidth_lt frame])
  · exact (rawPair_of_x_bands (routeWidth_pos frame).le hub hua hb ha
      (by linarith only [h,routeWidth_lt frame])).symm

theorem rawPair_private_before_bus (s : GlobalLayout frame) (p : V × V) {a b : RawTerminal}
    (hua : a.x+routeWidth frame ≤ a.u) (hub : b.x+routeWidth frame ≤ b.u)
    (ha : a.XBounds (routeWidth frame) (privateCenter s p-9/4-routeWidth frame) (privateCenter s p+2))
    (hb : ¬ b.isB) (hbus : globalSupportMin frame-20 < b.x) : RawPair (routeWidth frame) a b := by
  exact rawPair_band_before_left (routeWidth_pos frame).le hua hub ha hb
    (by linarith only [privateCenter_far s p,hbus,routeWidth_lt frame])

theorem rawPair_dummy_before_cap (s : GlobalLayout frame) (t : XYLayout s)
    (d : XDummy s) (p : V × V) {b : RawTerminal} (hub : b.x+routeWidth frame ≤ b.u)
    (hb : b.XBounds (routeWidth frame) (privateCenter s p-9/4-routeWidth frame) (privateCenter s p+2)) :
    RawPair (routeWidth frame) (xTermCoordinates s t (.inr d)) b := by
  exact rawPair_of_x_bands (routeWidth_pos frame).le (xTerm_elementary s t _).horizontal hub
    (xDummy_xBounds s t d) hb (by linarith only [dummy_left_caps s d.val.val p,routeWidth_lt frame])

theorem rawPair_dummy_before_bus (s : GlobalLayout frame) (t : XYLayout s)
    (d : XDummy s) {b : RawTerminal} (hub : b.x+routeWidth frame ≤ b.u)
    (hb : ¬ b.isB) (hbus : globalSupportMin frame-20 < b.x) :
    RawPair (routeWidth frame) (xTermCoordinates s t (.inr d)) b := by
  exact rawPair_band_before_left (routeWidth_pos frame).le (xTerm_elementary s t _).horizontal hub
    (xDummy_xBounds s t d) hb (by linarith only [dummyX_far s d.val.val,hbus,routeWidth_lt frame])

theorem xTerm_pair (s : GlobalLayout frame) (t : XYLayout s) {e f : XTerm s} (hne : e ≠ f) :
    RawPair (routeWidth frame) (xTermCoordinates s t e) (xTermCoordinates s t f) := by
  classical
  have hw := (routeWidth_pos frame).le
  have hr : routeWidth frame ≤ 2 := by linarith only [routeWidth_lt frame]
  rcases e with (p | p) | p <;> rcases f with (q | q) | q
  · have hpq : p.val ≠ q.val := by
      intro h
      exact hne (congrArg (fun e => Sum.inl (Sum.inl e)) (Subtype.ext h))
    exact rawPair_private s hpq (xTerm_elementary s t _).horizontal
      (xTerm_elementary s t _).horizontal (xCap_xBounds s t p) (xCap_xBounds s t q)
  · exact rawPair_private_before_bus s p.val (xTerm_elementary s t _).horizontal
      (xTerm_elementary s t _).horizontal (xCap_xBounds s t p) (not_false)
      (xyBusX_bounds (globalSupportMin frame) (t.band q.val.1,t.slot q.val.1 q.val.2)).1
  · exact (rawPair_dummy_before_cap s t q p.val (xTerm_elementary s t _).horizontal
      (xCap_xBounds s t p)).symm
  · exact (rawPair_private_before_bus s q.val (xTerm_elementary s t _).horizontal
      (xTerm_elementary s t (.inl (.inr p))).horizontal (xCap_xBounds s t q) (not_false)
      (xyBusX_bounds (globalSupportMin frame) (t.band p.val.1,t.slot p.val.1 p.val.2)).1).symm
  · rcases xTerm_slot_gap s t hne with hg | hg
    · exact rawPair_of_left_heights not_false not_false hw hg (xTerm_elementary s t _).horizontal
        hr hr (xXY_height_reverse s t (by linarith only [hg,hw]))
    · exact (rawPair_of_left_heights not_false not_false hw hg (xTerm_elementary s t _).horizontal
        hr hr (xXY_height_reverse s t (by linarith only [hg,hw]))).symm
  · exact (rawPair_dummy_before_bus s t q (xTerm_elementary s t (.inl (.inr p))).horizontal not_false
      (xyBusX_bounds (globalSupportMin frame) (t.band p.val.1,t.slot p.val.1 p.val.2)).1).symm
  · exact rawPair_dummy_before_cap s t p q.val (xTerm_elementary s t _).horizontal (xCap_xBounds s t q)
  · exact rawPair_dummy_before_bus s t p (xTerm_elementary s t _).horizontal not_false
      (xyBusX_bounds (globalSupportMin frame) (t.band q.val.1,t.slot q.val.1 q.val.2)).1
  · have hpq : p.val.val ≠ q.val.val := by
      intro h
      exact hne (congrArg Sum.inr (Subtype.ext (Subtype.ext h)))
    rcases dummyX_gap s hpq with hg | hg
    · exact rawPair_of_x_bands hw (xTerm_elementary s t _).horizontal (xTerm_elementary s t _).horizontal
        (xDummy_xBounds s t p) (xDummy_xBounds s t q) (by linarith only [hg])
    · exact (rawPair_of_x_bands hw (xTerm_elementary s t _).horizontal (xTerm_elementary s t _).horizontal
        (xDummy_xBounds s t q) (xDummy_xBounds s t p) (by linarith only [hg])).symm

theorem yTerm_pair (s : GlobalLayout frame) (t : XYLayout s) {e f : YTerm frame} (hne : e ≠ f) :
    RawPair (routeWidth frame) (yTermCoordinates s t e) (yTermCoordinates s t f) := by
  classical
  have hw := (routeWidth_pos frame).le
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hr : routeWidth frame ≤ 10*(Fintype.card V : ℝ)+2 := by linarith only [routeWidth_lt frame,hn]
  rcases e with p | p <;> rcases f with q | q
  · have hpq : p.val ≠ q.val := fun h => hne (congrArg Sum.inl (Subtype.ext h))
    exact rawPair_private s hpq (yTerm_elementary s t _).horizontal
      (yTerm_elementary s t _).horizontal (yCap_xBounds s t p) (yCap_xBounds s t q)
  · exact rawPair_private_before_bus s p.val (yTerm_elementary s t _).horizontal
      (yTerm_elementary s t _).horizontal (yCap_xBounds s t p) not_false
      (xyBusX_bounds (globalSupportMin frame) (t.band q.val,⟨0,Fintype.card_pos⟩)).1
  · exact (rawPair_private_before_bus s q.val (yTerm_elementary s t _).horizontal
      (yTerm_elementary s t (.inr p)).horizontal (yCap_xBounds s t q) not_false
      (xyBusX_bounds (globalSupportMin frame) (t.band p.val,⟨0,Fintype.card_pos⟩)).1).symm
  · rcases yTerm_slot_gap s t hne with hg | hg
    · exact rawPair_of_left_heights not_false not_false hw hg (yTerm_elementary s t _).horizontal
        hr hr (yMacro_height_reverse s t (by linarith only [hg,hw]))
    · exact (rawPair_of_left_heights not_false not_false hw hg (yTerm_elementary s t _).horizontal
        hr hr (yMacro_height_reverse s t (by linarith only [hg,hw]))).symm

def routeLeft (frame : EndpointFrame V) : ℝ :=
  globalCapOrigin frame (Fintype.card V)-10*((Fintype.card V : ℝ)+1)-1
def routeRightX (frame : EndpointFrame V) : ℝ := globalSupportMax frame+3
def routeRightY (frame : EndpointFrame V) : ℝ := globalCut frame-1
def routeTop (frame : EndpointFrame V) : ℝ := globalSupportMax frame+3
def routeBottom (frame : EndpointFrame V) : ℝ := routeBusY frame-2

theorem routeLeft_lt_cap_slot (s : GlobalLayout frame) (p : V × V) :
    routeLeft frame < privateCenter s p-9/4-routeWidth frame := by
  have hg := globalCapOrigin_gap frame (s.depth p.1).isLt
  have hc := (globalPrivateSlot_inside frame (s.depth p.1).val (s.index p.2)).1
  change globalCapOrigin frame (s.depth p.1).val+1 < privateCenter s p at hc
  have hW := globalWidth_pos frame
  have hD := globalDelta_one_le frame
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hw := routeWidth_lt frame
  dsimp only [routeLeft]
  linarith

theorem routeLeft_lt_dummy_slot (s : GlobalLayout frame) (v : V) :
    routeLeft frame < dummyX s v-routeWidth frame := by
  have hi : ((s.index v).val : ℝ)+1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (s.index v).isLt)
  have hw := routeWidth_lt frame
  dsimp only [routeLeft,dummyX]
  linarith

theorem routeLeft_lt_bus_slot (p : Fin (Fintype.card V) × Fin (Fintype.card V)) :
    routeLeft frame < xyBusX (globalSupportMin frame) p-routeWidth frame := by
  have hb := (xyBusX_bounds (globalSupportMin frame) p).1
  have ho := globalCapOrigin_far frame (Fintype.card V)
  have hW := globalWidth_pos frame
  have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hw := routeWidth_lt frame
  dsimp only [routeLeft]
  linarith

theorem cap_right_lt_routeRightX (s : GlobalLayout frame) (p : V × V) :
    privateCenter s p+2 < routeRightX frame := by
  have hf := privateCenter_far s p
  have hm := globalSupportMin_le_max frame
  dsimp only [routeRightX]
  linarith

theorem cap_right_lt_routeRightY (s : GlobalLayout frame) (p : V × V) :
    privateCenter s p+2 < routeRightY frame := by
  have hf := privateCenter_far s p
  dsimp only [routeRightY,globalCut]
  linarith

theorem support_plus_two_lt_routeTop (v : V) : (frame.rectangle v).support+2 < routeTop frame := by
  have hm := le_globalSupportMax frame v
  dsimp only [routeTop]
  linarith

theorem routeBusY_plus_two_lt_routeTop (v : V) : routeBusY frame+2 < routeTop frame := by
  have hb := routeBusY_below_support (frame := frame) v
  have hm := le_globalSupportMax frame v
  dsimp only [routeTop]
  linarith

theorem xyBusHeight_eq_band (s : GlobalLayout frame) (t : XYLayout s) (y x : V) :
    xyBusHeight (globalSupportMin frame) (t.band y,t.slot y x) =
      (t.bandData y).B+10*(((t.slot y x).val : ℝ)+1) := rfl

theorem xy_height_plus_two_lt_routeTop (s : GlobalLayout frame) (t : XYLayout s) (y x : V) :
    xyBusHeight (globalSupportMin frame) (t.band y,t.slot y x)+2 < routeTop frame := by
  have hi : ((t.slot y x).val : ℝ)+1 ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr (t.slot y x).isLt)
  have hb := t.band_below_all_caps y y
  have hm := le_globalSupportMax frame y
  rw [xyBusHeight_eq_band s t y x]
  dsimp only [routeTop]
  linarith

theorem macro_height_lt_routeTop (s : GlobalLayout frame) (t : XYLayout s) (y : V) :
    (t.bandData y).B+8+routeWidth frame < routeTop frame := by
  have hb := t.band_below_all_caps y y
  have hm := le_globalSupportMax frame y
  have hn : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hw := routeWidth_lt frame
  dsimp only [routeTop]
  linarith

theorem xTerm_domain_numbers (s : GlobalLayout frame) (t : XYLayout s) (e : XTerm s) :
    let a := xTermCoordinates s t e
    routeLeft frame < a.x-routeWidth frame ∧ a.u < routeRightX frame ∧
      a.v+routeWidth frame < routeTop frame ∧
      (¬ a.core → a.u+a.len < routeRightX frame ∧ a.v+a.r < routeTop frame) := by
  have hw := routeWidth_lt frame
  rcases e with (p | p) | p
  · have hL := routeLeft_lt_cap_slot s p.val
    have hR := cap_right_lt_routeRightX s p.val
    have hT := support_plus_two_lt_routeTop (frame := frame) p.val.1
    dsimp only [xTermCoordinates,finiteCapCoordinates]
    refine ⟨hL,?_,?_,fun _ => ⟨?_,hT⟩⟩ <;> linarith
  · have hL := routeLeft_lt_bus_slot (frame := frame) (t.band p.val.1,t.slot p.val.1 p.val.2)
    have hM := le_globalSupportMax frame p.val.1
    have hT := xy_height_plus_two_lt_routeTop s t p.val.1 p.val.2
    dsimp only [xTermCoordinates]
    refine ⟨hL,?_,?_,fun _ => ⟨?_,hT⟩⟩
    · dsimp only [routeRightX]; linarith
    · linarith
    · dsimp only [routeRightX]; linarith
  · have hL := routeLeft_lt_dummy_slot s p.val.val
    have hF := dummyX_far s p.val.val
    have hM := globalSupportMin_le_max frame
    have hT := routeBusY_plus_two_lt_routeTop (frame := frame) p.val.val
    dsimp only [xTermCoordinates]
    refine ⟨hL,?_,?_,fun h => (h True.intro).elim⟩
    · dsimp only [routeRightX]; linarith
    · linarith

theorem yTerm_domain_numbers (s : GlobalLayout frame) (t : XYLayout s) (e : YTerm frame) :
    let a := yTermCoordinates s t e
    routeLeft frame < a.x-routeWidth frame ∧ a.u < routeRightY frame ∧
      a.v+routeWidth frame < routeTop frame ∧
      (¬ a.core → a.u+a.len < routeRightY frame ∧ a.v+a.r < routeTop frame) := by
  classical
  have hw := routeWidth_lt frame
  cases e with
  | inl p =>
    have hL := routeLeft_lt_cap_slot s p.val
    have hR := cap_right_lt_routeRightY s p.val
    have hT := support_plus_two_lt_routeTop (frame := frame) p.val.1
    by_cases hd : s.distinguishedRootHost p.val.2 p.val.1
    · simp only [yTermCoordinates,if_pos hd]
      refine ⟨?_,?_,?_,fun h => (h True.intro).elim⟩ <;> linarith
    · simp only [yTermCoordinates,if_neg hd,finiteCapCoordinates]
      refine ⟨hL,?_,?_,fun _ => ⟨?_,hT⟩⟩ <;> linarith
  | inr y =>
    have hL := routeLeft_lt_bus_slot (frame := frame) (t.band y.val,⟨0,Fintype.card_pos⟩)
    have hT := macro_height_lt_routeTop s t y.val
    dsimp only [yTermCoordinates]
    refine ⟨hL,?_,hT,fun h => (h True.intro).elim⟩
    dsimp only [routeRightY]
    linarith

theorem RawTerminal.finite_left_bounds {a : RawTerminal} {w Y : ℝ}
    (ha : ¬ a.isB) (hf : a.finite) (hw : 0 ≤ w) (hr : w ≤ a.r) (hl : 0 ≤ a.len)
    (hu : a.x+w ≤ a.u) {p : RoutePoint} (hp : p ∈ a.lead w Y ∪ a.obstacle w) :
    a.x-w ≤ p.1 ∧ p.1 ≤ a.u+a.len ∧ p.2 ≤ a.v+a.r := by
  have hx := RawTerminal.x_bounds hw hu
    (show a.XBounds w (a.x-w) (a.u+a.len) from
      ⟨le_rfl,by linarith,fun h => (ha h).elim,fun _ => ⟨hf,le_rfl⟩⟩) hp
  refine ⟨hx.1,hx.2,?_⟩
  rcases hp with hp | hp
  · rcases hp with hp | hp <;> rw [Routing.mem_rect] at hp <;> linarith [hp.2.2.2]
  · exact (RawTerminal.left_y_bounds ha hp).2

theorem RawTerminal.interior_bounds_of_numeric {a : RawTerminal} {w Y L R T : ℝ}
    (ha : ¬ a.isB) (hf : a.finite) (hw : 0 ≤ w) (hr : w ≤ a.r) (hl : 0 ≤ a.len)
    (hu : a.x+w ≤ a.u) (hL : L < a.x-w) (hR : a.u+a.len < R) (hT : a.v+a.r < T)
    {p : RoutePoint} (hp : p ∈ a.lead w Y ∪ a.obstacle w) : L < p.1 ∧ p.1 < R ∧ p.2 < T := by
  obtain ⟨h1,h2,h3⟩ := RawTerminal.finite_left_bounds ha hf hw hr hl hu hp
  exact ⟨hL.trans_le h1,h2.trans_lt hR,h3.trans_lt hT⟩

theorem xTerm_noncore_not_bottom (s : GlobalLayout frame) (t : XYLayout s) (e : XTerm s)
    (hne : ¬ (xTermCoordinates s t e).core) : ¬ (xTermCoordinates s t e).isB := by
  rcases e with (p | p) | p
  · simp [xTermCoordinates,finiteCapCoordinates]
  · simp [xTermCoordinates]
  · exact (hne True.intro).elim

theorem yTerm_noncore_not_bottom (s : GlobalLayout frame) (t : XYLayout s) (e : YTerm frame)
    (hne : ¬ (yTermCoordinates s t e).core) : ¬ (yTermCoordinates s t e).isB := by
  classical
  cases e with
  | inl p =>
    by_cases hd : s.distinguishedRootHost p.val.2 p.val.1
    · exact (hne (by simp [yTermCoordinates,hd])).elim
    · simp [yTermCoordinates,hd,finiteCapCoordinates]
  | inr y => simp [yTermCoordinates]

theorem xTerm_interior_bounds (s : GlobalLayout frame) (t : XYLayout s) (e : XTerm s)
    (hne : ¬ (xTermCoordinates s t e).core) {p : RoutePoint}
    (hp : p ∈ (xTermCoordinates s t e).lead (routeWidth frame) (routeBusY frame) ∪
      (xTermCoordinates s t e).obstacle (routeWidth frame)) :
    routeLeft frame < p.1 ∧ p.1 < routeRightX frame ∧ p.2 < routeTop frame := by
  have hn := xTerm_domain_numbers s t e
  obtain ⟨hf,hr,hl,_⟩ := xTerm_boxes s t e hne
  exact RawTerminal.interior_bounds_of_numeric (xTerm_noncore_not_bottom s t e hne)
    hf (routeWidth_pos frame).le hr hl (xTerm_elementary s t e).horizontal
    hn.1 (hn.2.2.2 hne).1 (hn.2.2.2 hne).2 hp

theorem yTerm_interior_bounds (s : GlobalLayout frame) (t : XYLayout s) (e : YTerm frame)
    (hne : ¬ (yTermCoordinates s t e).core) {p : RoutePoint}
    (hp : p ∈ (yTermCoordinates s t e).lead (routeWidth frame) (routeBusY frame) ∪
      (yTermCoordinates s t e).obstacle (routeWidth frame)) :
    routeLeft frame < p.1 ∧ p.1 < routeRightY frame ∧ p.2 < routeTop frame := by
  have hn := yTerm_domain_numbers s t e
  obtain ⟨hf,hr,hl,_⟩ := yTerm_boxes s t e hne
  exact RawTerminal.interior_bounds_of_numeric (yTerm_noncore_not_bottom s t e hne)
    hf (routeWidth_pos frame).le hr hl (yTerm_elementary s t e).horizontal
    hn.1 (hn.2.2.2 hne).1 (hn.2.2.2 hne).2 hp

def CoreNonAlternating {I L : Type*} (core : I → Prop) (label : I → L) (slot : I → ℝ) : Prop :=
  ∀ i j k l, core i → core j → core k → core l → slot i < slot j → slot j < slot k → slot k < slot l →
    label i = label k → label j = label l → label i = label j

theorem core_nonalternating_add_singletons {I L : Type*}
    (core actual : I → Prop) (label : I → L) (slot : I → ℝ)
    (hactual : CoreNonAlternating actual label slot)
    (hsingle : ∀ i, core i → ¬ actual i → ∀ j, core j → label i = label j → i = j) :
    CoreNonAlternating core label slot := by
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  have repeated : ∀ a b, core a → core b → a ≠ b → label a = label b → actual a := by
    intro a b ha hb hab he
    by_contra hn
    exact hab (hsingle a ha hn b hb he)
  have hik' : i ≠ k := fun he => (ne_of_lt (hij.trans hjk)) (congrArg slot he)
  have hjl' : j ≠ l := fun he => (ne_of_lt (hjk.trans hkl)) (congrArg slot he)
  exact hactual i j k l (repeated i k hi hk hik' hik) (repeated j l hj hl hjl' hjl)
    (repeated k i hk hi hik'.symm hik.symm) (repeated l j hl hj hjl'.symm hjl.symm)
    hij hjk hkl hik hjl

theorem CoreNonAlternating.onSortedSlots {I L : Type*} {core : I → Prop} {label : I → L} {slot : I → ℝ}
    (h : CoreNonAlternating core label slot) (order : SortedSlots I slot) :
    ∀ i j k l : Fin order.size, core (order.item i) → core (order.item j) →
      core (order.item k) → core (order.item l) → i < j → j < k → k < l →
      label (order.item i) = label (order.item k) → label (order.item j) = label (order.item l) →
      label (order.item i) = label (order.item j) := by
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  exact h (order.item i) (order.item j) (order.item k) (order.item l) hi hj hk hl
    (order.increasing hij) (order.increasing hjk) (order.increasing hkl) hik hjl

def xPhysicalCore (s : GlobalLayout frame) (e : XTerm s) : Prop :=
  ∃ p : XYTerminal frame, p.val.1 ∈ s.orderData.roots.selected ∧ e = Sum.inl (Sum.inr p)

theorem xDummy_unique_core_label (s : GlobalLayout frame) (t : XYLayout s)
    (d : XDummy s) {e : XTerm s} (he : (xTermCoordinates s t e).core)
    (hlabel : xTermLabel s e = d.val) : e = Sum.inr d := by
  rcases e with (p | p) | q
  · exact False.elim he
  · exfalso
    apply d.property
    refine ⟨p.val.1,p.property.1,he,?_⟩
    have howner : p.val.2 = d.val.val := congrArg (fun x : XLabel frame => x.val) hlabel
    simpa only [howner] using p.property.2.2
  · exact congrArg Sum.inr (Subtype.ext hlabel)

theorem xTerm_nonphysical_core_unique (s : GlobalLayout frame) (t : XYLayout s)
    (e : XTerm s) (he : (xTermCoordinates s t e).core) (hn : ¬ xPhysicalCore s e)
    (f : XTerm s) (hf : (xTermCoordinates s t f).core) (hlabel : xTermLabel s e = xTermLabel s f) : e = f := by
  rcases e with (p | p) | d
  · exact False.elim he
  · exact False.elim (hn ⟨p,he,rfl⟩)
  · exact (xDummy_unique_core_label s t d hf hlabel.symm).symm

theorem xTerm_core_nonalternating_of_physical (s : GlobalLayout frame) (t : XYLayout s)
    (hp : CoreNonAlternating (xPhysicalCore s) (xTermLabel s) (fun e => (xTermCoordinates s t e).x)) :
    CoreNonAlternating (fun e => (xTermCoordinates s t e).core) (xTermLabel s)
      (fun e => (xTermCoordinates s t e).x) :=
  core_nonalternating_add_singletons _ _ _ _ hp (xTerm_nonphysical_core_unique s t)

/-! All numerical and geometric hypotheses below have actual proofs above.
Only the word-to-slot order transfer depends on the chosen GateChoices. -/

def xChannelInput (s : GlobalLayout frame) (t : XYLayout s)
    (hNA : CoreNonAlternating (fun e => (xTermCoordinates s t e).core) (xTermLabel s)
      (fun e => (xTermCoordinates s t e).x)) : ChannelInput (XLabel frame) := by
  let S := xSlots s t
  let D := fun i : Fin S.size => xTermCoordinates s t (S.item i)
  refine {
    n := S.size
    label := fun i => xTermLabel s (S.item i)
    isB := fun i => (D i).isB
    finite := fun i => (D i).finite
    core := fun i => (D i).core
    x := fun i => (D i).x
    u := fun i => (D i).u
    v := fun i => (D i).v
    radius := fun i => (D i).r
    length := fun i => (D i).len
    w := routeWidth frame
    busDepth := 1
    busY := routeBusY frame
    left := routeLeft frame
    right := routeRightX frame
    bottom := routeBottom frame
    top := routeTop frame
    width_pos := routeWidth_pos frame
    depth_pos := by norm_num
    slots := S.separated _ (routeWidth_pos frame) (fun _ _ hn => xTerm_slot_gap s t hn)
    nonalternating := hNA.onSortedSlots S
    boxes := ?_
    vertical := fun i => (xTerm_elementary s t (S.item i)).vertical
    side_vertical := fun i => (xTerm_elementary s t (S.item i)).side_vertical
    horizontal := fun i => (xTerm_elementary s t (S.item i)).horizontal
    bottom_gate := fun i => (xTerm_elementary s t (S.item i)).bottom_gate
    left_gate := fun i => (xTerm_elementary s t (S.item i)).left_gate
    crossing := fun i j hij => (xTerm_pair s t (fun h => (ne_of_lt hij) (S.item_injective h))).crossing (S.increasing hij)
    obstacle_test := fun i j hij => (xTerm_pair s t (fun h => hij (S.item_injective h))).test
    obstacles_disjoint := fun i j hij => (xTerm_pair s t (fun h => hij (S.item_injective h))).disjoint
    interior_bounds := fun i hn p hp => xTerm_interior_bounds s t (S.item i) hn hp
    left_bound := fun i => (xTerm_domain_numbers s t (S.item i)).1.le
    right_bound := fun i => (xTerm_domain_numbers s t (S.item i)).2.1.le
    bottom_bound := by dsimp [routeBottom]; linarith
    top_bound := fun i => (xTerm_domain_numbers s t (S.item i)).2.2.1.le
    represented := ?_ }
  · intro i hn
    obtain ⟨hf,hr,hl,g,hg,hlabel⟩ := xTerm_boxes s t (S.item i) hn
    refine ⟨hf,hr,hl,S.index g,?_,?_⟩
    · simpa only [D,S.item_index] using hg
    · simpa only [S.item_index] using hlabel
  · intro a
    obtain ⟨e,_,he⟩ := xLabel_has_core s t a
    exact ⟨S.index e,by simpa only [S.item_index] using he⟩

def yChannelInput (s : GlobalLayout frame) (t : XYLayout s)
    (hNA : CoreNonAlternating (fun e => (yTermCoordinates s t e).core) yTermLabel
      (fun e => (yTermCoordinates s t e).x)) : ChannelInput (YLabel frame) := by
  let S := ySlots s t
  let D := fun i : Fin S.size => yTermCoordinates s t (S.item i)
  refine {
    n := S.size
    label := fun i => yTermLabel (S.item i)
    isB := fun i => (D i).isB
    finite := fun i => (D i).finite
    core := fun i => (D i).core
    x := fun i => (D i).x
    u := fun i => (D i).u
    v := fun i => (D i).v
    radius := fun i => (D i).r
    length := fun i => (D i).len
    w := routeWidth frame
    busDepth := 1
    busY := routeBusY frame
    left := routeLeft frame
    right := routeRightY frame
    bottom := routeBottom frame
    top := routeTop frame
    width_pos := routeWidth_pos frame
    depth_pos := by norm_num
    slots := S.separated _ (routeWidth_pos frame) (fun _ _ hn => yTerm_slot_gap s t hn)
    nonalternating := hNA.onSortedSlots S
    boxes := ?_
    vertical := fun i => (yTerm_elementary s t (S.item i)).vertical
    side_vertical := fun i => (yTerm_elementary s t (S.item i)).side_vertical
    horizontal := fun i => (yTerm_elementary s t (S.item i)).horizontal
    bottom_gate := fun i => (yTerm_elementary s t (S.item i)).bottom_gate
    left_gate := fun i => (yTerm_elementary s t (S.item i)).left_gate
    crossing := fun i j hij => (yTerm_pair s t (fun h => (ne_of_lt hij) (S.item_injective h))).crossing (S.increasing hij)
    obstacle_test := fun i j hij => (yTerm_pair s t (fun h => hij (S.item_injective h))).test
    obstacles_disjoint := fun i j hij => (yTerm_pair s t (fun h => hij (S.item_injective h))).disjoint
    interior_bounds := fun i hn p hp => yTerm_interior_bounds s t (S.item i) hn hp
    left_bound := fun i => (yTerm_domain_numbers s t (S.item i)).1.le
    right_bound := fun i => (yTerm_domain_numbers s t (S.item i)).2.1.le
    bottom_bound := by dsimp [routeBottom]; linarith
    top_bound := fun i => (yTerm_domain_numbers s t (S.item i)).2.2.1.le
    represented := ?_ }
  · intro i hn
    obtain ⟨hf,hr,hl,g,hg,hlabel⟩ := yTerm_boxes s t (S.item i) hn
    refine ⟨hf,hr,hl,S.index g,?_,?_⟩
    · simpa only [D,S.item_index] using hg
    · simpa only [S.item_index] using hlabel
  · intro a
    obtain ⟨e,_,he⟩ := yLabel_has_core s t a
    exact ⟨S.index e,by simpa only [S.item_index] using he⟩

private theorem hook_rect_ext {r q : Rect} (hlo : r.lo = q.lo) (hhi : r.hi = q.hi) : r = q := by
  cases r; cases q; cases hlo; cases hhi; rfl

@[simp] theorem rightHook_cap_gate_eq (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (hs : -(1/4 : ℝ) ≤ (-1/20 : ℝ)) :
    rightHookRect a c (-1/20) w delta hw hd hs 5 = ordinaryHostGate .xBeforeZ a c := by
  apply hook_rect_ext <;> funext j <;> fin_cases j <;>
    norm_num [rightHookRect,rightHookCoordinates,GlueGeom.routingRect,ordinaryHostGate,rectangle] <;> ring

@[simp] theorem leftHook_cap_gate_eq (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta)
    (ht : (1/100 : ℝ) ≤ 1/100) :
    leftHookRect a c (-1/20) (1/100) w delta hw hd ht 3 = ordinaryHostGate .yBeforeZ a c := by
  apply hook_rect_ext <;> funext j <;> fin_cases j <;>
    norm_num [leftHookRect,leftHookCoordinates,GlueGeom.routingRect,ordinaryHostGate,rectangle] <;> ring

@[simp] theorem bottomHook_cap_gate_eq (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    bottomHookRect a c w delta hw hd 4 = rootHostGate a c := by
  apply hook_rect_ext <;> funext j <;> fin_cases j <;>
    norm_num [bottomHookRect,bottomHookCoordinates,GlueGeom.routingRect,rootHostGate,rectangle] <;> ring

@[simp] theorem verticalHook_cap_gate_eq (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    verticalHookRect a c w delta hw hd 1 = rootHostGate a c := by
  apply hook_rect_ext <;> funext j <;> fin_cases j <;>
    norm_num [verticalHookRect,verticalHookCoordinates,GlueGeom.routingRect,rootHostGate,rectangle] <;> ring

@[simp] theorem rightHook_xy_gate (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    rightHookRect a c 0 w delta hw hd (by norm_num) 5 = xyXGate a c := by
  apply hook_rect_ext <;> funext j <;> fin_cases j <;>
    norm_num [rightHookRect,rightHookCoordinates,GlueGeom.routingRect,xyXGate,rectangle] <;> ring

@[simp] theorem leftHook_rootXY_gate (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    leftHookRect a c 0 (1/100) w delta hw hd (by norm_num) 3 = XYHosts.leftGate a c := by
  apply hook_rect_ext <;> funext j <;> fin_cases j <;>
    norm_num [leftHookRect,leftHookCoordinates,GlueGeom.routingRect,XYHosts.leftGate,rectangle] <;> ring

@[simp] theorem leftHook_bridgeXY_gate (a c w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    leftHookRect a c (11/20) (3/100) w delta hw hd (by norm_num) 3 = bridgeBottomCollar a c := by
  apply hook_rect_ext <;> funext j <;> fin_cases j <;>
    norm_num [leftHookRect,leftHookCoordinates,GlueGeom.routingRect,bridgeBottomCollar] <;> ring

@[simp] theorem leftHook_macro_gate (d : XYBandData) (w delta : ℝ) (hw : 0 < w) (hd : 0 < delta) :
    leftHookRect (d.L+9/10) (d.B+8) 0 (1/100) w delta hw hd (by norm_num) 3 = d.gate := by
  apply hook_rect_ext <;> funext j <;> fin_cases j <;>
    norm_num [leftHookRect,leftHookCoordinates,GlueGeom.routingRect,XYBandData.gate,rectangle] <;> ring

def actualXCapHook (s : GlobalLayout frame) (e : CapTerminal frame .x) : Profile :=
  if e.val.1 ∈ s.orderData.roots.selected then
    bottomHook (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)
  else rightHook (privateCenter s e.val) (frame.rectangle e.val.1).support
    (-1/20) (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num)

def actualXCapGate (s : GlobalLayout frame) (e : CapTerminal frame .x) : Rect :=
  if e.val.1 ∈ s.orderData.roots.selected then
    rootHostGate (privateCenter s e.val) (frame.rectangle e.val.1).support
  else ordinaryHostGate .xBeforeZ (privateCenter s e.val) (frame.rectangle e.val.1).support

def yCapUsesBottom (s : GlobalLayout frame) (z v : V) : Prop :=
  z ∈ s.orderData.roots.selected ∨ (v ∈ s.orderData.roots.selected ∧ ¬ frame.graph.IsBridge s(z,v))

theorem distinguishedRootHost_usesBottom (s : GlobalLayout frame) {z v : V}
    (h : s.distinguishedRootHost v z) : yCapUsesBottom s z v := by
  obtain ⟨hv,_,_,hb⟩ := distinguishedRootHost_routing_facts s h
  exact Or.inr ⟨hv,hb⟩

def actualYCapHook (s : GlobalLayout frame) (e : CapTerminal frame .y) : Profile :=
  if s.distinguishedRootHost e.val.2 e.val.1 then
    verticalHook (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)
  else if yCapUsesBottom s e.val.1 e.val.2 then
    bottomHook (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)
  else leftHook (privateCenter s e.val) (frame.rectangle e.val.1).support
    (-1/20) (1/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

def actualYCapGate (s : GlobalLayout frame) (e : CapTerminal frame .y) : Rect :=
  if yCapUsesBottom s e.val.1 e.val.2 then
    rootHostGate (privateCenter s e.val) (frame.rectangle e.val.1).support
  else ordinaryHostGate .yBeforeZ (privateCenter s e.val) (frame.rectangle e.val.1).support

theorem actualXCapGate_eq (s : GlobalLayout frame) (e : CapTerminal frame .x)
    {p : CapPort (s.capData e.val.1)} (hp : s.capChoice e.val.1 e.val.2 = some p) :
    actualXCapGate s e = s.capHostReferenceGate e.val.1 p := by
  simpa only [actualXCapGate,privateCenter_eq_xPort] using
    (capHostReferenceGate_normalX s e.property.2.1 hp).symm

theorem actualYCapGate_eq (s : GlobalLayout frame) (e : CapTerminal frame .y)
    {p : CapPort (s.capData e.val.1)} (hp : s.capChoice e.val.1 e.val.2 = some p) :
    actualYCapGate s e = s.capHostReferenceGate e.val.1 p := by
  unfold actualYCapGate
  rw [capHostReferenceGate_normalY s e.property.2.1 hp]
  by_cases hb : yCapUsesBottom s e.val.1 e.val.2
  · have hb' := hb
    unfold yCapUsesBottom at hb'
    simp only [if_pos hb,if_pos hb']; rfl
  · have hb' := hb
    unfold yCapUsesBottom at hb'
    simp only [if_neg hb,if_neg hb']; rfl

theorem actualXCapHook_contains_gate (s : GlobalLayout frame) (e : CapTerminal frame .x) :
    (actualXCapGate s e).closed ⊆ (actualXCapHook s e).carrier := by
  by_cases h : e.val.1 ∈ s.orderData.roots.selected
  · have hc := bottomHook_contains_gate
      (privateCenter s e.val) (frame.rectangle e.val.1).support (routeWidth frame) (1/10)
      (routeWidth_pos frame) (by norm_num)
    rw [bottomHook_cap_gate_eq (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] at hc
    simpa only [actualXCapHook,actualXCapGate,if_pos h] using hc
  · have hc := rightHook_contains_gate
      (privateCenter s e.val) (frame.rectangle e.val.1).support (-1/20) (routeWidth frame) (1/10)
      (routeWidth_pos frame) (by norm_num) (by norm_num)
    rw [rightHook_cap_gate_eq (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num)] at hc
    simpa only [actualXCapHook,actualXCapGate,if_neg h] using hc

theorem actualYCapHook_contains_gate (s : GlobalLayout frame) (e : CapTerminal frame .y) :
    (actualYCapGate s e).closed ⊆ (actualYCapHook s e).carrier := by
  by_cases hd : s.distinguishedRootHost e.val.2 e.val.1
  · have hb := distinguishedRootHost_usesBottom s hd
    have hc := verticalHook_contains_gate
      (privateCenter s e.val) (frame.rectangle e.val.1).support (routeWidth frame) (1/10)
      (routeWidth_pos frame) (by norm_num)
    rw [verticalHook_cap_gate_eq (privateCenter s e.val) (frame.rectangle e.val.1).support
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] at hc
    simpa only [actualYCapHook,actualYCapGate,if_pos hd,if_pos hb] using hc
  · by_cases hb : yCapUsesBottom s e.val.1 e.val.2
    · have hc := bottomHook_contains_gate
        (privateCenter s e.val) (frame.rectangle e.val.1).support (routeWidth frame) (1/10)
        (routeWidth_pos frame) (by norm_num)
      rw [bottomHook_cap_gate_eq (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] at hc
      simpa only [actualYCapHook,actualYCapGate,if_neg hd,if_pos hb] using hc
    · have hc := leftHook_contains_gate
        (privateCenter s e.val) (frame.rectangle e.val.1).support (-1/20) (1/100) (routeWidth frame) (1/10)
        (routeWidth_pos frame) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [leftHook_cap_gate_eq (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num)] at hc
      simpa only [actualYCapHook,actualYCapGate,if_neg hd,if_neg hb] using hc

def actualXYHook (s : GlobalLayout frame) (t : XYLayout s) (y x : V) : Profile :=
  match (t.port y x).role with
  | .ordinary => rightHook (frame.rectangle y).support (t.port y x).placement.height
      0 (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num)
  | .rootY => leftHook (frame.rectangle y).support (t.port y x).placement.height
      0 (1/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | .bridge => leftHook (frame.rectangle y).support (t.port y x).placement.height
      (11/20) (3/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem actualXYHook_contains_gate (s : GlobalLayout frame) (t : XYLayout s) (y x : V) :
    (t.xHostReferenceGate y x).closed ⊆ (actualXYHook s t y x).carrier := by
  cases hrole : (t.port y x).role with
  | ordinary =>
    have hc := rightHook_contains_gate (frame.rectangle y).support (t.port y x).placement.height
      0 (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num)
    rw [rightHook_xy_gate (frame.rectangle y).support (t.port y x).placement.height
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] at hc
    simpa only [actualXYHook,XYLayout.xHostReferenceGate,hrole] using hc
  | rootY =>
    have hc := leftHook_contains_gate (frame.rectangle y).support (t.port y x).placement.height
      0 (1/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [leftHook_rootXY_gate (frame.rectangle y).support (t.port y x).placement.height
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] at hc
    simpa only [actualXYHook,XYLayout.xHostReferenceGate,hrole] using hc
  | bridge =>
    have hc := leftHook_contains_gate (frame.rectangle y).support (t.port y x).placement.height
      (11/20) (3/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [leftHook_bridgeXY_gate (frame.rectangle y).support (t.port y x).placement.height
      (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] at hc
    simpa only [actualXYHook,XYLayout.xHostReferenceGate,hrole] using hc

def actualMacroHook (s : GlobalLayout frame) (t : XYLayout s) (y : V) : Profile :=
  leftHook ((t.bandData y).L+9/10) ((t.bandData y).B+8) 0 (1/100) (routeWidth frame) (1/10)
    (routeWidth_pos frame) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem actualMacroHook_contains_gate (s : GlobalLayout frame) (t : XYLayout s) (y : V) :
    (t.bandData y).gate.closed ⊆ (actualMacroHook s t y).carrier := by
  have hc := leftHook_contains_gate
    ((t.bandData y).L+9/10) ((t.bandData y).B+8) 0 (1/100) (routeWidth frame) (1/10)
    (routeWidth_pos frame) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [leftHook_macro_gate (t.bandData y) (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] at hc
  exact hc

def RawTerminal.virtualGate (a : RawTerminal) (w : ℝ) : Set RoutePoint :=
  {p | (a.isB ∧ a.x-w ≤ p.1 ∧ p.1 ≤ a.x+w ∧ p.2 = a.v+w) ∨
    (¬ a.isB ∧ p.1 = a.u ∧ a.v-w ≤ p.2 ∧ p.2 ≤ a.v+w)}

theorem RawTerminal.left_window_compatible {a : RawTerminal} {w : ℝ} {W : Set PlanePoint}
    (ha : ¬ a.isB) (hW : ∀ q ∈ W, a.u < q 0 ∧ (a.finite → q 0 ≤ a.u+a.len) ∧
      a.v-a.r ≤ q 1 ∧ q 1 ≤ a.v+a.r) :
    W ⊆ routingPlane ⁻¹' a.obstacle w ∧ Disjoint (routingPlane ⁻¹' a.virtualGate w) W := by
  constructor
  · intro q hq
    have hb := hW q hq
    exact Or.inr ⟨ha,hb.1.le,hb.2.1,hb.2.2.1,hb.2.2.2⟩
  · apply Set.disjoint_left.mpr
    intro q hg hq
    have hb := (hW q hq).1
    rcases hg with hg | hg
    · exact ha hg.1
    · have he : q 0 = a.u := hg.2.1
      linarith only [he,hb]

theorem RawTerminal.bottom_window_compatible {a : RawTerminal} {w : ℝ} {W : Set PlanePoint}
    (ha : a.isB) (hW : ∀ q ∈ W, a.x-a.r ≤ q 0 ∧ q 0 ≤ a.x+a.r ∧
      a.v+w < q 1 ∧ (a.finite → q 1 ≤ a.v+w+a.len)) :
    W ⊆ routingPlane ⁻¹' a.obstacle w ∧ Disjoint (routingPlane ⁻¹' a.virtualGate w) W := by
  constructor
  · intro q hq
    have hb := hW q hq
    exact Or.inl ⟨ha,hb.1,hb.2.1,hb.2.2.1.le,hb.2.2.2⟩
  · apply Set.disjoint_left.mpr
    intro q hg hq
    have hb := (hW q hq).2.2.1
    rcases hg with hg | hg
    · have he : q 1 = a.v+w := hg.2.2.2
      linarith only [he,hb]
    · exact hg.1 ha

def xTermWindow (s : GlobalLayout frame) (t : XYLayout s) : XTerm s → Set PlanePoint
  | .inl (.inl p) => (s.capReferenceBox p.val.1 p.val.2).closed
  | .inl (.inr p) => t.xyReferenceWindow p.val.1 p.val.2
  | .inr _ => ∅

def yTermWindow (s : GlobalLayout frame) (t : XYLayout s) : YTerm frame → Set PlanePoint
  | .inl p => s.capReferenceWindow p.val.1 p.val.2
  | .inr y => (t.macroReferenceBox y.val).closed

theorem xyReferenceWindow_bounds (s : GlobalLayout frame) (t : XYLayout s) (y x : V)
    {q : PlanePoint} (hq : q ∈ t.xyReferenceWindow y x) :
    (frame.rectangle y).support-1 ≤ q 0 ∧ (y ∉ s.orderData.roots.selected →
      q 0 ≤ (frame.rectangle y).support+1) ∧
      (t.port y x).placement.height-1 ≤ q 1 ∧ q 1 ≤ (t.port y x).placement.height+1 := by
  by_cases hs : y ∈ s.orderData.roots.selected
  · rw [XYLayout.xyReferenceWindow,if_pos hs] at hq
    exact ⟨hq.1,fun hn => (hn hs).elim,hq.2.1,hq.2.2⟩
  · rw [XYLayout.xyReferenceWindow,if_neg hs] at hq
    exact ⟨(hq 0).1,fun _ => (hq 0).2,(hq 1).1,(hq 1).2⟩

theorem xTerm_window_compatible (s : GlobalLayout frame) (t : XYLayout s) (e : XTerm s) :
    xTermWindow s t e ⊆ routingPlane ⁻¹' (xTermCoordinates s t e).obstacle (routeWidth frame) ∧
      Disjoint (routingPlane ⁻¹' (xTermCoordinates s t e).virtualGate (routeWidth frame)) (xTermWindow s t e) := by
  rcases e with (p | p) | p
  · apply RawTerminal.left_window_compatible not_false
    intro q hq
    have hb : privateCenter s p.val-1 ≤ q 0 ∧ q 0 ≤ privateCenter s p.val+1 ∧
        (frame.rectangle p.val.1).support-1 ≤ q 1 ∧ q 1 ≤ (frame.rectangle p.val.1).support+1 :=
      ⟨(hq 0).1,(hq 0).2,(hq 1).1,(hq 1).2⟩
    change privateCenter s p.val-2 < q 0 ∧ (True → q 0 ≤ privateCenter s p.val-2+4) ∧
      (frame.rectangle p.val.1).support-2 ≤ q 1 ∧ q 1 ≤ (frame.rectangle p.val.1).support+2
    exact ⟨by linarith [hb.1],fun _ => by linarith [hb.2.1],
      by linarith [hb.2.2.1],by linarith [hb.2.2.2]⟩
  · apply RawTerminal.left_window_compatible not_false
    intro q hq
    have hb := xyReferenceWindow_bounds s t p.val.1 p.val.2 hq
    have hz := xyTerminal_height s t p.val.1 p.val.2
    change (frame.rectangle p.val.1).support-2 < q 0 ∧
      (p.val.1 ∉ s.orderData.roots.selected → q 0 ≤ (frame.rectangle p.val.1).support-2+4) ∧
      xyBusHeight (globalSupportMin frame) (t.band p.val.1,t.slot p.val.1 p.val.2)-2 ≤ q 1 ∧
      q 1 ≤ xyBusHeight (globalSupportMin frame) (t.band p.val.1,t.slot p.val.1 p.val.2)+2
    exact ⟨by linarith [hb.1],fun hf => by linarith [hb.2.1 hf],
      by linarith [hb.2.2.1,hz],by linarith [hb.2.2.2,hz]⟩
  · exact ⟨Set.empty_subset _,Set.disjoint_empty _⟩

theorem yTerm_window_compatible (s : GlobalLayout frame) (t : XYLayout s) (e : YTerm frame) :
    yTermWindow s t e ⊆ routingPlane ⁻¹' (yTermCoordinates s t e).obstacle (routeWidth frame) ∧
      Disjoint (routingPlane ⁻¹' (yTermCoordinates s t e).virtualGate (routeWidth frame)) (yTermWindow s t e) := by
  rcases e with p | y
  · by_cases hd : s.distinguishedRootHost p.val.2 p.val.1
    · apply RawTerminal.bottom_window_compatible
      · simpa only [yTermCoordinates,if_pos hd] using True.intro
      · intro q hq
        have hb : privateCenter s p.val-1 ≤ q 0 ∧ q 0 ≤ privateCenter s p.val+1 ∧
            (frame.rectangle p.val.1).support-1 ≤ q 1 := by
          change q ∈ s.capReferenceWindow p.val.1 p.val.2 at hq
          rw [GlobalLayout.capReferenceWindow,if_pos ⟨p.property.2.1,hd⟩] at hq
          exact hq
        simp only [yTermCoordinates,if_pos hd]
        exact ⟨by linarith [hb.1],by linarith [hb.2.1],by linarith [hb.2.2],fun hf => hf.elim⟩
    · apply RawTerminal.left_window_compatible
      · simpa only [yTermCoordinates,if_neg hd,finiteCapCoordinates] using (not_false : ¬ False)
      · intro q hq
        have hb : privateCenter s p.val-1 ≤ q 0 ∧ q 0 ≤ privateCenter s p.val+1 ∧
            (frame.rectangle p.val.1).support-1 ≤ q 1 ∧ q 1 ≤ (frame.rectangle p.val.1).support+1 := by
          change q ∈ s.capReferenceWindow p.val.1 p.val.2 at hq
          rw [GlobalLayout.capReferenceWindow,if_neg (fun h => hd h.2)] at hq
          exact ⟨(hq 0).1,(hq 0).2,(hq 1).1,(hq 1).2⟩
        simp only [yTermCoordinates,if_neg hd,finiteCapCoordinates]
        exact ⟨by linarith [hb.1],fun _ => by linarith [hb.2.1],
          by linarith [hb.2.2.1],by linarith [hb.2.2.2]⟩
  · apply RawTerminal.left_window_compatible not_false
    intro q hq
    have hb : globalCut frame-1/10 ≤ q 0 ∧ q 0 ≤ globalSupportMax frame+1 ∧
        (t.bandData y.val).B+7 ≤ q 1 ∧ q 1 ≤ (t.bandData y.val).B+10*(Fintype.card V : ℝ)+2 :=
      ⟨(hq 0).1,(hq 0).2,(hq 1).1,(hq 1).2⟩
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    change globalCut frame-11/10 < q 0 ∧ (False → q 0 ≤ globalCut frame-11/10+0) ∧
      (t.bandData y.val).B+8-(10*(Fintype.card V : ℝ)+2) ≤ q 1 ∧
      q 1 ≤ (t.bandData y.val).B+8+(10*(Fintype.card V : ℝ)+2)
    exact ⟨by linarith [hb.1],fun hf => hf.elim,by linarith [hb.2.2.1],by linarith [hb.2.2.2]⟩

theorem xCap_referenceWindow_eq (s : GlobalLayout frame) (p : CapTerminal frame .x) :
    s.capReferenceWindow p.val.1 p.val.2 = (s.capReferenceBox p.val.1 p.val.2).closed := by
  have hn : (frame.rectangle p.val.2).normal ≠ .y := by rw [p.property.2.1]; decide
  have hc : ¬ ((frame.rectangle p.val.2).normal = .y ∧ s.distinguishedRootHost p.val.2 p.val.1) :=
    fun h => hn h.1
  simp only [GlobalLayout.capReferenceWindow,if_neg hc]

theorem capReferenceBox_bounds (s : GlobalLayout frame) (z v : V) {q : PlanePoint}
    (hq : q ∈ (s.capReferenceBox z v).closed) :
    (privateCenter s (z,v)-1 ≤ q 0 ∧ q 0 ≤ privateCenter s (z,v)+1) ∧
      ((frame.rectangle z).support-1 ≤ q 1 ∧ q 1 ≤ (frame.rectangle z).support+1) :=
  ⟨hq 0,hq 1⟩

theorem actualXCapHook_window (s : GlobalLayout frame) (e : CapTerminal frame .x) {q : PlanePoint}
    (hq : q ∈ (actualXCapHook s e).carrier) (hw : q ∈ s.capReferenceWindow e.val.1 e.val.2) :
    q ∈ (actualXCapGate s e).closed := by
  rw [xCap_referenceWindow_eq s e] at hw
  obtain ⟨hx,hy⟩ := capReferenceBox_bounds s e.val.1 e.val.2 hw
  by_cases hs : e.val.1 ∈ s.orderData.roots.selected
  · simp only [actualXCapHook,if_pos hs] at hq
    simpa only [actualXCapGate,if_pos hs,bottomHook_cap_gate_eq (privateCenter s e.val)
      (frame.rectangle e.val.1).support (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] using
      bottomHook_window (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) hq hx.1 hy.1
  · simp only [actualXCapHook,if_neg hs] at hq
    simpa only [actualXCapGate,if_neg hs,rightHook_cap_gate_eq (privateCenter s e.val)
      (frame.rectangle e.val.1).support (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num)] using
      rightHook_window (privateCenter s e.val) (frame.rectangle e.val.1).support (-1/20)
        (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num) hq hx hy

theorem actualYCapHook_window (s : GlobalLayout frame) (e : CapTerminal frame .y) {q : PlanePoint}
    (hq : q ∈ (actualYCapHook s e).carrier) (hw : q ∈ s.capReferenceWindow e.val.1 e.val.2) :
    q ∈ (actualYCapGate s e).closed := by
  by_cases hd : s.distinguishedRootHost e.val.2 e.val.1
  · have hb := distinguishedRootHost_usesBottom s hd
    have hy : (frame.rectangle e.val.1).support-1 ≤ q 1 := by
      rw [GlobalLayout.capReferenceWindow,if_pos ⟨e.property.2.1,hd⟩] at hw
      exact hw.2.2
    simp only [actualYCapHook,if_pos hd] at hq
    simpa only [actualYCapGate,if_pos hb,verticalHook_cap_gate_eq (privateCenter s e.val)
      (frame.rectangle e.val.1).support (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] using
      verticalHook_window (privateCenter s e.val) (frame.rectangle e.val.1).support
        (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (routeWidth_lt frame).le hq hy
  · rw [GlobalLayout.capReferenceWindow,if_neg (fun h => hd h.2)] at hw
    obtain ⟨hx,hy⟩ := capReferenceBox_bounds s e.val.1 e.val.2 hw
    by_cases hb : yCapUsesBottom s e.val.1 e.val.2
    · simp only [actualYCapHook,if_neg hd,if_pos hb] at hq
      simpa only [actualYCapGate,if_pos hb,bottomHook_cap_gate_eq (privateCenter s e.val)
        (frame.rectangle e.val.1).support (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] using
        bottomHook_window (privateCenter s e.val) (frame.rectangle e.val.1).support
          (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) hq hx.1 hy.1
    · simp only [actualYCapHook,if_neg hd,if_neg hb] at hq
      simpa only [actualYCapGate,if_neg hb,leftHook_cap_gate_eq (privateCenter s e.val)
        (frame.rectangle e.val.1).support (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num)] using
        leftHook_window (privateCenter s e.val) (frame.rectangle e.val.1).support
          (-1/20) (1/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hq hx.1

theorem actualXYHook_window (s : GlobalLayout frame) (t : XYLayout s) (y x : V) {p : PlanePoint}
    (hp : p ∈ (actualXYHook s t y x).carrier) (hwindow : p ∈ t.xyReferenceWindow y x) :
    p ∈ (t.xHostReferenceGate y x).closed := by
  have hlo := (xyReferenceWindow_bounds s t y x hwindow).1
  by_cases hb : frame.graph.IsBridge s(x,y)
  · have hrole : (t.port y x).role = .bridge := by simp [XYLayout.port,hb]
    simp only [actualXYHook,hrole] at hp
    simpa only [XYLayout.xHostReferenceGate,hrole,leftHook_bridgeXY_gate (frame.rectangle y).support
      (t.port y x).placement.height (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] using
      leftHook_window (frame.rectangle y).support (t.port y x).placement.height
        (11/20) (3/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hlo
  · by_cases hy : y ∈ s.orderData.roots.selected
    · have hrole : (t.port y x).role = .rootY := by simp [XYLayout.port,hb,hy]
      simp only [actualXYHook,hrole] at hp
      simpa only [XYLayout.xHostReferenceGate,hrole,leftHook_rootXY_gate (frame.rectangle y).support
        (t.port y x).placement.height (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] using
        leftHook_window (frame.rectangle y).support (t.port y x).placement.height
          0 (1/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp hlo
    · have hrole : (t.port y x).role = .ordinary := by simp [XYLayout.port,hb,hy]
      simp only [actualXYHook,hrole] at hp
      rw [XYLayout.xyReferenceWindow,if_neg hy] at hwindow
      simpa only [XYLayout.xHostReferenceGate,hrole,rightHook_xy_gate (frame.rectangle y).support
        (t.port y x).placement.height (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] using
        rightHook_window (frame.rectangle y).support (t.port y x).placement.height
          0 (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num) (by norm_num)
          hp (hwindow 0) (hwindow 1)

theorem actualMacroHook_window (s : GlobalLayout frame) (t : XYLayout s) (y : V) {p : PlanePoint}
    (hp : p ∈ (actualMacroHook s t y).carrier) (hw : p ∈ (t.macroReferenceBox y).closed) :
    p ∈ (t.bandData y).gate.closed := by
  have hlo : (t.bandData y).L-1/10 ≤ p 0 := (hw 0).1
  have hg := leftHook_window ((t.bandData y).L+9/10) ((t.bandData y).B+8)
    0 (1/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp (by linarith only [hlo])
  rw [leftHook_macro_gate (t.bandData y) (routeWidth frame) (1/10) (routeWidth_pos frame) (by norm_num)] at hg
  exact hg

theorem actualMacroHook_left_bound (s : GlobalLayout frame) (t : XYLayout s) (y : V)
    {p : PlanePoint} (hp : p ∈ (actualMacroHook s t y).carrier) : p 0 ≤ globalCut frame-9/100 := by
  have hh := leftHook_right_bound ((t.bandData y).L+9/10) ((t.bandData y).B+8)
    0 (1/100) (routeWidth frame) (1/10) (routeWidth_pos frame)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp
  change p 0 ≤ (globalCut frame+9/10)-99/100 at hh
  linarith only [hh]

def HookEnvelope (a c w delta : ℝ) (p : PlanePoint) : Prop :=
  (a-2 ≤ p 0 ∧ p 0 ≤ a+2 ∧ c-2 ≤ p 1 ∧ p 1 ≤ c+2) ∨
    (a-2-delta ≤ p 0 ∧ p 0 ≤ a-2 ∧ c-w ≤ p 1 ∧ p 1 ≤ c+w)

structure RawTerminal.HookData (d : RawTerminal) (a c w delta : ℝ) : Prop where
  side : ¬ d.isB
  gate_x : d.u = a-2
  height : d.v = c
  radius : 2 ≤ d.r
  finite_end : d.finite → a+2 ≤ d.u+d.len
  entry : d.x-w ≤ a-2-delta

theorem RawTerminal.mem_of_hookEnvelope {d : RawTerminal} {a c w delta Y : ℝ}
    (hd : d.HookData a c w delta) {p : PlanePoint} (hp : HookEnvelope a c w delta p) :
    routingPlane p ∈ d.obstacle w ∪ d.lead w Y := by
  rcases hp with ⟨hxl,hxu,hyl,hyu⟩ | ⟨hxl,hxu,hyl,hyu⟩
  · left; right
    change ¬ d.isB ∧ d.u ≤ p 0 ∧ (d.finite → p 0 ≤ d.u+d.len) ∧ d.v-d.r ≤ p 1 ∧ p 1 ≤ d.v+d.r
    refine ⟨hd.side,?_,fun hf => hxu.trans (hd.finite_end hf),?_,?_⟩
    · rw [hd.gate_x]; exact hxl
    · rw [hd.height]; linarith only [hyl,hd.radius]
    · rw [hd.height]; linarith only [hyu,hd.radius]
  · right; right
    rw [Routing.mem_rect]
    change d.x-w ≤ p 0 ∧ p 0 ≤ d.u ∧ d.v-w ≤ p 1 ∧ p 1 ≤ d.v+w
    rw [hd.gate_x,hd.height]
    exact ⟨hd.entry.trans hxl,hxu,hyl,hyu⟩

theorem RawTerminal.hookEntry_subset {d : RawTerminal} {a c w delta Y : ℝ}
    (hd : d.HookData a c w delta) (hw : 0 < w) (hdelta : 0 < delta) :
    (routingRect (a-2-delta) (a-2) (c-w) (c+w) (by linarith) (by linarith)).closed ⊆
      routingPlane ⁻¹' d.lead w Y := by
  intro p hp
  right
  rw [Routing.mem_rect]
  change d.x-w ≤ p 0 ∧ p 0 ≤ d.u ∧ d.v-w ≤ p 1 ∧ p 1 ≤ d.v+w
  rw [hd.gate_x,hd.height]
  exact ⟨hd.entry.trans (hp 0).1,(hp 0).2,(hp 1).1,(hp 1).2⟩

theorem finiteCapHookData (a c w : ℝ) (hw : 0 ≤ w) :
    (finiteCapCoordinates a c).HookData a c w (1/10) := by
  refine ⟨not_false,rfl,rfl,le_rfl,?_,?_⟩
  · intro _; change a+2 ≤ a-2+4; linarith
  · change a-9/4-w ≤ a-2-1/10; linarith only [hw]

theorem xyHookData (s : GlobalLayout frame) (t : XYLayout s) (e : XYTerminal frame) :
    (xTermCoordinates s t (.inl (.inr e))).HookData (frame.rectangle e.val.1).support
      (t.port e.val.1 e.val.2).placement.height (routeWidth frame) (1/10) := by
  refine ⟨not_false,rfl,xyTerminal_height s t e.val.1 e.val.2,le_rfl,?_,?_⟩
  · intro _; change (frame.rectangle e.val.1).support+2 ≤ (frame.rectangle e.val.1).support-2+4; linarith
  · have hx := (xyBusX_bounds (globalSupportMin frame) (t.band e.val.1,t.slot e.val.1 e.val.2)).2
    have ha := globalSupportMin_le frame e.val.1
    change xyBusX (globalSupportMin frame) (t.band e.val.1,t.slot e.val.1 e.val.2)-routeWidth frame ≤
      (frame.rectangle e.val.1).support-2-1/10
    linarith only [hx,ha,routeWidth_pos frame]

theorem macroHookData (s : GlobalLayout frame) (t : XYLayout s) (y : YLabel frame) :
    (yTermCoordinates s t (.inr y)).HookData ((t.bandData y.val).L+9/10)
      ((t.bandData y.val).B+8) (routeWidth frame) (1/10) := by
  refine ⟨not_false,?_,rfl,?_,False.elim,?_⟩
  · change globalCut frame-11/10 = (globalCut frame+9/10)-2; ring
  · change (2 : ℝ) ≤ 10*(Fintype.card V : ℝ)+2
    have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    linarith only [hn]
  · have hx := (xyBusX_bounds (globalSupportMin frame)
      (t.band y.val,(⟨0,Fintype.card_pos⟩ : Fin (Fintype.card V)))).2
    change xyBusX (globalSupportMin frame) (t.band y.val,⟨0,Fintype.card_pos⟩)-routeWidth frame ≤
      (globalCut frame+9/10)-2-1/10
    dsimp only [globalCut]
    linarith only [hx,routeWidth_pos frame]

def capUpCoordinates (a c w : ℝ) : RawTerminal :=
  ⟨a,a+w,c-2-w,2,0,True,False,True⟩

theorem capUp_entry_subset_lead (a c w Y : ℝ) (hw : 0 < w) (hY : Y ≤ c-2-1/10) :
    (routingRect (a-w) (a+w) (c-2-1/10) (c-2) (by linarith) (by linarith)).closed ⊆
      routingPlane ⁻¹' (capUpCoordinates a c w).lead w Y := by
  intro p hp
  left
  rw [Routing.mem_rect]
  change a-w ≤ p 0 ∧ p 0 ≤ a+w ∧ Y ≤ p 1 ∧ p 1 ≤ c-2-w+w
  have hu : p 1 ≤ c-2 := (hp 1).2
  exact ⟨(hp 0).1,(hp 0).2,hY.trans (hp 1).1,by linarith only [hu]⟩

theorem capUp_envelope_mem (a c w Y : ℝ) (hY : Y ≤ c-2-1/10) {p : PlanePoint}
    (hp : (a-2 ≤ p 0 ∧ p 0 ≤ a+2 ∧ c-2 ≤ p 1 ∧ p 1 ≤ c+2) ∨
      (a-w ≤ p 0 ∧ p 0 ≤ a+w ∧ c-2-1/10 ≤ p 1 ∧ p 1 ≤ c-2)) :
    routingPlane p ∈ (capUpCoordinates a c w).obstacle w ∪ (capUpCoordinates a c w).lead w Y := by
  rcases hp with hbox | he
  · left; left
    exact ⟨True.intro,hbox.1,hbox.2.1,by change c-2-w+w ≤ p 1; linarith only [hbox.2.2.1],False.elim⟩
  · right; left
    rw [Routing.mem_rect]
    change a-w ≤ p 0 ∧ p 0 ≤ a+w ∧ Y ≤ p 1 ∧ p 1 ≤ c-2-w+w
    exact ⟨he.1,he.2.1,hY.trans he.2.2.1,by linarith only [he.2.2.2]⟩

theorem cap_entry_above_bus (z : V) : routeBusY frame ≤ (frame.rectangle z).support-2-1/10 := by
  linarith only [routeBusY_below_support (frame := frame) z]

theorem xyBusX_lt_code_reverse {N : ℕ} (m : ℝ) {p q : Fin N × Fin N}
    (h : xyBusX m p < xyBusX m q) : xyBusCode q < xyBusCode p := by
  by_contra hn
  have hle : xyBusCode p ≤ xyBusCode q := le_of_not_gt hn
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hg := xyBusX_gap m hlt
    linarith only [h,hg,xyBusWidth_pos N]
  · have hpq : p = q := xyBusCode_injective heq
    subst q
    exact lt_irrefl _ h

abbrev XBoundaryTerminal (s : GlobalLayout frame) :=
  {p : XYTerminal frame // p.val.1 ∈ s.orderData.roots.selected}

def xBoundaryTerm (s : GlobalLayout frame) (p : XBoundaryTerminal s) : XTerm s := .inl (.inr p.val)

def xBoundaryOccurrence (s : GlobalLayout frame) (p : XBoundaryTerminal s) :
    GlueGateLayout.XOccurrence s.orderData :=
  ⟨(⟨p.val.val.1,p.val.property.1⟩,⟨p.val.val.2,p.val.property.2.1⟩),p.property,p.val.property.2.2⟩

variable {orders : GlobalOrderData frame.graph (frameColor frame)}

def chosenXWordPosition (c : GlueGateLayout.GateChoices orders) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (p : XBoundaryTerminal (c.toGlobalLayout h hh hs)) : Fin (c.layout.bands.flatMap Prod.snd).length :=
  c.xWordPosition (xBoundaryOccurrence (c.toGlobalLayout h hh hs) p)

theorem chosenXWordPosition_label (c : GlueGateLayout.GateChoices orders)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (p : XBoundaryTerminal (c.toGlobalLayout h hh hs)) :
    (c.layout.bands.flatMap Prod.snd)[(chosenXWordPosition c h hh hs p).val] =
      xTermLabel (c.toGlobalLayout h hh hs) (xBoundaryTerm (c.toGlobalLayout h hh hs) p) :=
  c.xWordPosition_label (xBoundaryOccurrence (c.toGlobalLayout h hh hs) p)

theorem chosenXWordPosition_antitone (c : GlueGateLayout.GateChoices orders)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) {p q : XBoundaryTerminal (c.toGlobalLayout h hh hs)}
    (hxy : (xTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs)
        (xBoundaryTerm (c.toGlobalLayout h hh hs) p)).x <
      (xTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs)
        (xBoundaryTerm (c.toGlobalLayout h hh hs) q)).x) :
    chosenXWordPosition c h hh hs q < chosenXWordPosition c h hh hs p := by
  let s := c.toGlobalLayout h hh hs
  let t : XYLayout s := c.toXYLayout h hh hs
  change xyBusX (globalSupportMin frame) (t.band p.val.val.1,t.slot p.val.val.1 p.val.val.2) <
    xyBusX (globalSupportMin frame) (t.band q.val.val.1,t.slot q.val.val.1 q.val.val.2) at hxy
  have hcode := xyBusX_lt_code_reverse (globalSupportMin frame) hxy
  have hpos : c.xPosition (xBoundaryOccurrence s q) < c.xPosition (xBoundaryOccurrence s p) := by
    apply (c.xPosition_lt_iff_coordinates h hh hs (xBoundaryOccurrence s q) (xBoundaryOccurrence s p)).2
    rcases xyBusCode_lt_cases hcode with hband | ⟨hband,hslot⟩
    · exact Or.inl hband
    · exact Or.inr ⟨Subtype.ext (t.band.injective hband),hslot⟩
  simpa only [chosenXWordPosition,Fin.lt_def,GlueGateLayout.GateChoices.xWordPosition_val] using hpos

theorem chosenX_core_nonalternating (c : GlueGateLayout.GateChoices orders)
    (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    CoreNonAlternating
      (fun e : XTerm (c.toGlobalLayout h hh hs) =>
        (xTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).core)
      (xTermLabel (c.toGlobalLayout h hh hs))
      (fun e => (xTermCoordinates (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs) e).x) := by
  let s := c.toGlobalLayout h hh hs
  let t : XYLayout s := c.toXYLayout h hh hs
  change CoreNonAlternating (fun e : XTerm s => (xTermCoordinates s t e).core)
    (xTermLabel s) (fun e => (xTermCoordinates s t e).x)
  apply xTerm_core_nonalternating_of_physical s t
  intro i j k l hi hj hk hl hij hjk hkl hik hjl
  obtain ⟨pi,hpi,rfl⟩ := hi
  obtain ⟨pj,hpj,rfl⟩ := hj
  obtain ⟨pk,hpk,rfl⟩ := hk
  obtain ⟨pl,hpl,rfl⟩ := hl
  let bi : XBoundaryTerminal s := ⟨pi,hpi⟩
  let bj : XBoundaryTerminal s := ⟨pj,hpj⟩
  let bk : XBoundaryTerminal s := ⟨pk,hpk⟩
  let bl : XBoundaryTerminal s := ⟨pl,hpl⟩
  have li := chosenXWordPosition_label c h hh hs bi
  have lj := chosenXWordPosition_label c h hh hs bj
  have lk := chosenXWordPosition_label c h hh hs bk
  have ll := chosenXWordPosition_label c h hh hs bl
  have hword : NonAlternating (c.layout.bands.flatMap Prod.snd) := cyclicNonAlternating_iff.mp c.xword
  have hrev := hword.indices
    (chosenXWordPosition_antitone c h hh hs (p := bk) (q := bl) hkl)
    (chosenXWordPosition_antitone c h hh hs (p := bj) (q := bk) hjk)
    (chosenXWordPosition_antitone c h hh hs (p := bi) (q := bj) hij)
    (ll.trans (hjl.symm.trans lj.symm)) (lk.trans (hik.symm.trans li.symm))
  have hlast : xTermLabel s (xBoundaryTerm s bl) = xTermLabel s (xBoundaryTerm s bk) :=
    ll.symm.trans (hrev.trans lk)
  exact hik.trans (hlast.symm.trans hjl.symm)

def chosenXChannelInput (c : GlueGateLayout.GateChoices orders) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    ChannelInput (XLabel frame) := xChannelInput (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs)
      (chosenX_core_nonalternating c h hh hs)

end
end GlueRoutingApp
end Conj1

#print axioms Conj1.GlueRoutingApp.routedProfiles_exists
#print axioms Conj1.GlueRoutingApp.RoutedProfiles.gate_overlap
#print axioms Conj1.GlueRoutingApp.rightHook_window
#print axioms Conj1.GlueRoutingApp.rightHook_envelope
#print axioms Conj1.GlueRoutingApp.rightHook_overlaps_route
#print axioms Conj1.GlueRoutingApp.leftHook_window
#print axioms Conj1.GlueRoutingApp.bottomHook_window
#print axioms Conj1.GlueRoutingApp.privateSlot_gap
#print axioms Conj1.GlueRoutingApp.verticalHook_window
#print axioms Conj1.GlueRoutingApp.verticalHook_overlaps_route
#print axioms Conj1.GlueRoutingApp.attachHooks_disjoint
#print axioms Conj1.GlueRoutingApp.attachHooks_through_actual_gate
#print axioms Conj1.GlueRoutingApp.terminalK_disjoint_of_numeric
#print axioms Conj1.GlueRoutingApp.xyBusX_distinct_gap
#print axioms Conj1.GlueRoutingApp.xyBusX_lt_height_reverse
#print axioms Conj1.GlueRoutingApp.channelProfiles_exists

