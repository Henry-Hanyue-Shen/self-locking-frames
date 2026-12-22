import Mathlib
import Conj1.STNumbering
import Conj1.BlockTwoNormal
import Conj1.BlockAxisPerm

/-!
# Combinatorics and conditional assembly for a two-normal cycle block

The prescribed host, st-numbering, and increasing non-key extraction list are
constructed from deletion connectivity.  No ordering or locking conclusion is
assumed.  Axis normalization preserves the actual frame through BlockAxisPerm.

`exists_design_of_geometric_checks` packages specified raw profiles.  Its seven
named geometric predicates are explicit obligations about that same material;
it is NOT the unconditional profile/routing existence theorem.  In particular,
the extraction predicate covers the whole lift and infinite tail against every
later plate, including non-neighbors, and the key predicate covers its entire
closed FrontRegion.  No Design or equivalent existence premise is introduced.
-/

namespace Conj1
namespace BlockTwoNormalCycle

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Actual prescribed-edge numbering, with no geometric conclusion stored. -/
structure CycleOrderData (frame : EndpointFrame V) (K : V) where
  host : V
  root_host : frame.graph.Adj K host
  numbering : STNumbering frame.graph Finset.univ K host

theorem exists_cycleOrderData (frame : EndpointFrame V) (K : V)
    (hB : IsTwoConnected frame.graph Finset.univ) :
    Nonempty (CycleOrderData frame K) := by
  obtain ⟨H, _, hKH⟩ :=
    hB.exists_neighbor_mem frame.graph (Finset.mem_univ K)
  obtain ⟨n⟩ := Conj1.exists_stNumbering frame.graph hB
    (Finset.mem_univ K) (Finset.mem_univ H) hKH
  exact ⟨⟨H, hKH, n⟩⟩

def CycleOrderData.order {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) :
    LockComb.STOrder frame.graph.Adj Set.univ K c.host := by
  let o := BlockGeom.stOrder c.numbering c.root_host
  exact {
    rank := o.rank
    bound := o.bound
    bounded a _ := o.bounded a (Finset.mem_univ a)
    root_mem := Set.mem_univ _
    host_mem := Set.mem_univ _
    distinct := o.distinct
    root_first := o.root_first
    root_host := o.root_host
    symm := o.symm
    earlier a _ hak := by
      obtain ⟨b, _, hba, hr⟩ := o.earlier a (Finset.mem_univ a) hak
      exact ⟨b, Set.mem_univ _, hba, hr⟩
    later a _ hah := by
      obtain ⟨b, _, hab, hr⟩ := o.later a (Finset.mem_univ a) hah
      exact ⟨b, Set.mem_univ _, hab, hr⟩ }

theorem CycleOrderData.rank_injective {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) : Function.Injective c.order.rank := by
  intro a b hab
  have he : c.numbering.number ⟨a, Finset.mem_univ a⟩ =
      c.numbering.number ⟨b, Finset.mem_univ b⟩ := by
    apply Fin.ext
    simpa [CycleOrderData.order, BlockGeom.stOrder, BlockGeom.stRank] using hab
  exact congrArg Subtype.val (c.numbering.number.injective he)

/-- Eliminate the empty auxiliary-label summand without a dummy plate. -/
def originalOf : V ⊕ Fin 0 → V
  | .inl v => v
  | .inr w => Fin.elim0 w

theorem originalOf_injective :
    Function.Injective (originalOf : V ⊕ Fin 0 → V) := by
  intro p q hpq
  cases p with
  | inr w => exact Fin.elim0 w
  | inl a =>
    cases q with
    | inr w => exact Fin.elim0 w
    | inl b => exact congrArg Sum.inl hpq

def originalGraph (frame : EndpointFrame V) : LockComb.Digraph (V ⊕ Fin 0) :=
  fun p q => frame.graph.Adj (originalOf p) (originalOf q)

def CycleOrderData.partOrder {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) :
    LockComb.STOrder (originalGraph frame) Set.univ
      (Sum.inl K) (Sum.inl c.host) where
  rank p := c.order.rank (originalOf p)
  bound := c.order.bound
  bounded p _ := c.order.bounded _ (Set.mem_univ _)
  root_mem := Set.mem_univ _
  host_mem := Set.mem_univ _
  distinct := by
    intro he
    exact c.order.distinct (Sum.inl.inj he)
  root_first := c.order.root_first
  root_host := c.root_host
  symm := fun _ _ h => h.symm
  earlier p _ hp := by
    have hp' : originalOf p ≠ K := by
      intro he
      exact hp (originalOf_injective he)
    obtain ⟨v, _, hv, hr⟩ :=
      c.order.earlier (originalOf p) (Set.mem_univ _) hp'
    exact ⟨Sum.inl v, Set.mem_univ _, hv, hr⟩
  later p _ hp := by
    have hp' : originalOf p ≠ c.host := by
      intro he
      exact hp (originalOf_injective he)
    obtain ⟨v, _, hv, hr⟩ :=
      c.order.later (originalOf p) (Set.mem_univ _) hp'
    exact ⟨Sum.inl v, Set.mem_univ _, hv, hr⟩

theorem CycleOrderData.partRank_injective {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) : Function.Injective c.partOrder.rank := by
  intro p q hpq
  exact originalOf_injective (c.rank_injective hpq)

def CycleOrderData.rankLE {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) (p q : V ⊕ Fin 0) : Prop :=
  c.partOrder.rank p ≤ c.partOrder.rank q

instance CycleOrderData.rankLE_trans {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) : IsTrans (V ⊕ Fin 0) c.rankLE where
  trans _ _ _ := Nat.le_trans

instance CycleOrderData.rankLE_antisymm {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) : Std.Antisymm c.rankLE where
  antisymm _ _ hpq hqp := c.partRank_injective (Nat.le_antisymm hpq hqp)

instance CycleOrderData.rankLE_total {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) : Std.Total c.rankLE where
  total _ _ := Nat.le_total _ _

/-- The actual increasing st-order on all non-key parts, constructed by
sorting the finite set using the injective numbering rank. -/
def CycleOrderData.extractionOrder {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) : List (V ⊕ Fin 0) := by
  classical
  exact (Finset.univ \ {Sum.inl K}).sort c.rankLE

@[simp] theorem CycleOrderData.mem_extractionOrder
    {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K)
    (p : V ⊕ Fin 0) : p ∈ c.extractionOrder ↔ p ≠ Sum.inl K := by
  classical
  simp [CycleOrderData.extractionOrder]

theorem CycleOrderData.extractionOrder_nodup
    {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K) :
    c.extractionOrder.Nodup := by
  classical
  exact Finset.sort_nodup _ _

theorem CycleOrderData.extractionOrder_cover
    {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K) :
    c.extractionOrder.toFinset = Finset.univ \ {Sum.inl K} := by
  classical
  exact Finset.sort_toFinset _ _

theorem CycleOrderData.extractionOrder_ne_nil
    {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K) :
    c.extractionOrder ≠ [] := by
  intro he
  have hm := (c.mem_extractionOrder (Sum.inl c.host)).mpr c.partOrder.distinct
  simpa only [he, List.not_mem_nil] using hm

/-- Strict, rather than merely weak, rank ordering follows from Nodup and
the genuine numbering's injectivity. -/
theorem CycleOrderData.extractionOrder_pairwise
    {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K) :
    c.extractionOrder.Pairwise
      (fun p q => c.partOrder.rank p < c.partOrder.rank q) := by
  classical
  have hle : c.extractionOrder.Pairwise c.rankLE := Finset.pairwise_sort _ _
  have hne : c.extractionOrder.Pairwise (fun p q => p ≠ q) :=
    c.extractionOrder_nodup
  apply (hle.and hne).imp
  intro p q hpq
  have hweak : c.partOrder.rank p ≤ c.partOrder.rank q := hpq.1
  have hstrict : c.partOrder.rank p ≠ c.partOrder.rank q := by
    intro he
    exact hpq.2 (c.partRank_injective he)
  omega

/-! ## The two normal classes and their coordinate normalization -/

theorem normal_cover_by_adjacent_pair (frame : EndpointFrame V) {A B : Axis}
    (htwo : ∀ v, (frame.rectangle v).normal = A ∨ (frame.rectangle v).normal = B)
    {K H : V} (hKH : frame.graph.Adj K H) :
    ∀ v, (frame.rectangle v).normal = (frame.rectangle K).normal ∨
      (frame.rectangle v).normal = (frame.rectangle H).normal := by
  have hne := ((frame.adjacency K H).mp hKH).1
  intro v
  rcases htwo K with hK | hK <;>
    rcases htwo H with hH | hH <;>
    rcases htwo v with hv | hv <;> aesop

/-- Send the prescribed key's normal to X and the other normal to Y. -/
def normalizeXY (a b : Axis) : BlockAxisPerm.Symmetry where
  perm := (Equiv.swap a .x).trans (Equiv.swap ((Equiv.swap a .x) b) .y)
  flip _ := false

theorem normalizeXY_first (a b : Axis) (hab : a ≠ b) :
    (normalizeXY a b).perm a = .x := by
  have hbx : (Equiv.swap a Axis.x) b ≠ Axis.x := by
    intro he
    have he' : (Equiv.swap a Axis.x) b = (Equiv.swap a Axis.x) a := by
      simpa using he
    exact hab ((Equiv.swap a Axis.x).injective he').symm
  change (Equiv.swap ((Equiv.swap a Axis.x) b) Axis.y)
    ((Equiv.swap a Axis.x) a) = Axis.x
  rw [Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hbx) (by decide)

theorem normalizeXY_second (a b : Axis) : (normalizeXY a b).perm b = .y := by
  simp [normalizeXY]

def isKeyClass (frame : EndpointFrame V) (K : V) (v : V) : Bool :=
  decide ((frame.rectangle v).normal = (frame.rectangle K).normal)

theorem isKeyClass_adj_ne (frame : EndpointFrame V) {K H : V}
    (hcover : ∀ v,
      (frame.rectangle v).normal = (frame.rectangle K).normal ∨
      (frame.rectangle v).normal = (frame.rectangle H).normal)
    {u v : V} (huv : frame.graph.Adj u v) :
    isKeyClass frame K u ≠ isKeyClass frame K v := by
  have hne := ((frame.adjacency u v).mp huv).1
  by_cases hu : (frame.rectangle u).normal = (frame.rectangle K).normal
  · by_cases hv : (frame.rectangle v).normal = (frame.rectangle K).normal
    · exact (hne (hu.trans hv.symm)).elim
    · simp [isKeyClass, hu, hv]
  · by_cases hv : (frame.rectangle v).normal = (frame.rectangle K).normal
    · simp [isKeyClass, hu, hv]
    · have huH := (hcover u).resolve_left hu
      have hvH := (hcover v).resolve_left hv
      exact (hne (huH.trans hvH.symm)).elim

theorem normalized_normals (frame : EndpointFrame V) {A B : Axis}
    (htwo : ∀ v, (frame.rectangle v).normal = A ∨ (frame.rectangle v).normal = B)
    {K H : V} (hKH : frame.graph.Adj K H) :
    let s := normalizeXY (frame.rectangle K).normal (frame.rectangle H).normal
    ((BlockAxisPerm.mapFrame s frame).rectangle K).normal = .x ∧
      ∀ v, ((BlockAxisPerm.mapFrame s frame).rectangle v).normal = .x ∨
        ((BlockAxisPerm.mapFrame s frame).rectangle v).normal = .y := by
  dsimp only
  have hne := ((frame.adjacency K H).mp hKH).1
  refine ⟨normalizeXY_first _ _ hne, ?_⟩
  intro v
  rcases normal_cover_by_adjacent_pair frame htwo hKH v with hv | hv
  · left
    change (normalizeXY _ _).perm (frame.rectangle v).normal = .x
    rw [hv]
    exact normalizeXY_first _ _ hne
  · right
    change (normalizeXY _ _).perm (frame.rectangle v).normal = .y
    rw [hv]
    exact normalizeXY_second _ _

/-! ## Raw profiles and explicit geometric obligations -/

def originalPlate (frame : EndpointFrame V) (h : ℝ) (hh : 0 < h)
    (profiles : V → Profile) (v : V) : Plate where
  normal := (frame.rectangle v).normal
  support := (frame.rectangle v).support
  halfThickness := h
  thickness_pos := hh
  profile := profiles v

def plates (frame : EndpointFrame V) (h : ℝ) (hh : 0 < h)
    (profiles : V → Profile) : V ⊕ Fin 0 → Plate :=
  Sum.elim (originalPlate frame h hh profiles) Fin.elim0

/-- Physical X-class predicate on the canonical frame. -/
def isX (frame : EndpointFrame V) (p : V ⊕ Fin 0) : Bool :=
  decide ((frame.rectangle (originalOf p)).normal = .x)

def StaticClear (ps : V ⊕ Fin 0 → Plate) : Prop :=
  ∀ p q, p ≠ q → ¬ Collision (ps p) (ps q) 0

def ExactContacts (frame : EndpointFrame V) (ps : V ⊕ Fin 0 → Plate) : Prop :=
  ∀ u v, u ≠ v →
    (frame.graph.Adj u v ↔ FaceContact (ps (Sum.inl u)) (ps (Sum.inl v)))

def NonedgeClear (frame : EndpointFrame V) (ps : V ⊕ Fin 0 → Plate) : Prop :=
  ∀ u v, u ≠ v → ¬ frame.graph.Adj u v →
    ¬ Touching (ps (Sum.inl u)) (ps (Sum.inl v))

def OrdinaryMasks {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) (ps : V ⊕ Fin 0 → Plate) : Prop :=
  ∀ p q, c.partOrder.Ordinary p q → F (ps p) (ps q) = {Dir.posZ}

def KeyMasks (frame : EndpointFrame V) (K : V) (ps : V ⊕ Fin 0 → Plate) : Prop :=
  ∀ q, originalGraph frame (Sum.inl K) q →
    F (ps (Sum.inl K)) (ps q) = {Dir.posX}

def KeyFrontClear (K : V) (ps : V ⊕ Fin 0 → Plate) : Prop :=
  ∀ q, q ≠ Sum.inl K → Disjoint (FrontRegion (ps (Sum.inl K)) .posX) (ps q).solid

/-- A geometric statement for EVERY increasing pair of non-key parts.
It includes nonedges, all points of the finite 12h lift, and the infinite tail. -/
def ExtractionClear {frame : EndpointFrame V} {K : V}
    (c : CycleOrderData frame K) (ps : V ⊕ Fin 0 → Plate) (h : ℝ) : Prop :=
  ∀ p q, p ≠ Sum.inl K → q ≠ Sum.inl K → c.partOrder.rank p < c.partOrder.rank q →
    (∀ t : ℝ, 0 ≤ t → t ≤ 12 * h →
      ¬ Collision (ps p) (ps q) (Dir.posZ.displacement t)) ∧
    (∀ t : ℝ, 0 ≤ t → ¬ Collision (ps p) (ps q)
      (Dir.posZ.displacement (12 * h) +
        (if isX frame p then Dir.posX else Dir.negX).displacement t))

/-- All edges, not only chosen earlier/later witnesses, have a real joint.
The numbering injectivity is essential to cover every ordinary graph edge. -/
theorem CycleOrderData.realJoint_of_masks
    {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K)
    (ps : V ⊕ Fin 0 → Plate) (hordinary : OrdinaryMasks c ps)
    (hroot : KeyMasks frame K ps) {p q : V ⊕ Fin 0}
    (hpq : originalGraph frame p q) : RealJoint (ps p) (ps q) := by
  by_cases hp : p = Sum.inl K
  · subst p
    exact BlockGeom.realJoint_of_singleton (hroot q hpq)
  by_cases hq : q = Sum.inl K
  · subst q
    have hm := hroot p hpq.symm
    have hm' : F (ps p) (ps (Sum.inl K)) = {Dir.negX} := by
      rw [F_reverse (ps (Sum.inl K)) (ps p), hm]
      simpa only [Finset.image_singleton] using
        (show ({-Dir.posX} : Finset Dir) = {Dir.negX} from rfl)
    exact BlockGeom.realJoint_of_singleton hm'
  have hne : p ≠ q := by
    intro he
    exact hpq.ne (congrArg originalOf he)
  have hrne : c.partOrder.rank p ≠ c.partOrder.rank q := by
    intro he
    exact hne (c.partRank_injective he)
  rcases lt_or_gt_of_ne hrne with hr | hr
  · apply BlockGeom.realJoint_of_singleton
    exact hordinary p q ⟨Set.mem_univ _, Set.mem_univ _, hp, hq, hpq, hr⟩
  · have hm := hordinary q p
      ⟨Set.mem_univ _, Set.mem_univ _, hq, hp, hpq.symm, hr⟩
    have hm' : F (ps p) (ps q) = {Dir.negZ} := by
      rw [F_reverse (ps q) (ps p), hm]
      simpa only [Finset.image_singleton] using
        (show ({-Dir.posZ} : Finset Dir) = {Dir.negZ} from rfl)
    exact BlockGeom.realJoint_of_singleton hm'

theorem CycleOrderData.localLock_of_masks
    {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K)
    (ps : V ⊕ Fin 0 → Plate) (hordinary : OrdinaryMasks c ps)
    (hroot : KeyMasks frame K ps) : Conj1.LocalLock ps {Sum.inl K} :=
  BlockTwoNormal.localLock_of_twoNormal_masks ps c.partOrder hordinary hroot

theorem CycleOrderData.separable_of_geometric_checks
    {frame : EndpointFrame V} {K : V} (c : CycleOrderData frame K)
    (ps : V ⊕ Fin 0 → Plate) (h : ℝ) (hh : 0 < h)
    (hstatic : StaticClear ps) (hfront : KeyFrontClear K ps)
    (hextract : ExtractionClear c ps h) : Separable ps Finset.univ := by
  apply BlockTwoNormal.separable_of_twoNormal_schedule ps (Sum.inl K)
    h hh (isX frame) c.extractionOrder c.extractionOrder_nodup
    c.extractionOrder_ne_nil c.extractionOrder_cover hstatic ⟨.posX, hfront⟩
  exact List.Pairwise.imp_of_mem
    (fun {p q} hp hq hr => hextract p q
      ((c.mem_extractionOrder p).mp hp) ((c.mem_extractionOrder q).mp hq) hr)
    c.extractionOrder_pairwise

/-- CONDITIONAL assembly of explicitly specified profiles.  The seven checks
refer to the same raw plate family.  No Design, lock, separation, order-existence,
or profile-existence conclusion is assumed.  The unconditional cycle-block
theorem must construct these profiles and prove each geometric check. -/
theorem exists_design_of_geometric_checks
    (frame : EndpointFrame V) (K : V) (c : CycleOrderData frame K)
    (h : ℝ) (hh : 0 < h) (profiles : V → Profile)
    (static_clear : StaticClear (plates frame h hh profiles))
    (exact_contacts : ExactContacts frame (plates frame h hh profiles))
    (nonedge_clear : NonedgeClear frame (plates frame h hh profiles))
    (ordinary_masks : OrdinaryMasks c (plates frame h hh profiles))
    (key_masks : KeyMasks frame K (plates frame h hh profiles))
    (key_front_clear : KeyFrontClear K (plates frame h hh profiles))
    (extraction_clear : ExtractionClear c (plates frame h hh profiles) h) :
    ∃ D : Design frame, D.numAux = 0 ∧ BlockAxisPerm.onlyOriginalKey D K := by
  let ps := plates frame h hh profiles
  have hHK : (Sum.inl c.host : V ⊕ Fin 0) ≠ Sum.inl K := by
    intro he
    exact c.root_host.ne (Sum.inl.inj he).symm
  have hhost : F (ps (Sum.inl K)) (ps (Sum.inl c.host)) = {Dir.posX} :=
    key_masks (Sum.inl c.host) c.root_host
  have hfree : FreeRays ps (Sum.inl K) = {Dir.posX} := by
    apply BlockTwoNormal.singleton_key_free ps hHK hhost
    · intro q hq
      exact static_clear (Sum.inl K) q hq.symm
    · exact key_front_clear
  have hhand : HandRule ps (Sum.inl K) := ⟨.posX, key_front_clear⟩
  let D : Design frame := {
    numAux := 0
    plate := ps
    h := h
    h_pos := hh
    common_thickness := by
      intro p
      cases p with
      | inl v => rfl
      | inr w => exact Fin.elim0 w
    original_normal := fun _ => rfl
    original_support := fun _ => rfl
    interior_disjoint := static_clear
    contacts := exact_contacts
    nonedges_disjoint := nonedge_clear
    real_joint := by
      intro u v huv
      exact c.realJoint_of_masks ps ordinary_masks key_masks
        (p := Sum.inl u) (q := Sum.inl v) huv
    hostLeft := fun w => Fin.elim0 w
    hostRight := fun w => Fin.elim0 w
    host_edge := fun w => Fin.elim0 w
    auxiliary_contact := fun w => Fin.elim0 w
    keys := {Sum.inl K}
    auxiliary_key := fun w => Fin.elim0 w
    unique_free := by
      intro k hk
      have he := Finset.mem_singleton.mp hk
      subst k
      rw [hfree]
      simp
    keys_nontouching := by
      intro k hk l hl hkl
      have hk' := Finset.mem_singleton.mp hk
      have hl' := Finset.mem_singleton.mp hl
      exact (hkl (hk'.trans hl'.symm)).elim
    hand_rule := by
      intro k hk
      have he := Finset.mem_singleton.mp hk
      subst k
      exact hhand
    separable := c.separable_of_geometric_checks ps h hh static_clear
      key_front_clear extraction_clear
    locked := c.localLock_of_masks ps ordinary_masks key_masks }
  refine ⟨D, rfl, ?_⟩
  change ∀ p : V ⊕ Fin 0,
    p ∈ ({Sum.inl K} : Finset (V ⊕ Fin 0)) ↔ p = Sum.inl K
  simp

#print axioms exists_cycleOrderData
#print axioms CycleOrderData.extractionOrder_pairwise
#print axioms normalized_normals
#print axioms CycleOrderData.realJoint_of_masks
#print axioms exists_design_of_geometric_checks

end
end BlockTwoNormalCycle
end Conj1
