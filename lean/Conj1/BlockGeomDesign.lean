import Mathlib
import Conj1.BlockGeomActualWindows
import Conj1.BlockGeomExactMasks
import Conj1.BlockGeomData
import Conj1.BlockGeomLock
import Conj1.Separation

/-!
# A complete conditional Design on the actual three-normal routed family

Only genuine routes, their geometric inequalities, an actual st-numbering and
the scalar support gap enter this construction. Every Design field is derived
for the same finalPlate family. Existence of routes satisfying these conditions
is an upstream obligation; this is not the unconditional block theorem.
-/

namespace Conj1
namespace BlockGeom

namespace ZeroAux

def originalOf {V : Type*} : V ⊕ Fin 0 → V
  | .inl v => v
  | .inr w => Fin.elim0 w

theorem originalOf_injective {V : Type*} :
    Function.Injective (originalOf : V ⊕ Fin 0 → V) := by
  intro p q hpq
  cases p with
  | inr w => exact Fin.elim0 w
  | inl a =>
    cases q with
    | inr w => exact Fin.elim0 w
    | inl b => exact congrArg Sum.inl hpq

/-- Reindex a recursive separation tree, retaining exactly its actual paths. -/
theorem pushSeparable {P Q : Type*} [DecidableEq P] [DecidableEq Q]
    {f : P → Q} (hf : Function.Injective f) {plates : Q → Plate} {U : Finset P}
    (h : Separable (fun p => plates (f p)) U) :
    Separable plates (U.image f) := by
  induction h with
  | singleton p => simpa using (Separable.singleton (plates := plates) (f p))
  | @split U S T hS hT hdisj hunion hmove _ _ ihS ihT =>
    apply Separable.split (S := S.image f) (T := T.image f)
    · obtain ⟨p, hp⟩ := hS
      exact ⟨f p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    · obtain ⟨q, hq⟩ := hT
      exact ⟨f q, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
    · apply Finset.disjoint_left.mpr
      intro q hqS hqT
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hqS
      obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hqT
      have hba : b = a := hf he
      subst b
      exact Finset.disjoint_left.mp hdisj ha hb
    · rw [← Finset.image_union, hunion]
    · obtain ⟨path, hpath⟩ := hmove
      refine ⟨path, ?_⟩
      intro p hp q hq u hu
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      exact hpath a ha b hb u hu
    · exact ihS
    · exact ihT

theorem separable {V : Type*} [Fintype V] [DecidableEq V]
    (plates : V → Plate) (h : Separable plates Finset.univ) :
    Separable (fun p : V ⊕ Fin 0 => plates (originalOf p)) Finset.univ := by
  have hpush := pushSeparable (f := (Sum.inl : V → V ⊕ Fin 0))
    (plates := fun p => plates (originalOf p)) Sum.inl_injective h
  have hu : (Finset.univ : Finset V).image (Sum.inl : V → V ⊕ Fin 0) =
      Finset.univ := by
    ext p
    cases p with
    | inl v => simp
    | inr w => exact Fin.elim0 w
  rwa [hu] at hpush

def liftOrder {V : Type*} {E : LockComb.Digraph V} {K H : V}
    (o : LockComb.STOrder E Set.univ K H) :
    LockComb.STOrder (fun p q : V ⊕ Fin 0 => E (originalOf p) (originalOf q))
      Set.univ (Sum.inl K) (Sum.inl H) where
  rank p := o.rank (originalOf p)
  bound := o.bound
  bounded p _ := o.bounded _ (Set.mem_univ _)
  root_mem := Set.mem_univ _
  host_mem := Set.mem_univ _
  distinct := fun he => o.distinct (Sum.inl.inj he)
  root_first := o.root_first
  root_host := o.root_host
  symm := fun _ _ he => o.symm _ _ he
  earlier p _ hp := by
    have hp' : originalOf p ≠ K := fun he => hp (originalOf_injective he)
    obtain ⟨v, _, hv, hr⟩ := o.earlier _ (Set.mem_univ _) hp'
    exact ⟨Sum.inl v, Set.mem_univ _, hv, hr⟩
  later p _ hp := by
    have hp' : originalOf p ≠ H := fun he => hp (originalOf_injective he)
    obtain ⟨v, _, hv, hr⟩ := o.later _ (Set.mem_univ _) hp'
    exact ⟨Sum.inl v, Set.mem_univ _, hv, hr⟩

end ZeroAux

namespace CapAssembly

noncomputable section

open BlockMotion

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Actual final material, with the empty auxiliary summand eliminated. -/
def Setup.partPlate (s : Setup frame) (routes : HostRoutes s) (p : V ⊕ Fin 0) : Plate :=
  s.finalPlate routes (ZeroAux.originalOf p)

def Setup.numberingOrder (s : Setup frame) {H : V}
    (o : STNumbering frame.graph Finset.univ s.key H) (hKH : frame.graph.Adj s.key H) :
    LockComb.STOrder frame.graph.Adj Set.univ s.key H := by
  let t := stOrder o hKH
  exact {
    rank := t.rank
    bound := t.bound
    bounded a _ := t.bounded a (Finset.mem_univ a)
    root_mem := Set.mem_univ _
    host_mem := Set.mem_univ _
    distinct := t.distinct
    root_first := t.root_first
    root_host := t.root_host
    symm := t.symm
    earlier a _ hak := by
      obtain ⟨b, _, hba, hr⟩ := t.earlier a (Finset.mem_univ a) hak
      exact ⟨b, Set.mem_univ _, hba, hr⟩
    later a _ hah := by
      obtain ⟨b, _, hab, hr⟩ := t.later a (Finset.mem_univ a) hah
      exact ⟨b, Set.mem_univ _, hab, hr⟩ }

/-- LockComb consumes only edge masks already proved for the actual family. -/
theorem Setup.partPlate_locked (s : Setup frame) (routes : HostRoutes s)
    (rho : ℝ) (cross : CrossRouteGeometry s routes)
    (margins : RouteFibreMargins s routes rho)
    (hXL : KeyXRouteLow s routes) (hYL : KeyYRouteLow s routes)
    {H : V} (o : STNumbering frame.graph Finset.univ s.key H)
    (hKH : frame.graph.Adj s.key H) (hrank : s.rank = stRank o)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    LocalLock (s.partPlate routes) {Sum.inl s.key} := by
  let t := ZeroAux.liftOrder (s.numberingOrder o hKH)
  apply originalKey_localLock t (s.partPlate routes)
    (fun p => axisColor (frame.rectangle (ZeroAux.originalOf p)).normal)
  · intro a b hab
    rcases hab with ⟨_, _, hak, hbk, hab, hr⟩
    have hak' : ZeroAux.originalOf a ≠ s.key :=
      fun he => hak (ZeroAux.originalOf_injective he)
    have hbk' : ZeroAux.originalOf b ≠ s.key :=
      fun he => hbk (ZeroAux.originalOf_injective he)
    have hr' : s.rank (ZeroAux.originalOf a) < s.rank (ZeroAux.originalOf b) := by
      rw [hrank]
      exact hr
    exact (s.final_ordinary_edge_mask routes rho cross margins hgap _ _ hak' hbk' hab hr').trans
      (congrArg (fun d : Dir => ({d} : Finset Dir)) (ordinaryDirection_eq_ray _))
  · intro a _ hka
    exact s.final_key_edge_mask routes (keyXRouteClear_of_low s routes hXL)
      (keyYRouteClear_of_low s routes hYL) hXL hYL _ hka

/- -/
def Setup.designFromRoutes (s : Setup frame) (routes : HostRoutes s)
    (rho : ℝ) (separation : ActualRouteSeparation s routes)
    (cross : CrossRouteGeometry s routes) (margins : RouteFibreMargins s routes rho)
    (hXL : KeyXRouteLow s routes) (hYL : KeyYRouteLow s routes)
    {H : V} (o : STNumbering frame.graph Finset.univ s.key H)
    (hKH : frame.graph.Adj s.key H) (hrank : s.rank = stRank o)
    (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) : Design frame := by
  classical
  have hinj : Function.Injective s.rank := by
    rw [hrank]
    exact stRank_univ_injective o
  have hX := keyXRouteClear_of_low s routes hXL
  have hY := keyYRouteClear_of_low s routes hYL
  have hsep : Separable (s.partPlate routes) Finset.univ :=
    ZeroAux.separable (s.finalPlate routes)
      (actual_block_separable_from_route_windows s routes rho cross margins hXL hYL hinj hgap)
  have hfree : FreeRays (s.partPlate routes) (Sum.inl s.key) = {Dir.posZ} := by
    apply freeRays_eq_singleton (s.partPlate routes) (H := Sum.inl H)
      (fun he => o.source_ne_sink (Sum.inl.inj he).symm)
      (s.final_key_edge_mask routes hX hY hXL hYL H hKH)
    intro q hq
    have hq' : ZeroAux.originalOf q ≠ s.key :=
      fun he => hq (ZeroAux.originalOf_injective he)
    exact s.final_key_direction_mem routes hX hY hXL hYL _ hq'
  exact {
    numAux := 0
    plate := s.partPlate routes
    h := s.h
    h_pos := s.hpos
    common_thickness := fun p => s.finalPlate_thickness routes (ZeroAux.originalOf p)
    original_normal := s.finalPlate_normal routes
    original_support := s.finalPlate_support routes
    interior_disjoint := fun p q hpq =>
      hsep.initial_interior_disjoint (Finset.mem_univ p) (Finset.mem_univ q) hpq
    contacts := s.finalPlate_contact_iff_actual routes separation
    nonedges_disjoint := s.finalPlate_nonedge_actual routes separation
    real_joint := s.final_edge_realJoint routes rho cross margins hX hY hXL hYL hinj hgap
    hostLeft := Fin.elim0
    hostRight := Fin.elim0
    host_edge := fun w => Fin.elim0 w
    auxiliary_contact := fun w => Fin.elim0 w
    keys := {Sum.inl s.key}
    auxiliary_key := fun w => Fin.elim0 w
    unique_free := by
      intro k hk
      rw [Finset.mem_singleton.mp hk, hfree]
      exact Finset.card_singleton _
    keys_nontouching := by
      intro k hk l hl hkl
      exact False.elim (hkl ((Finset.mem_singleton.mp hk).trans
        (Finset.mem_singleton.mp hl).symm))
    hand_rule := by
      intro k hk
      rw [Finset.mem_singleton.mp hk]
      refine ⟨Dir.posZ, ?_⟩
      intro q hq
      have hq' : ZeroAux.originalOf q ≠ s.key :=
        fun he => hq (ZeroAux.originalOf_injective he)
      exact actual_final_key_front s routes hX hY _ hq'
    separable := hsep
    locked := s.partPlate_locked routes rho cross margins hXL hYL o hKH hrank hgap }

variable (s : Setup frame) (routes : HostRoutes s) (rho : ℝ)
  (separation : ActualRouteSeparation s routes)
  (cross : CrossRouteGeometry s routes) (margins : RouteFibreMargins s routes rho)
  (hXL : KeyXRouteLow s routes) (hYL : KeyYRouteLow s routes)
  {H : V} (o : STNumbering frame.graph Finset.univ s.key H)
  (hKH : frame.graph.Adj s.key H) (hrank : s.rank = stRank o)
  (hgap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
    20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)

@[simp] theorem Setup.designFromRoutes_numAux :
    (s.designFromRoutes routes rho separation cross margins hXL hYL o hKH hrank hgap).numAux = 0 := rfl

@[simp] theorem Setup.designFromRoutes_plate (v : V) :
    (s.designFromRoutes routes rho separation cross margins hXL hYL o hKH hrank hgap).plate
      (Sum.inl v) = s.finalPlate routes v := rfl

@[simp] theorem Setup.designFromRoutes_keys :
    (s.designFromRoutes routes rho separation cross margins hXL hYL o hKH hrank hgap).keys =
      {Sum.inl s.key} := rfl

@[simp] theorem Setup.designFromRoutes_keyCount :
    (s.designFromRoutes routes rho separation cross margins hXL hYL o hKH hrank hgap).keyCount = 1 := by
  exact Finset.card_singleton _

#print axioms ZeroAux.pushSeparable
#print axioms Setup.partPlate_locked
#print axioms Setup.designFromRoutes
#print axioms Setup.designFromRoutes_plate
#print axioms Setup.designFromRoutes_keys
#print axioms Setup.designFromRoutes_keyCount

end
end CapAssembly
end BlockGeom
end Conj1
