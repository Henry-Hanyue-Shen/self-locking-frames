import Conj1.LetterALeafSystem
import Conj1.LetterABoxGuards

/-! Actual mutually disjoint contact boxes and compatible planar tip windows.
Receiver neighborhoods are open in projected coordinates, hence contain
uniform coordinate boxes around the entire contact segment. -/
noncomputable section
namespace Conj1.LetterA

theorem continuous_axisProject (a : Axis) : Continuous a.project := by
  apply continuous_pi
  intro j
  exact continuous_apply (a.tangent j)

namespace Forest

theorem tipInnerWindow_open {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}
    (Z : LeafTipZone q I J) : IsOpen (TipInnerWindow Z) := by
  exact (isOpen_lt (((continuous_apply I.axis).sub continuous_const).abs) continuous_const).inter
    ((isOpen_lt continuous_const (continuous_apply (Trace.other I.axis))).inter
      (isOpen_lt (continuous_apply (Trace.other I.axis)) continuous_const))

theorem tip_in_innerWindow {q : Profile} {I : ObstacleInterval} {J : ContactInterval I}
    (Z : LeafTipZone q I J) : J.carrier ⊆ TipInnerWindow Z := by
  intro p hp
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.1, sub_self, abs_zero]
    linarith [Z.depth_pos]
  · linarith [hp.2.1, Z.margin_pos]
  · linarith [hp.2.2, Z.margin_pos]

end Forest
namespace ContactLeaf
variable {V : Type*} {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {r : ZeroRepresentation G χ s} {e : OrderedEdge G χ} (L : ContactLeaf r e)

def shrink (ε : ℝ) (hε : 0 < ε) : ContactLeaf r e :=
  { L with zone := L.zone.shrink ε hε }

def localRegion : Set Point :=
  ((χ e.val.1).project ⁻¹' interior (r.profile e.val.1).carrier) ∩
    ((χ e.val.2).project ⁻¹' Forest.TipInnerWindow L.zone)

theorem localRegion_open : IsOpen L.localRegion :=
  (isOpen_interior.preimage (continuous_axisProject _)).inter
    ((Forest.tipInnerWindow_open L.zone).preimage (continuous_axisProject _))

theorem contact_in_localRegion : r.edgeContact e ⊆ L.localRegion := by
  intro p hp
  refine ⟨(L.contact_receiver hp).2, ?_⟩
  apply Forest.tip_in_innerWindow L.zone
  rw [← L.projected_contact]
  exact Set.mem_image_of_mem _ hp

theorem local_box : ∃ ε : ℝ, 0 < ε ∧ BoxGuard.closed L.segment.box ε ⊆ L.localRegion := by
  apply BoxGuard.small_inside _ L.localRegion_open
  intro p hp
  apply L.contact_in_localRegion
  rw [L.exact_contact]
  exact hp

end ContactLeaf

structure GuardedLeafSystem {V : Type*} {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (r : ZeroRepresentation G χ s) where
  leaf : LeafSystem r
  width : ℝ
  positive : 0 < width
  disjoint : ∀ e f, e ≠ f →
    Disjoint (BoxGuard.closed (leaf e).segment.box width)
      (BoxGuard.closed (leaf f).segment.box width)
  window_inside : ∀ e, planeLift (χ e.val.2) (s e.val.2) '' (leaf e).zone.window.closed ⊆
    BoxGuard.opened (leaf e).segment.box width

theorem exists_guardedLeafSystem {V : Type*} [Fintype V]
    {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
    (r : ZeroRepresentation G χ s) (L : LeafSystem r) : Nonempty (GuardedLeafSystem r) := by
  classical
  have hsep (e f : OrderedEdge G χ) (hef : e ≠ f) :
      Disjoint (L e).segment.box.closed (L f).segment.box.closed := by
    have he : (L e).segment.box.closed = r.edgeContact e := (L e).exact_contact.symm
    have hf : (L f).segment.box.closed = r.edgeContact f := (L f).exact_contact.symm
    rw [he, hf]
    exact r.edgeContact_pairwise e f hef
  obtain ⟨γ, hγ, hdisj⟩ := BoxGuard.finite_disjoint (fun e => (L e).segment.box) hsep
  have hx (e : OrderedEdge G χ) := (L e).shrink_inside
    (BoxGuard.opened (L e).segment.box γ) (BoxGuard.isOpen _ _) (by
      rw [(L e).exact_contact]
      exact BoxGuard.contains _ hγ)
  choose d hd hsub using hx
  obtain ⟨ε, hε, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  exact ⟨{
    leaf := fun e => (L e).shrink ε hε
    width := γ
    positive := hγ
    disjoint := hdisj
    window_inside := fun e => hsub e ε hε (hmin e) }⟩

namespace GuardedLeafSystem
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {r : ZeroRepresentation G χ s} (B : GuardedLeafSystem r)

theorem local_box_width : ∃ η : ℝ, 0 < η ∧ η < B.width ∧
    ∀ e, BoxGuard.closed (B.leaf e).segment.box η ⊆ (B.leaf e).localRegion := by
  classical
  choose d hd hsub using (fun e => (B.leaf e).local_box)
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  let η := min δ B.width / 2
  have hη : 0 < η := by dsimp [η]; exact div_pos (lt_min hδ B.positive) (by norm_num)
  refine ⟨η, hη, ?_, ?_⟩
  · have hm := min_le_right δ B.width
    dsimp [η]
    linarith [B.positive]
  · intro e
    apply Set.Subset.trans _ (hsub e)
    apply BoxGuard.closed_mono
    have hm := (min_le_left δ B.width).trans (hmin e)
    dsimp [η]
    linarith [lt_min hδ B.positive]

end GuardedLeafSystem
#print axioms exists_guardedLeafSystem
#print axioms GuardedLeafSystem.local_box_width
end Conj1.LetterA
end
