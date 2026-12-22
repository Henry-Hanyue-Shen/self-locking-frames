import Conj1.LetterAForestBridgeSelection
import Conj1.LetterARectilinearBridgePorted
import Conj1.LetterAForestTipsPreserve

/- -/

noncomputable section

namespace Conj1.LetterA.Forest

variable {A K : Type*} [Fintype A] [Fintype K]
  {I : K → ObstacleInterval} {J : ∀ k, ContactInterval (I k)}

structure MergePatch (F : PortedForest A K I J) (a b : A) where
  profile : Profile
  added : Set PlanePoint
  added_compact : IsCompact added
  carrier : profile.carrier = ((F.profile a).carrier ∪ added) ∪ (F.profile b).carrier
  ambient : PlanePoint ≃ₜ PlanePoint
  image : ambient '' (F.profile a).carrier = profile.carrier
  port : UpperPort profile
  terminal : port.terminal = (F.port b).terminal
  axis : port.axis = (F.port b).axis
  guard_subset : port.guard.closed ⊆ (F.port b).guard.closed
  added_obstacle : ∀ k, Disjoint added (I k).carrier
  added_other : ∀ c, c ≠ a → c ≠ b → Disjoint added (F.profile c).carrier
  added_guard : ∀ c, c ≠ a → c ≠ b → Disjoint added (F.port c).guard.closed

namespace PortedForest

theorem exists_merge_patch (F : PortedForest A K I J) (C : Fin 2 → Finset ℝ)
    (a b : A) (hab : a ≠ b) (hb : (F.profile b).carrier = (F.port b).terminal.closed) :
    Nonempty (MergePatch F a b) := by
  classical
  obtain ⟨route⟩ := F.select_bridge C a b hab hb
  have hQT : Disjoint (F.profile a).carrier (F.port b).guard.closed :=
    (F.guard_other b a (Ne.symm hab)).symm
  have hQt : Disjoint (F.profile a).carrier (F.port b).terminal.closed := by
    rw [← hb]
    exact F.disjoint a b hab
  obtain ⟨δ, hδ, hrealize⟩ := route.realize_ported_profile (F.port a) (F.port b).terminal
    (F.port b).guard (F.port b).axis Set.subset_union_left Set.Subset.rfl
    (interior_mono (F.port b).collar_in_terminal) (F.port b).past_face hQT hQt (F.simple a)
  obtain ⟨p, hp, hs, ⟨H, him⟩, ⟨tube⟩, port, ht, hj, hE, hguard⟩ := hrealize δ hδ le_rfl
  let added := Rectilinear.tubeCarrier δ hδ route.x route.vertices
  have haddO : Disjoint added (F.bridgeObstacles a b) := by
    apply Set.disjoint_left.mpr
    intro x hx hO
    apply tube.contained ?_ hO
    rwa [tube.carrier]
  refine ⟨⟨p, added, Rectilinear.tubeCarrier_compact δ hδ route.x route.vertices,
    ?_, H, him, port, ht, hj, (fun x hx => interior_subset (hguard hx)), ?_, ?_, ?_⟩⟩
  · rw [hb]
    exact hp
  · intro k
    apply haddO.mono_right
    intro x hx
    exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩))
  · intro c hca hcb
    apply haddO.mono_right
    intro x hx
    exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, Or.inl hx⟩))
  · intro c hca hcb
    apply haddO.mono_right
    intro x hx
    exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, Or.inr hx⟩))

end PortedForest

namespace MergePatch

variable {F : PortedForest A K I J} {a b : A} (P : MergePatch F a b)

theorem simple : IsSimpleProfile P.profile := simple_of_ambient_image _ _ P.ambient P.image (F.simple a)

def chart : PlanePoint ≃ₜ PlanePoint := P.ambient.symm.trans (F.chart a)

theorem chart_carrier : P.profile.carrier = Detour.ambientBall P.chart 1 :=
  ambient_chart_of_image _ _ _ _ (F.chart_carrier a) P.image

theorem disjoint_other (c : A) (hca : c ≠ a) (hcb : c ≠ b) :
    Disjoint P.profile.carrier (F.profile c).carrier := by
  rw [P.carrier]
  exact ((F.disjoint a c (Ne.symm hca)).union_left (P.added_other c hca hcb)).union_left
    (F.disjoint b c (Ne.symm hcb))

theorem other_guard_disjoint (c : A) (hca : c ≠ a) (hcb : c ≠ b) :
    Disjoint (F.port c).guard.closed P.profile.carrier := by
  rw [P.carrier]
  exact ((F.guard_other c a hca).union_right (P.added_guard c hca hcb).symm).union_right
    (F.guard_other c b hcb)

theorem guard_disjoint_other (c : A) (hcb : c ≠ b) :
    Disjoint P.port.guard.closed (F.profile c).carrier :=
  (F.guard_other b c (Ne.symm hcb)).mono_left P.guard_subset

theorem guard_disjoint_guard (c : A) (hcb : c ≠ b) :
    Disjoint P.port.guard.closed (F.port c).guard.closed :=
  (F.guards_disjoint b c (Ne.symm hcb)).mono_left P.guard_subset

theorem guard_disjoint_interval (k : K) : Disjoint P.port.guard.closed (I k).carrier :=
  (F.guard_interval b k).mono_left P.guard_subset

theorem avoids_other (k : K) (ha : F.owner k ≠ some a) (hb : F.owner k ≠ some b) :
    Disjoint P.profile.carrier (I k).carrier := by
  rw [P.carrier]
  exact ((F.avoids a k ha).union_left (P.added_obstacle k)).union_left (F.avoids b k hb)

theorem assigned_source (hab : a ≠ b) (k : K) (ha : F.owner k = some a) :
    P.profile.carrier ∩ (I k).carrier = (J k).carrier := by
  have hb : F.owner k ≠ some b := by rw [ha]; exact fun h => hab (Option.some.inj h)
  rw [P.carrier, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
    Set.disjoint_iff_inter_eq_empty.mp (P.added_obstacle k),
    Set.disjoint_iff_inter_eq_empty.mp (F.avoids b k hb), Set.union_empty, Set.union_empty]
  exact F.assigned a k ha

theorem assigned_target (hab : a ≠ b) (k : K) (hb : F.owner k = some b) :
    P.profile.carrier ∩ (I k).carrier = (J k).carrier := by
  have ha : F.owner k ≠ some a := by rw [hb]; exact fun h => hab (Option.some.inj h).symm
  rw [P.carrier, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
    Set.disjoint_iff_inter_eq_empty.mp (P.added_obstacle k),
    Set.disjoint_iff_inter_eq_empty.mp (F.avoids a k ha), Set.union_empty, Set.empty_union]
  exact F.assigned b k hb

theorem tip_source (hab : a ≠ b) (k : K) (ha : F.owner k = some a) :
    ∃ Z : LeafTipZone P.profile (I k) (J k),
      Z.window.closed ⊆ (F.tip a k ha).window.closed := by
  have hb : F.owner k ≠ some b := by rw [ha]; exact fun h => hab (Option.some.inj h)
  have hJ : (J k).carrier ⊆ (I k).carrier := by
    rw [← F.assigned a k ha]
    exact Set.inter_subset_right
  have hd : Disjoint (J k).carrier (P.added ∪ (F.profile b).carrier) :=
    ((P.added_obstacle k).symm.union_right (F.avoids b k hb).symm).mono_left hJ
  apply (F.tip a k ha).exists_after_union (P.added ∪ (F.profile b).carrier)
    (P.added_compact.isClosed.union (BlockTwoNormalCycle.profileSet_compact (F.profile b).rectangles).isClosed) hd
  rw [P.carrier, Set.union_assoc]

theorem tip_target (hab : a ≠ b) (k : K) (hb : F.owner k = some b) :
    ∃ Z : LeafTipZone P.profile (I k) (J k),
      Z.window.closed ⊆ (F.tip b k hb).window.closed := by
  have ha : F.owner k ≠ some a := by rw [hb]; exact fun h => hab (Option.some.inj h).symm
  have hJ : (J k).carrier ⊆ (I k).carrier := by
    rw [← F.assigned b k hb]
    exact Set.inter_subset_right
  have hd : Disjoint (J k).carrier ((F.profile a).carrier ∪ P.added) :=
    ((F.avoids a k ha).symm.union_right (P.added_obstacle k).symm).mono_left hJ
  apply (F.tip b k hb).exists_after_union ((F.profile a).carrier ∪ P.added)
    ((BlockTwoNormalCycle.profileSet_compact (F.profile a).rectangles).isClosed.union P.added_compact.isClosed) hd
  rw [P.carrier, Set.union_comm]

#print axioms chart_carrier
#print axioms disjoint_other
#print axioms tip_source
#print axioms tip_target

end MergePatch

#print axioms PortedForest.exists_merge_patch

end Conj1.LetterA.Forest

end
