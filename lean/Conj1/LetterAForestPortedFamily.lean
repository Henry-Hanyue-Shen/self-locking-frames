import Conj1.LetterAForestPorts
import Conj1.LetterAForestComplement
import Conj1.LetterAIntervalsAttachmentZones

/-! A geometric finite forest invariant with actual individual ambient disk
charts and narrow free ports. Inflating all guards is proved to preserve
the controlled forest, giving the connected open exterior used for routing. -/

noncomputable section

namespace Conj1.LetterA.Forest

structure PortedForest (A K : Type*) [Fintype A] [Fintype K]
    (I : K → ObstacleInterval) (J : ∀ k, ContactInterval (I k)) where
  profile : A → Profile
  chart : A → PlanePoint ≃ₜ PlanePoint
  chart_carrier : ∀ a, (profile a).carrier = Detour.ambientBall (chart a) 1
  port : ∀ a, UpperPort (profile a)
  owner : K → Option A
  disjoint : ∀ a b, a ≠ b → Disjoint (profile a).carrier (profile b).carrier
  intervals_disjoint : ∀ i k, i ≠ k → Disjoint (I i).carrier (I k).carrier
  assigned : ∀ a k, owner k = some a → (profile a).carrier ∩ (I k).carrier = (J k).carrier
  avoids : ∀ a k, owner k ≠ some a → Disjoint (profile a).carrier (I k).carrier
  tip : ∀ a k, owner k = some a → LeafTipZone (profile a) (I k) (J k)
  guards_disjoint : ∀ a b, a ≠ b → Disjoint (port a).guard.closed (port b).guard.closed
  guard_other : ∀ a b, a ≠ b → Disjoint (port a).guard.closed (profile b).carrier
  guard_interval : ∀ a k, Disjoint (port a).guard.closed (I k).carrier
  guard_tip : ∀ a b k (hk : owner k = some b),
    Disjoint (port a).guard.closed (tip b k hk).window.closed

namespace PortedForest

variable {A K : Type*} [Fintype A] [Fintype K]
  {I : K → ObstacleInterval} {J : ∀ k, ContactInterval (I k)}

def material (F : PortedForest A K I J) : Set PlanePoint :=
  (⋃ a, (F.profile a).carrier) ∪ (⋃ k, (I k).carrier)

def guardedMaterial (F : PortedForest A K I J) : Set PlanePoint :=
  (⋃ a, (F.profile a).carrier ∪ (F.port a).guard.closed) ∪ (⋃ k, (I k).carrier)

theorem simple (F : PortedForest A K I J) (a : A) : IsSimpleProfile (F.profile a) :=
  simple_of_ambient_chart (F.profile a) (F.chart a) (F.chart_carrier a)

theorem material_compact (F : PortedForest A K I J) : IsCompact F.material :=
  (isCompact_iUnion (fun a => BlockTwoNormalCycle.profileSet_compact (F.profile a).rectangles)).union
    (isCompact_iUnion (fun k => closedBox_compact (I k).box))

theorem guardedMaterial_compact (F : PortedForest A K I J) : IsCompact F.guardedMaterial :=
  (isCompact_iUnion (fun a => (BlockTwoNormalCycle.profileSet_compact (F.profile a).rectangles).union
    (Leaf.rect_compact (F.port a).guard))).union
    (isCompact_iUnion (fun k => closedBox_compact (I k).box))

theorem complement_pathConnected (F : PortedForest A K I J) : IsPathConnected F.materialᶜ :=
  controlledForest_complement_pathConnected F.profile F.chart F.chart_carrier I J F.owner
    F.disjoint F.intervals_disjoint F.avoids F.assigned F.tip

/-- Every guard is attached through its actual narrow collar. The enlarged
profiles still have the original exact interval contacts and literal leaf
windows, so their common exterior is path-connected without a new premise. -/
theorem guarded_complement_pathConnected (F : PortedForest A K I J) :
    IsPathConnected F.guardedMaterialᶜ := by
  choose p H him hp using (fun a => (F.port a).inflate)
  let e : A → PlanePoint ≃ₜ PlanePoint := fun a => (H a).symm.trans (F.chart a)
  have he : ∀ a, (p a).carrier = Detour.ambientBall (e a) 1 :=
    fun a => ambient_chart_of_image (F.profile a) (p a) (F.chart a) (H a) (F.chart_carrier a) (him a)
  have hpp : ∀ a b, a ≠ b → Disjoint (p a).carrier (p b).carrier := by
    intro a b hab
    rw [hp a, hp b]
    apply Set.disjoint_left.mpr
    rintro x (hxa | hxa) (hxb | hxb)
    · exact Set.disjoint_left.mp (F.disjoint a b hab) hxa hxb
    · exact Set.disjoint_left.mp (F.guard_other b a (Ne.symm hab)) hxb hxa
    · exact Set.disjoint_left.mp (F.guard_other a b hab) hxa hxb
    · exact Set.disjoint_left.mp (F.guards_disjoint a b hab) hxa hxb
  have havoid : ∀ a k, F.owner k ≠ some a → Disjoint (p a).carrier (I k).carrier := by
    intro a k hk
    rw [hp a]
    exact (F.avoids a k hk).union_left (F.guard_interval a k)
  have hcontact : ∀ a k, F.owner k = some a → (p a).carrier ∩ (I k).carrier = (J k).carrier := by
    intro a k hk
    rw [hp a, Set.union_inter_distrib_right, Set.disjoint_iff_inter_eq_empty.mp (F.guard_interval a k),
      Set.union_empty]
    exact F.assigned a k hk
  let tip : ∀ a k, F.owner k = some a → LeafTipZone (p a) (I k) (J k) :=
    fun a k hk => (F.tip a k hk).transfer_union (p a) (F.port a).guard.closed (hp a)
      (F.guard_tip a a k hk).symm
  have hc := controlledForest_complement_pathConnected p e he I J F.owner hpp
    F.intervals_disjoint havoid hcontact tip
  have hmat : (⋃ a, (p a).carrier) ∪ (⋃ k, (I k).carrier) = F.guardedMaterial := by
    simp only [guardedMaterial, hp]
  rwa [hmat] at hc

theorem guarded_complement_isOpen (F : PortedForest A K I J) : IsOpen F.guardedMaterialᶜ :=
  F.guardedMaterial_compact.isClosed.isOpen_compl

#print axioms guarded_complement_pathConnected

end PortedForest

end Conj1.LetterA.Forest

end
