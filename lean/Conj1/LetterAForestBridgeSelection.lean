import Conj1.LetterAForestPortedFamily
import Conj1.LetterARectilinearBridgeGuarded

/-! Unconditional selection of the actual generic pinned route from the
ported-forest invariant. The target is an untouched rectangle seed. -/

noncomputable section

namespace Conj1.LetterA.Forest

theorem rect_interior_nonempty (r : Rect) : (interior r.closed).Nonempty := by
  refine ⟨fun k => (r.lo k + r.hi k) / 2, ?_⟩
  rw [GlueGeom.rect_interior_eq_pi]
  intro k _
  constructor <;> linarith [r.positive k]

namespace PortedForest

variable {A K : Type*} [Fintype A] [Fintype K]
  {I : K → ObstacleInterval} {J : ∀ k, ContactInterval (I k)}

def bridgeObstacles (F : PortedForest A K I J) (a b : A) : Set PlanePoint :=
  (F.port a).remainder ∪
    ((⋃ c : {c : A // c ≠ a ∧ c ≠ b}, (F.profile c.val).carrier ∪ (F.port c.val).guard.closed) ∪
      (⋃ k, (I k).carrier))

theorem bridgeObstacles_closed (F : PortedForest A K I J) (a b : A) :
    IsClosed (F.bridgeObstacles a b) := by
  classical
  exact (F.port a).remainder_closed.union
    (((isCompact_iUnion (fun c : {c : A // c ≠ a ∧ c ≠ b} =>
      (BlockTwoNormalCycle.profileSet_compact (F.profile c.val).rectangles).union
        (Leaf.rect_compact (F.port c.val).guard))).union
      (isCompact_iUnion (fun k => closedBox_compact (I k).box))).isClosed)

theorem bridge_source_free (F : PortedForest A K I J) (a b : A) (hab : a ≠ b)
    (hb : (F.profile b).carrier = (F.port b).terminal.closed) :
    Disjoint (F.port a).guard.closed
      ((F.port b).terminal.closed ∪ (F.port b).guard.closed ∪ F.bridgeObstacles a b) := by
  apply Set.disjoint_left.mpr
  rintro x hx ((ht | hg) | hE | hrest)
  · exact Set.disjoint_left.mp (F.guard_other a b hab) hx (hb.symm ▸ ht)
  · exact Set.disjoint_left.mp (F.guards_disjoint a b hab) hx hg
  · exact Set.disjoint_left.mp (F.port a).free hx hE
  · rcases hrest with hrest | hi
    · obtain ⟨c, hc | hc⟩ := Set.mem_iUnion.mp hrest
      · exact Set.disjoint_left.mp (F.guard_other a c.val (Ne.symm c.property.1)) hx hc
      · exact Set.disjoint_left.mp (F.guards_disjoint a c.val (Ne.symm c.property.1)) hx hc
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
      exact Set.disjoint_left.mp (F.guard_interval a k) hx hk

theorem bridge_target_free (F : PortedForest A K I J) (a b : A) (hab : a ≠ b) :
    Disjoint (F.port b).guard.closed
      ((F.port a).terminal.closed ∪ (F.port a).guard.closed ∪ F.bridgeObstacles a b) := by
  apply Set.disjoint_left.mpr
  rintro x hx ((ht | hg) | hE | hrest)
  · apply Set.disjoint_left.mp (F.guard_other b a (Ne.symm hab)) hx
    rw [(F.port a).carrier]
    exact Or.inl ht
  · exact Set.disjoint_left.mp (F.guards_disjoint b a (Ne.symm hab)) hx hg
  · apply Set.disjoint_left.mp (F.guard_other b a (Ne.symm hab)) hx
    rw [(F.port a).carrier]
    exact Or.inr hE
  · rcases hrest with hrest | hi
    · obtain ⟨c, hc | hc⟩ := Set.mem_iUnion.mp hrest
      · exact Set.disjoint_left.mp (F.guard_other b c.val (Ne.symm c.property.2)) hx hc
      · exact Set.disjoint_left.mp (F.guards_disjoint b c.val (Ne.symm c.property.2)) hx hc
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hi
      exact Set.disjoint_left.mp (F.guard_interval b k) hx hk

theorem bridge_material_eq (F : PortedForest A K I J) (a b : A) (hab : a ≠ b)
    (hb : (F.profile b).carrier = (F.port b).terminal.closed) :
    (F.port a).terminal.closed ∪ (F.port a).guard.closed ∪
      (F.port b).terminal.closed ∪ (F.port b).guard.closed ∪ F.bridgeObstacles a b =
      F.guardedMaterial := by
  classical
  ext x
  constructor
  · rintro ((((ha | hRa) | ht) | hRb) | hE | hrest)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨a, Or.inl (by rw [(F.port a).carrier]; exact Or.inl ha)⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨a, Or.inr hRa⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨b, Or.inl (hb.symm ▸ ht)⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨b, Or.inr hRb⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨a, Or.inl (by rw [(F.port a).carrier]; exact Or.inr hE)⟩)
    · rcases hrest with hrest | hi
      · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hrest
        exact Or.inl (Set.mem_iUnion.mpr ⟨c.val, hc⟩)
      · exact Or.inr hi
  · rintro (hq | hi)
    · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hq
      by_cases hca : c = a
      · subst c
        rcases hc with hc | hc
        · rw [(F.port a).carrier] at hc
          rcases hc with ht | hE
          · exact Or.inl (Or.inl (Or.inl (Or.inl ht)))
          · exact Or.inr (Or.inl hE)
        · exact Or.inl (Or.inl (Or.inl (Or.inr hc)))
      · by_cases hcb : c = b
        · subst c
          rcases hc with hc | hc
          · exact Or.inl (Or.inl (Or.inr (hb ▸ hc)))
          · exact Or.inl (Or.inr hc)
        · exact Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, hc⟩)))
    · exact Or.inr (Or.inr (Or.inr hi))

theorem select_bridge (F : PortedForest A K I J) (C : Fin 2 → Finset ℝ)
    (a b : A) (hab : a ≠ b) (hb : (F.profile b).carrier = (F.port b).terminal.closed) :
    Nonempty (Rectilinear.GuardedBridge C (F.port a).terminal.closed (F.port a).guard
      (F.port b).terminal.closed (F.port b).guard (F.bridgeObstacles a b)
      (interior (F.port a).collar.closed) (interior (F.port b).collar.closed)
      (F.port a).axis (F.port b).axis) := by
  apply Rectilinear.construct_guarded_bridge C (F.port a).terminal.closed (F.port a).guard
    (F.port b).terminal.closed (F.port b).guard (F.bridgeObstacles a b)
    (interior (F.port a).collar.closed) (interior (F.port b).collar.closed)
    (F.port a).axis (F.port b).axis
    (Leaf.rect_compact _).isClosed (Leaf.rect_compact _).isClosed (F.bridgeObstacles_closed a b)
    (F.bridge_source_free a b hab hb) (F.bridge_target_free a b hab)
    (fun x hx => (hx _).2.trans (F.port a).past_face.le)
    (fun x hx => (hx _).2.trans (F.port b).past_face.le)
    isOpen_interior (rect_interior_nonempty _) (interior_mono (F.port a).collar_in_guard)
    isOpen_interior (rect_interior_nonempty _) (interior_mono (F.port b).collar_in_guard)
  unfold Rectilinear.guardedExterior
  rw [F.bridge_material_eq a b hab hb]
  exact F.guarded_complement_pathConnected.isConnected.isPreconnected

theorem bridge_profile_subset (F : PortedForest A K I J) (a b : A)
    (hb : (F.profile b).carrier = (F.port b).terminal.closed) (i : A) :
    (F.profile i).carrier ⊆
      ((F.port a).terminal.closed ∪ (F.port b).terminal.closed ∪ F.bridgeObstacles a b) := by
  classical
  intro x hx
  by_cases hia : i = a
  · subst i
    rw [(F.port a).carrier] at hx
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
  · by_cases hib : i = b
    · subst i
      exact Or.inl (Or.inr (hb ▸ hx))
    · exact Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hia, hib⟩, Or.inl hx⟩)))

#print axioms select_bridge

end PortedForest

end Conj1.LetterA.Forest

end
