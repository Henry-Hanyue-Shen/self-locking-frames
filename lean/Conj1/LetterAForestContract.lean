import Conj1.LetterAForestContractGeometry
import Conj1.LetterAContractIndex

/-! Full geometric forest contraction. The actual merge patch transports
both sets of assigned interval leaves and their protected local pictures. -/

noncomputable section

namespace Conj1.LetterA.Forest.MergePatch

attribute [local instance] Classical.propDecidable

variable {A K : Type*} [Fintype A] [Fintype K]
  {I : K → ObstacleInterval} {J : ∀ k, ContactInterval (I k)}
  {F : PortedForest A K I J} {a b : A} (P : MergePatch F a b)

def contractedOwner (_P : MergePatch F a b) (hab : a ≠ b) (k : K) : Option {c : A // c ≠ b} :=
  (F.owner k).map (contractIndex a b hab)

theorem contracted_assigned (hab : a ≠ b) (c : {c : A // c ≠ b}) (k : K)
    (hk : P.contractedOwner hab k = some c) :
    (P.contractedProfile c).carrier ∩ (I k).carrier = (J k).carrier := by
  have hh := (contractOwner_eq_iff a b hab F.owner k c).mp hk
  by_cases hc : c.val = a
  · simp [contractedProfile, hc]
    rcases hh with hh | ⟨_, hh⟩
    · rw [hc] at hh
      exact P.assigned_source hab k hh
    · exact P.assigned_target hab k hh
  · simp [contractedProfile, hc]
    rcases hh with hh | ⟨hca, _⟩
    · exact F.assigned c.val k hh
    · exact False.elim (hc hca)

theorem contracted_avoids (hab : a ≠ b) (c : {c : A // c ≠ b}) (k : K)
    (hk : P.contractedOwner hab k ≠ some c) :
    Disjoint (P.contractedProfile c).carrier (I k).carrier := by
  have hno : ¬ (F.owner k = some c.val ∨ (c.val = a ∧ F.owner k = some b)) :=
    fun hh => hk ((contractOwner_eq_iff a b hab F.owner k c).mpr hh)
  by_cases hc : c.val = a
  · simp [contractedProfile, hc]
    apply P.avoids_other k
    · intro hh
      apply hno
      left
      rwa [hc]
    · intro hh
      exact hno (Or.inr ⟨hc, hh⟩)
  · simp [contractedProfile, hc]
    exact F.avoids c.val k (fun hh => hno (Or.inl hh))

theorem contracted_tip_data (hab : a ≠ b) (c : {c : A // c ≠ b}) (k : K)
    (hk : P.contractedOwner hab k = some c) :
    ∃ Z : LeafTipZone (P.contractedProfile c) (I k) (J k),
      ∃ d : A, ∃ hd : F.owner k = some d, Z.window.closed ⊆ (F.tip d k hd).window.closed := by
  have hh := (contractOwner_eq_iff a b hab F.owner k c).mp hk
  by_cases hc : c.val = a
  · have he : (P.contractedProfile c).carrier = P.profile.carrier := by simp [contractedProfile, hc]
    rcases hh with hh | ⟨_, hh⟩
    · rw [hc] at hh
      obtain ⟨Z, hZ⟩ := P.tip_source hab k hh
      exact ⟨Z.reprofile _ he, a, hh, hZ⟩
    · obtain ⟨Z, hZ⟩ := P.tip_target hab k hh
      exact ⟨Z.reprofile _ he, b, hh, hZ⟩
  · have he : (P.contractedProfile c).carrier = (F.profile c.val).carrier := by simp [contractedProfile, hc]
    rcases hh with hh | ⟨hca, _⟩
    · exact ⟨(F.tip c.val k hh).reprofile _ he, c.val, hh, Set.Subset.rfl⟩
    · exact False.elim (hc hca)

def contractedTip (hab : a ≠ b) (c : {c : A // c ≠ b}) (k : K)
    (hk : P.contractedOwner hab k = some c) :
    LeafTipZone (P.contractedProfile c) (I k) (J k) :=
  Classical.choose (P.contracted_tip_data hab c k hk)

theorem contracted_tip_origin (hab : a ≠ b) (c : {c : A // c ≠ b}) (k : K)
    (hk : P.contractedOwner hab k = some c) :
    ∃ d : A, ∃ hd : F.owner k = some d,
      (P.contractedTip hab c k hk).window.closed ⊆ (F.tip d k hd).window.closed :=
  Classical.choose_spec (P.contracted_tip_data hab c k hk)

def contract (hab : a ≠ b) : PortedForest {c : A // c ≠ b} K I J where
  profile := P.contractedProfile
  chart := P.contractedChart
  chart_carrier := P.contracted_chart_carrier
  port := P.contractedPort
  owner := P.contractedOwner hab
  disjoint := P.contracted_disjoint
  intervals_disjoint := F.intervals_disjoint
  assigned := P.contracted_assigned hab
  avoids := P.contracted_avoids hab
  tip := P.contractedTip hab
  guards_disjoint := P.contracted_guards_disjoint
  guard_other := P.contracted_guard_other
  guard_interval := P.contracted_guard_interval
  guard_tip c d k hk := by
    obtain ⟨g, hguard⟩ := P.contracted_guard_origin c
    obtain ⟨i, hi, htip⟩ := P.contracted_tip_origin hab d k hk
    exact (F.guard_tip g i k hi).mono hguard htip

theorem contract_profile_contains (hab : a ≠ b) (i : A) :
    (F.profile i).carrier ⊆ ((P.contract hab).profile (contractIndex a b hab i)).carrier := by
  classical
  by_cases hib : i = b
  · subst i
    rw [contractIndex_at_target]
    change (F.profile b).carrier ⊆ (P.contractedProfile ⟨a, hab⟩).carrier
    simp only [contractedProfile, if_pos rfl, ite_true]
    rw [P.carrier]
    exact Set.subset_union_right
  · rw [contractIndex_at_other a b hab i hib]
    change (F.profile i).carrier ⊆ (P.contractedProfile ⟨i, hib⟩).carrier
    by_cases hia : i = a
    · subst i
      simp only [contractedProfile, if_pos rfl, ite_true]
      rw [P.carrier]
      exact Set.subset_union_left.trans Set.subset_union_left
    · simp [contractedProfile, hia]

#print axioms contract
#print axioms contract_profile_contains

end Conj1.LetterA.Forest.MergePatch

end
