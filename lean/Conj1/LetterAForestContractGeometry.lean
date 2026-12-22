import Conj1.LetterAForestMergePatch

/-! Concrete profile, chart and free-port update after deleting the absorbed
rectangle root. Ownership and labels are handled separately from geometry. -/

noncomputable section

namespace Conj1.LetterA.Forest.MergePatch

variable {A K : Type*} [Fintype A] [Fintype K]
  {I : K → ObstacleInterval} {J : ∀ k, ContactInterval (I k)}
  {F : PortedForest A K I J} {a b : A} (P : MergePatch F a b)

def contractedProfile (c : {c : A // c ≠ b}) : Profile := by
  classical
  exact if c.val = a then P.profile else F.profile c.val

def contractedChart (c : {c : A // c ≠ b}) : PlanePoint ≃ₜ PlanePoint := by
  classical
  exact if c.val = a then P.chart else F.chart c.val

def contractedPort (c : {c : A // c ≠ b}) : UpperPort (P.contractedProfile c) := by
  classical
  by_cases hc : c.val = a
  · exact P.port.reprofile _ (by simp only [contractedProfile, if_pos hc])
  · exact (F.port c.val).reprofile _ (by simp only [contractedProfile, if_neg hc])

theorem contracted_chart_carrier (c : {c : A // c ≠ b}) :
    (P.contractedProfile c).carrier = Detour.ambientBall (P.contractedChart c) 1 := by
  classical
  by_cases hc : c.val = a
  · simpa [contractedProfile, contractedChart, hc] using P.chart_carrier
  · simpa [contractedProfile, contractedChart, hc] using F.chart_carrier c.val

theorem contracted_disjoint (c d : {c : A // c ≠ b}) (hcd : c ≠ d) :
    Disjoint (P.contractedProfile c).carrier (P.contractedProfile d).carrier := by
  classical
  by_cases hc : c.val = a <;> by_cases hd : d.val = a
  · exact False.elim (hcd (Subtype.ext (hc.trans hd.symm)))
  · simpa [contractedProfile, hc, hd] using P.disjoint_other d.val hd d.property
  · simpa [contractedProfile, hc, hd] using (P.disjoint_other c.val hc c.property).symm
  · simpa [contractedProfile, hc, hd] using
      F.disjoint c.val d.val (fun he => hcd (Subtype.ext he))

theorem contracted_guards_disjoint (c d : {c : A // c ≠ b}) (hcd : c ≠ d) :
    Disjoint (P.contractedPort c).guard.closed (P.contractedPort d).guard.closed := by
  classical
  by_cases hc : c.val = a <;> by_cases hd : d.val = a
  · exact False.elim (hcd (Subtype.ext (hc.trans hd.symm)))
  · simpa [contractedPort, UpperPort.reprofile, hc, hd] using P.guard_disjoint_guard d.val d.property
  · simpa [contractedPort, UpperPort.reprofile, hc, hd] using (P.guard_disjoint_guard c.val c.property).symm
  · simpa [contractedPort, UpperPort.reprofile, hc, hd] using
      F.guards_disjoint c.val d.val (fun he => hcd (Subtype.ext he))

theorem contracted_guard_other (c d : {c : A // c ≠ b}) (hcd : c ≠ d) :
    Disjoint (P.contractedPort c).guard.closed (P.contractedProfile d).carrier := by
  classical
  by_cases hc : c.val = a <;> by_cases hd : d.val = a
  · exact False.elim (hcd (Subtype.ext (hc.trans hd.symm)))
  · simpa [contractedPort, UpperPort.reprofile, contractedProfile, hc, hd] using P.guard_disjoint_other d.val d.property
  · simpa [contractedPort, UpperPort.reprofile, contractedProfile, hc, hd] using P.other_guard_disjoint c.val hc c.property
  · simpa [contractedPort, UpperPort.reprofile, contractedProfile, hc, hd] using
      F.guard_other c.val d.val (fun he => hcd (Subtype.ext he))

theorem contracted_guard_interval (c : {c : A // c ≠ b}) (k : K) :
    Disjoint (P.contractedPort c).guard.closed (I k).carrier := by
  classical
  by_cases hc : c.val = a
  · simpa [contractedPort, UpperPort.reprofile, hc] using P.guard_disjoint_interval k
  · simpa [contractedPort, UpperPort.reprofile, hc] using F.guard_interval c.val k

theorem contracted_guard_origin (c : {c : A // c ≠ b}) :
    ∃ d : A, (P.contractedPort c).guard.closed ⊆ (F.port d).guard.closed := by
  classical
  by_cases hc : c.val = a
  · exact ⟨b, by simpa [contractedPort, UpperPort.reprofile, hc] using P.guard_subset⟩
  · exact ⟨c.val, by simp [contractedPort, UpperPort.reprofile, hc]⟩

#print axioms contracted_disjoint
#print axioms contracted_guard_other

end Conj1.LetterA.Forest.MergePatch

end
