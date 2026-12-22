import Mathlib
import Conj1.BlockMotionClassification
import Conj1.BlockGeomCapAssembly

/-!
# Actual graph-selected residual-port ownership

The cap's fixed list is never filtered by the current remaining set. Instead
its yEarlier entries are proved to belong to labels earlier in the rank, so
every remaining Y is foreign to those entries. This connects the geometric
residual-column case to B's actual graph-indexed material construction.
-/

namespace Conj1
namespace BlockMotion

open BlockGeom

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

theorem yEarlier_choice_source (s : CapAssembly.Setup frame) (z v : V)
    (p : Caps.YPort (s.data z))
    (hc : s.ordinaryChoice z v = some (.yEarlier p)) :
    ∃ hy : (frame.rectangle v).normal = .y,
      frame.graph.Adj z v ∧ s.rank v < s.rank z ∧ s.yPort z v hy = p := by
  classical
  by_cases ha : frame.graph.Adj z v
  · by_cases hx : (frame.rectangle v).normal = .x
    · by_cases hr : s.rank v < s.rank z <;>
        simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hr] at hc
    · by_cases hy : (frame.rectangle v).normal = .y
      · by_cases hr : s.rank v < s.rank z
        · have he : s.yPort z v hy = p := by
            simpa [CapAssembly.Setup.ordinaryChoice, ha, hx, hy, hr] using hc
          exact ⟨hy, ha, hr, he⟩
        · simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hy, hr] at hc
      · simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hy] at hc
  · simp [CapAssembly.Setup.ordinaryChoice, ha] at hc

theorem zEarlierY_choice_source (s : CapAssembly.Setup frame) (z v : V)
    (p : Caps.YPort (s.data z))
    (hc : s.ordinaryChoice z v = some (.zEarlierY p)) :
    ∃ hy : (frame.rectangle v).normal = .y,
      frame.graph.Adj z v ∧ s.rank z ≤ s.rank v ∧ s.yPort z v hy = p := by
  classical
  by_cases ha : frame.graph.Adj z v
  · by_cases hx : (frame.rectangle v).normal = .x
    · by_cases hr : s.rank v < s.rank z <;>
        simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hr] at hc
    · by_cases hy : (frame.rectangle v).normal = .y
      · by_cases hr : s.rank v < s.rank z
        · simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hy, hr] at hc
        · have he : s.yPort z v hy = p := by
            simpa [CapAssembly.Setup.ordinaryChoice, ha, hx, hy, hr] using hc
          exact ⟨hy, ha, Nat.le_of_not_gt hr, he⟩
      · simp [CapAssembly.Setup.ordinaryChoice, ha, hx, hy] at hc
  · simp [CapAssembly.Setup.ordinaryChoice, ha] at hc

/-- Every remaining label is foreign to a permanently retained yEarlier
column. This is derived from the actual selected-port list and ranks. -/
theorem residual_column_source (s : CapAssembly.Setup frame) (z q : V)
    (hz : (frame.rectangle z).normal = .z) (horder : s.rank z < s.rank q)
    (p : Caps.YPort (s.data z)) (hp : Caps.OrdinaryPort.yEarlier p ∈ s.ordinaryPorts z) :
    ∃ v, v ≠ q ∧ ∃ hy : (frame.rectangle v).normal = .y,
      frame.graph.Adj z v ∧ s.rank v < s.rank z ∧ s.yPort z v hy = p := by
  obtain ⟨v, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
  obtain ⟨hy, ha, hr, he⟩ := yEarlier_choice_source s z v p hc
  refine ⟨v, ?_, hy, ha, hr, he⟩
  intro hv
  subst v
  omega

/-- The full reference cap-vs-Y lift/tail theorem specialized to the real
graph-selected cap list. Removed-host exclusions are now DERIVED from rank
and the ordinary foreign-label routing condition. Only the actual route
geometry of the whole fixed Y remains an explicit external obligation. -/
theorem graph_cap_y_lift_tail (s : CapAssembly.Setup frame) (z q : V)
    (hz : (frame.rectangle z).normal = .z)
    (hq : (frame.rectangle q).normal = .y) (horder : s.rank z < s.rank q)
    (fixed : Plate) (u : Point)
    (hux : u .x = -(12*(s.data z).h)) (huy : u .y ≤ 0)
    (huz : 0 ≤ u .z) (huz' : u .z ≤ 5*(s.data z).h)
    (hback : ∀ b ∈ fixed.boxes, (s.data z).ry ≤ b.lo .y)
    (hforeign : ∀ v, ∀ hv : (frame.rectangle v).normal = .y, v ≠ q →
      ∀ b ∈ fixed.boxes,
        OutsideColumn b (s.yPort z v hv).xi (frame.rectangle z).support)
    (hown : ∀ b ∈ fixed.boxes,
      OutsideColumn b (s.yPort z q hq).xi (frame.rectangle z).support ∨
        (s.yPort z q hq).xi ≤ b.lo .x ∨
        b.hi .z ≤ (frame.rectangle z).support-(s.data z).h) :
    ¬ Collision (Caps.ordinaryPlate (s.data z) (s.ordinaryPorts z)
      (frame.rectangle z).support) fixed u := by
  apply ordinary_cap_y_lift_tail (s.data z) (s.ordinaryPorts z)
    (frame.rectangle z).support fixed u hux huy huz huz' hback
  · intro p hp b hb
    obtain ⟨v, hne, hv, _, _, he⟩ := residual_column_source s z q hz horder p hp
    rw [← he]
    exact hforeign v hv hne b hb
  · intro p hp b hb
    obtain ⟨v, _, hc⟩ := (s.mem_ordinaryPorts z hz _).mp hp
    obtain ⟨hv, _, _, he⟩ := zEarlierY_choice_source s z v p hc
    rw [← he]
    by_cases heq : v = q
    · subst v
      exact hown b hb
    · exact Or.inl (hforeign v hv heq b hb)

#print axioms residual_column_source
#print axioms graph_cap_y_lift_tail

end BlockMotion
end Conj1
