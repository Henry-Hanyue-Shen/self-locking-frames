import Mathlib
import Conj1.GlueMotionB3XMaterial
import Conj1.GlueMotionB3XOwn

/-! Complete finite sweeps of the SAME original X and global cap.
The private local callback is discharged below by the graph-selected port;
the public motion results assume only raw route windows and deletion order. -/

namespace Conj1
namespace GlueMotionB3

open GlueGeom BlockGeom BlockMotion

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

private theorem X_cap_clear_of_own (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (x z : V)
    (hx : (frame.rectangle x).normal = .x) (hz : (frame.rectangle z).normal = .z)
    (u : Point) (hux : 0 ≤ u .x) (huy : 0 ≤ u .y) (huy' : u .y ≤ 12*s.h)
    (huz : -(5*s.h) ≤ u .z) (huz' : u .z ≤ 0)
    (hown : ∀ p : GlobalLayout.CapPort (s.capData z), s.capChoice z x = some p →
      ∀ a ∈ (s.capHostPatch z x p).profile.rectangles,
      ∀ b ∈ p.finalRectangles (globalCut frame) (globalScale frame s.h)
        (globalScale_gt_one frame s.hpos s.hsmall),
      BoxClear (a.extrude .x (frame.rectangle x).support s.h s.hpos.le)
        (b.extrude .z (frame.rectangle z).support s.h s.hpos.le) u) :
    PlateClear (R.originalPlate x) (s.capPlate z) u := by
  intro a ha b hb
  rcases cap_box_source s z hb with rfl | ⟨v, p, hp, b, hb0, rfl⟩
  · exact X_core_clear R x z hx ha hux
  · cases hn : p.hostNormal with
    | x =>
      rcases x_box_source R x hx ha with
        ⟨a, ha0, rfl⟩ | ⟨k, hkz, p', hp', a, ha0, rfl⟩ | ⟨y, hy, he, a, ha0, rfl⟩
      · exact X_route_cap_clear R hR z v x hz hx p hp hn ha0 hb0 huy huy' huz huz'
      · by_cases hk : k = z
        · subst k
          by_cases hv : v = x
          · subst v
            have hpp : p' = p := Option.some.inj (hp'.symm.trans hp)
            subst p'
            exact hown p hp a ha0 b hb0
          · exact X_foreign_cap_patch_clear x z v z hx p hp hn p' hp'
              (Or.inr (Ne.symm hv)) ha0 hb0 (by linarith [s.hpos]) huy'
        · exact X_foreign_cap_patch_clear x z v k hx p hp hn p' hp'
            (Or.inl hk) ha0 hb0 (by linarith [s.hpos]) huy'
      · exact X_XYpatch_cap_clear y x z ha0 huz'
    | y =>
      have ha0 := (original_box_normal_endpoints R x ha).1
      rw [hx] at ha0
      have hcol := (s.capPort_column_bounds z p hn hb0).2
      have hls := leftStretch_le_self (L := globalCut frame) (x := p.hostSlot+1)
        (globalScale_gt_one frame s.hpos s.hsmall).le
      refine ⟨.x, Or.inr ?_⟩
      change b.hi 0 ≤ a.lo .x+u .x
      linarith [s.capPort_hostSlot_before_min z p, globalSupportMin_le frame x, s.hsmall]
    | z => exact (GlobalLayout.capPort_normal_ne_z p hn).elim

theorem actual_X_cap_first (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (x z : V) (hx : (frame.rectangle x).normal = .x)
    (hz : (frame.rectangle z).normal = .z)
    (hlt : s.orderData.order.idxOf x < s.orderData.order.idxOf z)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ 12*s.h) :
    ¬ Collision (R.originalPlate x) (s.capPlate z) (Dir.posY.displacement tau) := by
  apply not_collision_of_clear
  apply X_cap_clear_of_own R hR x z hx hz (Dir.posY.displacement tau)
  · simp [Dir.displacement, Dir.vec, Dir.axis]
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using htop
  · simp [Dir.displacement, Dir.vec, Dir.axis, s.hpos.le]
  · simp [Dir.displacement, Dir.vec, Dir.axis]
  · intro p hp a ha b hb
    exact X_own_cap_first z x hz hx p hp hlt ha hb tau ht htop

theorem actual_X_cap_tail (R : t.RoutedCores) (hR : t.RouteWindows R.reference)
    (x z : V) (hx : (frame.rectangle x).normal = .x)
    (hz : (frame.rectangle z).normal = .z)
    (hlt : s.orderData.order.idxOf x < s.orderData.order.idxOf z)
    (tau : ℝ) (ht : 0 ≤ tau) :
    ¬ Collision (R.originalPlate x) (s.capPlate z)
      (Dir.posY.displacement (12*s.h) + Dir.posX.displacement tau) := by
  apply not_collision_of_clear
  apply X_cap_clear_of_own R hR x z hx hz
    (Dir.posY.displacement (12*s.h) + Dir.posX.displacement tau)
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, s.hpos.le]
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  · simp [Dir.displacement, Dir.vec, Dir.axis, s.hpos.le]
  · simp [Dir.displacement, Dir.vec, Dir.axis]
  · intro p hp a ha b hb
    exact X_own_cap_tail z x hz hx p hp hlt ha hb tau ht

theorem actual_ordinary_cap_X_first (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hnz : z ∉ s.orderData.roots.selected)
    (hlt : s.orderData.order.idxOf z < s.orderData.order.idxOf x)
    (tau : ℝ) (ht : 0 ≤ tau) :
    ¬ Collision (s.capPlate z) (R.originalPlate x) (Dir.negX.displacement tau) := by
  rw [collision_reverse]
  apply not_collision_of_clear
  apply X_cap_clear_of_own R hR x z hx hz (-Dir.negX.displacement tau)
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht
  · simp [Dir.displacement, Dir.vec, Dir.axis]
  · simp [Dir.displacement, Dir.vec, Dir.axis, s.hpos.le]
  · simp [Dir.displacement, Dir.vec, Dir.axis, s.hpos.le]
  · simp [Dir.displacement, Dir.vec, Dir.axis]
  · intro p hp a ha b hb
    exact clear_reverse (ordinary_cap_X_own_first z x hz hx p hp hnz hlt hb ha tau ht)

theorem actual_root_cap_X_lift (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hr : z ∈ s.orderData.roots.selected)
    (tau : ℝ) (ht : 0 ≤ tau) (htop : tau ≤ 5*s.h) :
    ¬ Collision (s.capPlate z) (R.originalPlate x) (Dir.posZ.displacement tau) := by
  rw [collision_reverse]
  apply not_collision_of_clear
  apply X_cap_clear_of_own R hR x z hx hz (-Dir.posZ.displacement tau)
  · simp [Dir.displacement, Dir.vec, Dir.axis]
  · simp [Dir.displacement, Dir.vec, Dir.axis]
  · simp [Dir.displacement, Dir.vec, Dir.axis, s.hpos.le]
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using neg_le_neg htop
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using neg_nonpos.mpr ht
  · intro p hp a ha b hb
    exact clear_reverse (root_cap_X_own_lift z x hz hx p hp hr hb ha tau ht)

theorem actual_root_cap_X_shift (R : t.RoutedCores)
    (hR : t.RouteWindows R.reference) (z x : V)
    (hz : (frame.rectangle z).normal = .z) (hx : (frame.rectangle x).normal = .x)
    (hr : z ∈ s.orderData.roots.selected)
    (tau : ℝ) (ht : 0 ≤ tau) :
    ¬ Collision (s.capPlate z) (R.originalPlate x)
      (Dir.posZ.displacement (5*s.h) + Dir.negX.displacement tau) := by
  rw [collision_reverse]
  apply not_collision_of_clear
  apply X_cap_clear_of_own R hR x z hx hz
    (-(Dir.posZ.displacement (5*s.h) + Dir.negX.displacement tau))
  · simpa [Dir.displacement, Dir.vec, Dir.axis, Dir.sign] using ht
  · simp [Dir.displacement, Dir.vec, Dir.axis]
  · simp [Dir.displacement, Dir.vec, Dir.axis, s.hpos.le]
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign]
  · simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, s.hpos.le]
  · intro p hp a ha b hb
    apply clear_reverse
    exact root_cap_X_own_shift z x hz hx p hp hr ha
      (by simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign])

#print axioms actual_X_cap_first
#print axioms actual_X_cap_tail
#print axioms actual_ordinary_cap_X_first
#print axioms actual_root_cap_X_lift
#print axioms actual_root_cap_X_shift

end
end GlueMotionB3
end Conj1
