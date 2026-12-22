import Mathlib
import Conj1.GlueGeomCapHosts

/-! Finite protection bounds for actual host material. The rectangles below
are bounds only; no protection square is added to a Profile. -/

namespace Conj1
namespace GlueGeom
namespace CapHosts

open BlockGeom BlockGeom.Caps

noncomputable section

def hostBox (r c : ℝ) : Rect :=
  rectangle (r-1) (r+1) (c-1) (c+1) (by linarith) (by linarith)

private theorem in_box_of_rect_bounds (q : Profile) (r c : ℝ)
    (hb : ∀ a ∈ q.rectangles, r-1 ≤ a.lo 0 ∧ a.hi 0 ≤ r+1 ∧
      c-1 ≤ a.lo 1 ∧ a.hi 1 ≤ c+1) : q.carrier ⊆ (hostBox r c).closed := by
  rintro x ⟨a, ha, hx⟩
  obtain ⟨h0, h1, h2, h3⟩ := hb a ha
  intro j
  fin_cases j
  · exact ⟨h0.trans (hx 0).1, (hx 0).2.trans h1⟩
  · exact ⟨h2.trans (hx 1).1, (hx 1).2.trans h3⟩

theorem ordinaryHost_in_box (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    (ordinaryHostProfile k r c h hh hs).carrier ⊆ (hostBox r c).closed := by
  intro x hx j
  obtain ⟨h0,h1,h2,h3⟩ := ordinaryHostProfile_in_box k r c h hh hs hx
  fin_cases j
  · exact ⟨h0,h1⟩
  · exact ⟨h2,h3⟩

theorem keyHost_in_box (r c h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    (keyHostProfile r c h hh hs).carrier ⊆ (hostBox r c).closed := by
  apply in_box_of_rect_bounds
  intro a ha
  rw [keyHostProfile_rectangles] at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  obtain ⟨h0,h1,h2,h3⟩ := keyHostRect_bounds r c h hh hs i
  exact ⟨h0.le, h1.le, h2, by linarith⟩

theorem stdHost_in_box (a r c h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (Gadgets.Full.stdHostProfile (Gadgets.xyz a r c) h hh hs L hL).carrier ⊆
      (hostBox r c).closed := by
  apply in_box_of_rect_bounds
  intro q hq
  simp only [Gadgets.Full.stdHostProfile_rectangles, Gadgets.Full.stdHostRects,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Gadgets.rawRect, Gadgets.xyz, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith only [hh, hs]

theorem rootZYHost_in_box (r b c h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (Gadgets.Full.rootZYHostProfile (Gadgets.xyz r b c) h hh hs L hL).carrier ⊆
      (hostBox r c).closed := by
  apply in_box_of_rect_bounds
  intro q hq
  simp only [Gadgets.Full.rootZYHostProfile_rectangles, Gadgets.Full.rootZYHostRects,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Gadgets.rawRect, Gadgets.xyz, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith only [hh, hs]

theorem rootYZRoot_in_box (r b c h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (Gadgets.Full.rootYZRootProfile (Gadgets.xyz r b c) h hh hs L hL).carrier ⊆
      (hostBox r c).closed := by
  apply in_box_of_rect_bounds
  intro q hq
  simp only [Gadgets.Full.rootYZRootProfile_rectangles, Gadgets.Full.rootYZRootRects,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Gadgets.rawRect, Gadgets.xyz, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith only [hh, hs]

theorem bridgeXZX_in_box (a r c h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    (Gadgets.Full.bridgeXZXProfile (Gadgets.xyz a r c) h hh hs L hL).carrier ⊆
      (hostBox r c).closed := by
  apply in_box_of_rect_bounds
  intro q hq
  simp only [Gadgets.Full.bridgeXZXProfile_rectangles, Gadgets.Full.bridgeXZXRects,
    List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Gadgets.rawRect, Gadgets.xyz, Gadgets.uv] <;>
    (repeat' constructor) <;> linarith only [hh, hs]

theorem stretchProfile_in_map_box (L lam : ℝ) (hlam : 0 < lam)
    (q : Profile) (r c : ℝ) (hq : q.carrier ⊆ (hostBox r c).closed) :
    (stretchProfile L lam hlam q).carrier ⊆
      (mapRect (xStretchPlaneAxes L lam hlam) (hostBox r c)).closed := by
  rw [stretchProfile, mapProfile_carrier, mapRect_closed]
  exact Set.image_mono hq

/-- FINAL-coordinate YZ bridge bounds. Its permanent frame remains thickness
2h; these bounds do not stretch that frame a second time. -/
theorem bridgeY_bounds (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) :
    (bridgeY L lam hlam d c p).profile.carrier ⊆
      {x | leftStretch L lam p.xi-lam ≤ x 0 ∧ x 0 ≤ leftStretch L lam p.xi+lam ∧
        c-1 ≤ x 1 ∧ x 1 ≤ c+1} := by
  have hsmall : lam*d.h < lam/1000 := by
    calc
      lam*d.h < lam*(1/1000) := mul_lt_mul_of_pos_left d.hsmall (by linarith)
      _ = lam/1000 := by ring
  have hh : 0 < d.h := d.hpos
  have hs : d.h < lam*d.h := by
    nlinarith only [mul_pos (show 0 < lam-1 by linarith) hh]
  rintro x ⟨q, hq, hx⟩
  have hb : leftStretch L lam p.xi-lam ≤ q.lo 0 ∧
      q.hi 0 ≤ leftStretch L lam p.xi+lam ∧ c-1 ≤ q.lo 1 ∧ q.hi 1 ≤ c+1 := by
    simp only [bridgeY, Gadgets.Full.bridgeYZYProfile_rectangles,
      Gadgets.Full.bridgeYZYRects, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Gadgets.rawRect, yzOrigin, Gadgets.xyz, Gadgets.uv] <;>
      (repeat' constructor) <;> nlinarith only [hh, d.hsmall, hlam, hsmall, hs]
  exact ⟨hb.1.trans (hx 0).1, (hx 0).2.trans hb.2.1,
    hb.2.2.1.trans (hx 1).1, (hx 1).2.trans hb.2.2.2⟩

theorem bridgeY_in_map_box (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ)
    (p : YPort d) (hleft : p.xi+1 ≤ L) :
    (bridgeY L lam hlam d c p).profile.carrier ⊆
      (mapRect (xStretchPlaneAxes L lam (by linarith)) (hostBox p.xi c)).closed := by
  intro x hx j
  obtain ⟨h0,h1,h2,h3⟩ := bridgeY_bounds L lam hlam d c p hx
  fin_cases j
  · change leftStretch L lam (p.xi-1) ≤ x 0 ∧ x 0 ≤ leftStretch L lam (p.xi+1)
    rw [leftStretch_of_le (show p.xi ≤ L by linarith)] at h0 h1
    rw [leftStretch_of_le (show p.xi-1 ≤ L by linarith), leftStretch_of_le hleft]
    constructor <;> linarith
  · exact ⟨h2,h3⟩

#print axioms stdHost_in_box
#print axioms bridgeY_in_map_box

end
end CapHosts
end GlueGeom
end Conj1
