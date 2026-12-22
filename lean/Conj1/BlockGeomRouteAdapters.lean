import Mathlib
import Conj1.BlockGeomRouteCaps
import Conj1.BlockGeomRouteLow

/-!+# Actual XY and macro terminal adapters

The XY adapter is the existing six-rectangle right hook. A macro adapter
consists of one narrow entry rectangle and the actual macro gate. Neither
constructor fills its virtual protection box or half-infinite strip.
-/

namespace Conj1
namespace BlockGeom
namespace RouteAdapters

noncomputable section

def xyAdapter (b z w : ℝ) (hw : 0 < w) : Profile :=
  GlueRoutingApp.rightHook b z 0 w w hw hw (by norm_num)

def xyEntry (b z w : ℝ) (hw : 0 < w) : Rect :=
  rectangle (b-2-w) (b-2) (z-w) (z+w) (by linarith) (by linarith)

theorem xyAdapter_contains_gate (b z w : ℝ) (hw : 0 < w) :
    (xyXGate b z).closed ⊆ (xyAdapter b z w hw).carrier := by
  intro p hp
  apply GlueRoutingApp.rightHook_contains_gate
  have hp0 := hp 0
  have hp1 := hp 1
  norm_num [xyXGate, rectangle] at hp0 hp1
  intro j
  constructor <;> fin_cases j <;>
    norm_num [GlueRoutingApp.rightHookRect, GlueRoutingApp.rightHookCoordinates,
      GlueGeom.routingRect] <;> linarith

theorem xyAdapter_overlaps_route (b z w : ℝ) (hw : 0 < w) (route : Profile)
    (hentry : (xyEntry b z w hw).closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (xyAdapter b z w hw).carrier).Nonempty := by
  apply GlueRoutingApp.rightHook_overlaps_route
  simpa only [xyEntry, rectangle, GlueGeom.routingRect] using hentry

theorem xyAdapter_window (b z w : ℝ) (hw : 0 < w) {p : PlanePoint}
    (hp : p ∈ (xyAdapter b z w hw).carrier)
    (hx : b-1 ≤ p 0 ∧ p 0 ≤ b+1) (hy : z-1 ≤ p 1 ∧ p 1 ≤ z+1) :
    p ∈ (xyXGate b z).closed := by
  have hg := GlueRoutingApp.rightHook_window b z 0 w w hw hw (by norm_num) hp hx hy
  have hg0 := hg 0
  have hg1 := hg 1
  norm_num [GlueRoutingApp.rightHookRect, GlueRoutingApp.rightHookCoordinates,
    GlueGeom.routingRect] at hg0 hg1
  intro j
  constructor <;> fin_cases j <;> norm_num [xyXGate, rectangle] <;> linarith

theorem xyEntry_subset_lead (base cMin b : ℝ) {N : ℕ} (i j : Fin N)
    (hb : base ≤ b) (Y : ℝ) :
    (xyEntry b (xyPairHeight cMin i j) (RouteLow.channelWidth (N*N))
      (RouteLow.channelWidth_bounds _).1).closed ⊆
      GlueGeom.routingPlane ⁻¹'
        (RouteLow.xyTerminal base cMin b i j).lead (RouteLow.channelWidth (N*N)) Y := by
  intro p hp
  have hw := RouteLow.channelWidth_bounds (N*N)
  have hpole := RouteLow.pole_bounds base (RouteLow.pairIndex_lt i j)
  obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_rectangle.mp hp
  change GlueGeom.routingPlane p ∈
    (RouteLow.xyTerminal base cMin b i j).lead (RouteLow.channelWidth (N*N)) Y
  unfold RouteLow.Terminal.lead Routing.lLead
  right
  rw [Routing.mem_rect]
  dsimp only [RouteLow.xyTerminal, GlueGeom.routingPlane_apply, Prod.fst, Prod.snd]
  exact ⟨by linarith [hpole.2, hw.2], hx1, hz0, hz1⟩

theorem xyAdapter_subset_package (base cMin b : ℝ) {N : ℕ} (i j : Fin N)
    (hb : base ≤ b) (Y : ℝ) :
    (xyAdapter b (xyPairHeight cMin i j) (RouteLow.channelWidth (N*N))
      (RouteLow.channelWidth_bounds _).1).carrier ⊆
      GlueGeom.routingPlane ⁻¹'
        (RouteLow.xyTerminal base cMin b i j).package (RouteLow.channelWidth (N*N)) Y := by
  intro p hp
  have hw := RouteLow.channelWidth_bounds (N*N)
  rcases GlueRoutingApp.rightHook_envelope b (xyPairHeight cMin i j) 0
    (RouteLow.channelWidth (N*N)) (RouteLow.channelWidth (N*N)) hw.1 hw.1
    (by norm_num) (by norm_num) (by linarith [hw.2]) hp with hbox | hentry
  · change GlueGeom.routingPlane p ∈
      (RouteLow.xyTerminal base cMin b i j).package (RouteLow.channelWidth (N*N)) Y
    rw [RouteLow.Terminal.mem_package]
    right; right
    dsimp only [RouteLow.xyTerminal, GlueGeom.routingPlane_apply, Prod.fst, Prod.snd]
    refine ⟨hbox.1, fun _ => ?_, hbox.2.2.1, hbox.2.2.2⟩
    linarith [hbox.2.1]
  · have he := xyEntry_subset_lead base cMin b i j hb Y (mem_rectangle.mpr hentry)
    exact Or.inl he

/-- The second rectangle is exactly the actual macro gate. -/
def macroRect (L B w : ℝ) (hw : 0 < w) (i : Fin 2) : Rect :=
  if i = 0 then rectangle (L-1/5-w) (L-1/10) (B+8-w) (B+8+w)
    (by linarith) (by linarith)
  else rectangle (L-11/100) (L-9/100) (B+8-1/100) (B+8+1/100)
    (by linarith) (by linarith)

theorem macroRect_overlap (L B w : ℝ) (hw : 0 < w) :
    RectOverlap (macroRect L B w hw 0) (macroRect L B w hw 1) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;> norm_num [macroRect, rectangle] <;> linarith

def macroAdapter (L B w : ℝ) (hw : 0 < w) : Profile :=
  profileOfChain [macroRect L B w hw 0, macroRect L B w hw 1] (by
    simpa using (RectChain.append (RectChain.singleton (macroRect L B w hw 0))
      (macroRect L B w hw 1) ⟨_, by simp, Or.inl (macroRect_overlap L B w hw)⟩))

@[simp] theorem macroAdapter_rectangles (L B w : ℝ) (hw : 0 < w) :
    (macroAdapter L B w hw).rectangles = [macroRect L B w hw 0, macroRect L B w hw 1] :=
  profileOfChain_rectangles _ _

theorem mem_macroAdapter (L B w : ℝ) (hw : 0 < w) (p : PlanePoint) :
    p ∈ (macroAdapter L B w hw).carrier ↔
      p ∈ (macroRect L B w hw 0).closed ∨ p ∈ (macroRect L B w hw 1).closed := by
  change (∃ r ∈ (macroAdapter L B w hw).rectangles, p ∈ r.closed) ↔ _
  rw [macroAdapter_rectangles]
  simp

def macroEntry (L B w : ℝ) (hw : 0 < w) : Rect :=
  rectangle (L-1/5-w) (L-1/5) (B+8-w) (B+8+w) (by linarith) (by linarith)

theorem macroAdapter_contains_gate (d : XYBandData) (w : ℝ) (hw : 0 < w) :
    d.gate.closed ⊆ (macroAdapter d.L d.B w hw).carrier := by
  intro p hp
  apply (mem_macroAdapter d.L d.B w hw p).mpr
  right
  simpa only [macroRect, show (1 : Fin 2) ≠ 0 by decide, if_false, XYBandData.gate] using hp

theorem macroAdapter_overlaps_route (L B w : ℝ) (hw : 0 < w) (route : Profile)
    (hentry : (macroEntry L B w hw).closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (macroAdapter L B w hw).carrier).Nonempty := by
  have hov : RectOverlap (macroEntry L B w hw) (macroRect L B w hw 0) := by
    rw [rectOverlap_iff]
    intro j
    constructor <;> fin_cases j <;> norm_num [macroEntry, macroRect, rectangle] <;> linarith
  obtain ⟨p, hp, hq⟩ := rectOverlap_interior hov
  refine ⟨p, interior_mono hentry hp, interior_mono ?_ hq⟩
  intro q hq
  exact (mem_macroAdapter L B w hw q).mpr (Or.inl hq)

/-- Covers the entire actual macro region, since its leftmost material is L-.1. -/
theorem macroAdapter_window (d : XYBandData) {w : ℝ} (hw : 0 < w)
    (hs : w ≤ 1/1000) {p : PlanePoint}
    (hp : p ∈ (macroAdapter d.L d.B w hw).carrier) (hx : d.L-1/10 ≤ p 0) :
    p ∈ d.gate.closed := by
  rcases (mem_macroAdapter d.L d.B w hw p).mp hp with hp | hp
  · have hp0 := hp 0
    have hp1 := hp 1
    norm_num [macroRect, rectangle] at hp0 hp1
    intro j
    constructor <;> fin_cases j <;> norm_num [XYBandData.gate, rectangle] <;>
      linarith [hp0.1, hp0.2, hp1.1, hp1.2]
  · simpa only [macroRect, show (1 : Fin 2) ≠ 0 by decide, if_false, XYBandData.gate] using hp

theorem macroAdapter_left (L B w : ℝ) (hw : 0 < w) {p : PlanePoint}
    (hp : p ∈ (macroAdapter L B w hw).carrier) : p 0 ≤ L-9/100 := by
  rcases (mem_macroAdapter L B w hw p).mp hp with hp | hp <;>
    have hp0 := hp 0 <;> norm_num [macroRect, rectangle] at hp0 <;> linarith [hp0.2]

theorem macroEntry_subset_lead (base cMin : ℝ) {N : ℕ} (j : Fin N) (Y : ℝ) :
    (macroEntry (base-2) (xyBandBase cMin N N j) (RouteLow.channelWidth (N*N))
      (RouteLow.channelWidth_bounds _).1).closed ⊆
      GlueGeom.routingPlane ⁻¹'
        (RouteLow.macroTerminal base cMin j).lead (RouteLow.channelWidth (N*N)) Y := by
  intro p hp
  have hw := RouteLow.channelWidth_bounds (N*N)
  have hpole := RouteLow.pole_bounds base j.isLt
  obtain ⟨hx0, hx1, hz0, hz1⟩ := mem_rectangle.mp hp
  change GlueGeom.routingPlane p ∈
    (RouteLow.macroTerminal base cMin j).lead (RouteLow.channelWidth (N*N)) Y
  unfold RouteLow.Terminal.lead Routing.lLead
  right
  rw [Routing.mem_rect]
  dsimp only [RouteLow.macroTerminal, GlueGeom.routingPlane_apply, Prod.fst, Prod.snd]
  exact ⟨by linarith [hpole.2, hw.2], hx1, hz0, hz1⟩

theorem macroAdapter_subset_package (base cMin : ℝ) {N : ℕ} (j : Fin N) (Y : ℝ) :
    (macroAdapter (base-2) (xyBandBase cMin N N j) (RouteLow.channelWidth (N*N))
      (RouteLow.channelWidth_bounds _).1).carrier ⊆
      GlueGeom.routingPlane ⁻¹'
        (RouteLow.macroTerminal base cMin j).package (RouteLow.channelWidth (N*N)) Y := by
  intro p hp
  have hw := RouteLow.channelWidth_bounds (N*N)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rcases (mem_macroAdapter _ _ _ _ p).mp hp with hp | hp
  · have hp0 := hp 0
    have hp1 := hp 1
    norm_num [macroRect, rectangle] at hp0 hp1
    by_cases hx : base-2-1/5 ≤ p 0
    · change GlueGeom.routingPlane p ∈
        (RouteLow.macroTerminal base cMin j).package (RouteLow.channelWidth (N*N)) Y
      rw [RouteLow.Terminal.mem_package]
      right; right
      dsimp only [RouteLow.macroTerminal, GlueGeom.routingPlane_apply, Prod.fst, Prod.snd]
      refine ⟨hx, False.elim, ?_, ?_⟩ <;> linarith [hp1.1, hp1.2, hw.2]
    · apply Or.inl
      apply macroEntry_subset_lead base cMin j Y
      apply mem_rectangle.mpr
      exact ⟨by linarith [hp0.1], le_of_not_ge hx,
        by linarith [hp1.1], by linarith [hp1.2]⟩
  · have hp0 := hp 0
    have hp1 := hp 1
    norm_num [macroRect, rectangle] at hp0 hp1
    change GlueGeom.routingPlane p ∈
      (RouteLow.macroTerminal base cMin j).package (RouteLow.channelWidth (N*N)) Y
    rw [RouteLow.Terminal.mem_package]
    right; right
    dsimp only [RouteLow.macroTerminal, GlueGeom.routingPlane_apply, Prod.fst, Prod.snd]
    refine ⟨?_, False.elim, ?_, ?_⟩ <;> linarith [hp0.1, hp1.1, hp1.2]

#print axioms xyAdapter_contains_gate
#print axioms xyAdapter_window
#print axioms xyAdapter_subset_package
#print axioms macroAdapter_rectangles
#print axioms macroAdapter_contains_gate
#print axioms macroAdapter_overlaps_route
#print axioms macroAdapter_window
#print axioms macroAdapter_subset_package

end
end RouteAdapters
end BlockGeom
end Conj1
