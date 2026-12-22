import Mathlib
import Conj1.GlueGeomKeyPlacement
import Conj1.GlueGeomCapsIndexedCover
import Conj1.GlueGeomXYContacts

/-! Actual material retention under the common stretch and original assembly.
These lemmas introduce no mask, initial-clearance or final-coverage premise. -/

namespace Conj1
namespace GlueGeom
namespace KeyCover

open BlockGeom BlockGeom.Caps

/-- Both notions are needed: open constituent boxes for blockers, closed
material for face patches and the closed front-region model. -/
def Retained (p q : Plate) : Prop := OpenBoxesCover p q ∧ p.solid ⊆ q.solid

theorem retained_of_embed {p q : Plate} (h : BoxesEmbed p q) : Retained p q :=
  ⟨h.openCover, h.solid_subset⟩

theorem retained_refl (p : Plate) : Retained p p :=
  retained_of_embed (fun _ hb => hb)

theorem Retained.trans {p q r : Plate} (hp : Retained p q) (hq : Retained q r) :
    Retained p r := by
  refine ⟨?_, hp.2.trans hq.2⟩
  intro a ha x hx
  obtain ⟨b, hb, hxb⟩ := hp.1 a ha x hx
  exact hq.1 b hb x hxb

theorem boxesEmbed_stretchPlate (L lam : ℝ) (hlam : 0 < lam)
    {p q : Plate} (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (he : BoxesEmbed p q) :
    BoxesEmbed (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) := by
  intro b hb
  rw [stretchPlate_boxes L lam hlam p hp] at hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  rw [stretchPlate_boxes L lam hlam q hq]
  exact List.mem_map.mpr ⟨a, he a ha, rfl⟩

theorem Retained.stretch (L lam : ℝ) (hlam : 0 < lam)
    {p q : Plate} (hp : InStretchRegion L p) (hq : InStretchRegion L q)
    (he : Retained p q) :
    Retained (stretchPlate L lam hlam p) (stretchPlate L lam hlam q) :=
  ⟨openCover_stretchPlate L lam hlam hp hq he.1,
    solid_subset_stretchPlate L lam hlam hp hq he.2⟩

theorem plate_eq_of_rectangles {p q : Plate}
    (hn : p.normal = q.normal) (hs : p.support = q.support)
    (hh : p.halfThickness = q.halfThickness)
    (hr : p.profile.rectangles = q.profile.rectangles) : p = q := by
  rcases p with ⟨pn, ps, ph, php, ⟨pr, pc, pp⟩⟩
  rcases q with ⟨qn, qs, qh, qhp, ⟨qr, qc, qp⟩⟩
  dsimp at hn hs hh hr
  cases hn
  cases hs
  cases hh
  cases hr
  rfl

end KeyCover

open BlockGeom BlockGeom.Caps

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}

namespace XYLayout.RoutedCores

variable (r : t.RoutedCores)

theorem keyCover_capHost (z v : V) (hz : (frame.rectangle z).normal = .z)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z v = some p) :
    KeyCover.Retained ((s.capHostPatch z v p).plate s.hpos) (r.originalPlate v) :=
  KeyCover.retained_of_embed (r.capHostPatch_embeds z v hz hp)

theorem keyCover_xHost (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj x y) :
    KeyCover.Retained ((t.xHostPatch y x).plate s.hpos) (r.originalPlate x) :=
  KeyCover.retained_of_embed
    (r.fixedPatch_embeds x _ (t.xHostPatch_mem_fixedPatches x y hx hy he))

theorem keyCover_xyPort (x y : V)
    (hx : (frame.rectangle x).normal = .x) (hy : (frame.rectangle y).normal = .y)
    (he : frame.graph.Adj x y) :
    KeyCover.Retained
      (stretchPlate (globalCut frame) (globalScale frame s.h)
        (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall))
        (XYContacts.yPortPlate (t.port y x) (frame.rectangle y).support))
      (r.originalPlate y) := by
  have hsource : InStretchRegion (globalCut frame)
      (XYContacts.yPortPlate (t.port y x) (frame.rectangle y).support) := by
    intro hn
    change Axis.y = Axis.x at hn
    cases hn
  have hembed := KeyCover.boxesEmbed_stretchPlate (globalCut frame) (globalScale frame s.h)
    (lt_trans zero_lt_one (globalScale_gt_one frame s.hpos s.hsmall)) hsource
    (t.referenceMacroPatch_in_stretch y) (t.yPort_embeds_referenceMacro y x hx he)
  rw [t.stretch_referenceMacroPatch] at hembed
  exact (KeyCover.retained_of_embed hembed).trans (KeyCover.retained_of_embed
    (r.fixedPatch_embeds y _ (t.macroPatch_mem_fixedPatches x y hx hy he)))

end XYLayout.RoutedCores

#print axioms KeyCover.plate_eq_of_rectangles
#print axioms XYLayout.RoutedCores.keyCover_capHost
#print axioms XYLayout.RoutedCores.keyCover_xyPort

end
end GlueGeom
end Conj1
