import Mathlib
import Conj1.GadgetsIntervals
import Conj1.GlueGeomCover

/- -/

namespace Conj1
namespace GlueStaticJoints

open Gadgets

theorem mask_subset_of_blocked (p q : Plate) (e : Dir) (h : ℝ) (hh : 0 < h)
    (hb : ∀ d : Dir, d ≠ e → ∀ t : ℝ, 0 < t → t < h →
      Collision p q (d.displacement t)) : F p q ⊆ {e} := by
  intro d hd
  apply Finset.mem_singleton.mpr
  by_contra hde
  obtain ⟨eta, heta, hs⟩ := (mem_F p q d).mp hd
  let tau := min eta h / 2
  have ht : 0 < tau := by dsimp [tau]; positivity
  have hte : tau < eta := by
    dsimp [tau]
    have hmin := min_le_left eta h
    linarith only [hmin, heta]
  have hth : tau < h := by
    dsimp [tau]
    have hmin := min_le_right eta h
    linarith only [hmin, hh]
  exact hs tau ht hte (hb d hde tau ht hth)

theorem WindowCore.mask_subset_covered {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : Gadgets.WindowCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : BoxesCovered bs p.boxes) (hq : BoxesCovered cs q.boxes) :
    F p q ⊆ {e} := by
  apply mask_subset_of_blocked p q e h hh
  intro d hd t ht hth
  exact hits_covered hp hq (H.blocked d hd t ht hth)

theorem mask_subset_reverse {p q : Plate} {e : Dir}
    (H : F p q ⊆ {e}) : F q p ⊆ {-e} := by
  intro d hd
  have he : -d = e := Finset.mem_singleton.mp (H ((mem_F_reverse q p d).mp hd))
  apply Finset.mem_singleton.mpr
  simpa only [Dir.neg_neg] using congrArg (fun k : Dir => -k) he

theorem covered_trans_embed {bs : List Box} {p q : Plate}
    (hc : BoxesCovered bs p.boxes) (he : GlueGeom.BoxesEmbed p q) :
    BoxesCovered bs q.boxes := by
  intro b hb
  obtain ⟨c, hc, hcb⟩ := hc b hb
  exact ⟨c, he c hc, hcb⟩

theorem mask_subset_of_embeds {p q P Q : Plate} {e : Dir}
    (hp : GlueGeom.BoxesEmbed p P) (hq : GlueGeom.BoxesEmbed q Q)
    (H : F p q ⊆ {e}) : F P Q ⊆ {e} :=
  Finset.Subset.trans (GlueGeom.freeRays_subset_of_embeds hp hq) H

theorem mask_subset_of_openCover {p q P Q : Plate} {e : Dir}
    (hp : GlueGeom.OpenBoxesCover p P) (hq : GlueGeom.OpenBoxesCover q Q)
    (H : F p q ⊆ {e}) : F P Q ⊆ {e} :=
  Finset.Subset.trans (GlueGeom.freeRays_subset_of_openCover hp hq) H

#print axioms mask_subset_of_blocked
#print axioms WindowCore.mask_subset_covered
#print axioms mask_subset_of_openCover

end GlueStaticJoints
end Conj1
