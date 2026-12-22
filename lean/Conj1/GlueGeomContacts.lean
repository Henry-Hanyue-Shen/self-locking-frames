import Mathlib
import Conj1.Model
import Conj1.GlueGeom
import Conj1.GlueGeomMaterial
import Conj1.GlueGeomPanelFamily

/-!
# Embed actual port pieces in the single final panel

Literal rectangle-list inclusion preserves the local boxes, hence positive
face contacts and every instantaneous blocker. The final free direction is
checked independently on the complete plate; local freedom is never inferred
to survive added permanent material.
-/

namespace Conj1
namespace GlueGeom

def BoxesEmbed (p q : Plate) : Prop := ∀ b ∈ p.boxes, b ∈ q.boxes

theorem boxesEmbed_of_rectangles {p q : Plate}
    (hn : p.normal = q.normal) (hs : p.support = q.support)
    (hh : p.halfThickness = q.halfThickness)
    (hr : ∀ r ∈ p.profile.rectangles, r ∈ q.profile.rectangles) : BoxesEmbed p q := by
  intro b hb
  obtain ⟨r, hpr, rfl⟩ := List.mem_map.mp hb
  apply List.mem_map.mpr
  refine ⟨r, hr r hpr, ?_⟩
  simp only [hn, hs, hh]

theorem BoxesEmbed.solid_subset {p q : Plate} (h : BoxesEmbed p q) : p.solid ⊆ q.solid := by
  rintro x ⟨b, hb, hx⟩
  exact ⟨b, h b hb, hx⟩

theorem collision_of_embeds {p q P Q : Plate} (hp : BoxesEmbed p P) (hq : BoxesEmbed q Q)
    {u : Point} (hc : Collision p q u) : Collision P Q u := by
  obtain ⟨a, ha, b, hb, x, hx, hy⟩ := hc
  exact ⟨a, hp a ha, b, hq b hb, x, hx, hy⟩

theorem faceContact_of_embeds {p q P Q : Plate} (hp : BoxesEmbed p P) (hq : BoxesEmbed q Q)
    (hc : FaceContact p q) : FaceContact P Q := by
  obtain ⟨a, f, hf⟩ := hc
  refine ⟨a, f, ?_⟩
  intro x hx
  exact ⟨hp.solid_subset (hf hx).1, hq.solid_subset (hf hx).2⟩

/-- Added material can remove local free rays but cannot remove a blocker. -/
theorem freeRays_subset_of_embeds {p q P Q : Plate}
    (hp : BoxesEmbed p P) (hq : BoxesEmbed q Q) : F P Q ⊆ F p q := by
  intro d hd
  obtain ⟨eta, heta, hfree⟩ := (mem_F P Q d).mp hd
  apply (mem_F p q d).mpr
  refine ⟨eta, heta, ?_⟩
  intro t ht hte hc
  exact hfree t ht hte (collision_of_embeds hp hq hc)

/-- Exact masks after assembly: the five blockers come from the real plugin;
the surviving ray must be proved free against ALL final material. -/
theorem singleton_mask_of_embeds {p q P Q : Plate} {d : Dir}
    (hp : BoxesEmbed p P) (hq : BoxesEmbed q Q)
    (hlocal : F p q = {d}) (hwhole : LocallyFree P Q d) : F P Q = {d} := by
  apply Finset.Subset.antisymm
  · rw [← hlocal]
    exact freeRays_subset_of_embeds hp hq
  · intro e he
    have heq : e = d := Finset.mem_singleton.mp he
    subst e
    exact (mem_F P Q d).mpr hwhole

section ActualPanels

variable {A E : Type*} [DecidableEq A] [Fintype E] [DecidableEq E]

/-- There is one output Plate for each original label. The route may itself
be the one rectangle core of a Z panel, with all arms included in its ports. -/
noncomputable def assembledPanel (normal : A → Axis) (support : A → ℝ) (h : ℝ) (hh : 0 < h)
    (route : A → Profile) (lab : E → A) (part : E → Plate)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (part e).profile.carrier).Nonempty)
    (a : A) : Plate :=
  plateFromProfile (normal a) (support a) h hh
    (labelProfile route lab (fun e => (part e).profile) hjoin a)

@[simp] theorem assembledPanel_normal (normal : A → Axis) (support : A → ℝ)
    (h : ℝ) (hh : 0 < h) (route : A → Profile) (lab : E → A) (part : E → Plate)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (part e).profile.carrier).Nonempty)
    (a : A) : (assembledPanel normal support h hh route lab part hjoin a).normal = normal a := rfl

@[simp] theorem assembledPanel_support (normal : A → Axis) (support : A → ℝ)
    (h : ℝ) (hh : 0 < h) (route : A → Profile) (lab : E → A) (part : E → Plate)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (part e).profile.carrier).Nonempty)
    (a : A) : (assembledPanel normal support h hh route lab part hjoin a).support = support a := rfl

@[simp] theorem assembledPanel_halfThickness (normal : A → Axis) (support : A → ℝ)
    (h : ℝ) (hh : 0 < h) (route : A → Profile) (lab : E → A) (part : E → Plate)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (part e).profile.carrier).Nonempty)
    (a : A) : (assembledPanel normal support h hh route lab part hjoin a).halfThickness = h := rfl

/-- Every actual local box is present in its final whole panel, even when a
different neighbour is taken away earlier in the global extraction order. -/
theorem local_part_embeds (normal : A → Axis) (support : A → ℝ) (h : ℝ) (hh : 0 < h)
    (route : A → Profile) (lab : E → A) (part : E → Plate)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (part e).profile.carrier).Nonempty)
    (hn : ∀ e, (part e).normal = normal (lab e))
    (hs : ∀ e, (part e).support = support (lab e))
    (ht : ∀ e, (part e).halfThickness = h) (e : E) :
    BoxesEmbed (part e) (assembledPanel normal support h hh route lab part hjoin (lab e)) := by
  apply boxesEmbed_of_rectangles (hn e) (hs e) (ht e)
  intro r hr
  change r ∈ (labelProfile route lab (fun e => (part e).profile) hjoin (lab e)).rectangles
  rw [labelProfile_mem_rectangles]
  exact Or.inr ⟨e, rfl, hr⟩

/-- A local plugin's positive face survives the actual one-profile construction. -/
theorem assembledPanel_contact (normal : A → Axis) (support : A → ℝ) (h : ℝ) (hh : 0 < h)
    (route : A → Profile) (lab : E → A) (part : E → Plate)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (part e).profile.carrier).Nonempty)
    (hn : ∀ e, (part e).normal = normal (lab e))
    (hs : ∀ e, (part e).support = support (lab e))
    (ht : ∀ e, (part e).halfThickness = h) (e f : E)
    (hface : FaceContact (part e) (part f)) :
    FaceContact (assembledPanel normal support h hh route lab part hjoin (lab e))
      (assembledPanel normal support h hh route lab part hjoin (lab f)) :=
  faceContact_of_embeds (local_part_embeds normal support h hh route lab part hjoin hn hs ht e)
    (local_part_embeds normal support h hh route lab part hjoin hn hs ht f) hface

end ActualPanels

#print axioms singleton_mask_of_embeds
#print axioms local_part_embeds
#print axioms assembledPanel_contact

end GlueGeom
end Conj1
