import Mathlib
import Conj1.GlueGeomOriginals
import Conj1.GlueGeomContacts

/-! Literal retention of every cap host rectangle and box in the one final
original plate. Positive contacts and blockers can use this inclusion; no
local freedom is asserted to survive the other permanent material. -/

namespace Conj1
namespace GlueGeom

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame}

namespace XYLayout

variable (t : XYLayout s)

theorem capHostPatches_subset_fixedPatches (v : V)
    (hv : (frame.rectangle v).normal ≠ .z) :
    ∀ p ∈ s.capHostPatches v, p ∈ t.fixedPatches v := by
  classical
  intro p hp
  cases hn : (frame.rectangle v).normal with
  | x => simp [fixedPatches, hn, hp]
  | y => simp [fixedPatches, hn, hp]
  | z => exact (hv hn).elim

namespace RoutedCores

variable {t} (r : t.RoutedCores)

theorem fixedPatch_rectangles_subset (v : V) (p : CapHosts.Patch s.h)
    (hp : p ∈ t.fixedPatches v) :
    ∀ a ∈ p.profile.rectangles, a ∈ (r.originalPlate v).profile.rectangles := by
  classical
  have hv : (frame.rectangle v).normal ≠ .z := by
    intro hz
    simp [fixedPatches, hz] at hp
  intro a ha
  rw [r.originalPlate_profile v hv]
  exact (r.mem_hostProfile_rectangles v a).mpr (Or.inr ⟨p, hp, ha⟩)

/-- All fixed patches, including XY material, retain their literal boxes. -/
theorem fixedPatch_embeds (v : V) (p : CapHosts.Patch s.h)
    (hp : p ∈ t.fixedPatches v) :
    BoxesEmbed (p.plate s.hpos) (r.originalPlate v) := by
  apply boxesEmbed_of_rectangles
  · simpa using (t.fixedPatches_original_data v p hp).1
  · simpa using (t.fixedPatches_original_data v p hp).2
  · simp
  · exact r.fixedPatch_rectangles_subset v p hp

theorem capHostPatch_mem_fixedPatches (z v : V)
    (hz : (frame.rectangle z).normal = .z) {p : GlobalLayout.CapPort (s.capData z)}
    (hp : s.capChoice z v = some p) : s.capHostPatch z v p ∈ t.fixedPatches v := by
  have he : frame.graph.Adj z v := (s.capChoice_present z v hz).mp (by simp [hp])
  have hv : (frame.rectangle v).normal ≠ .z := by
    intro hv
    exact ((frame.adjacency z v).mp he).1 (hz.trans hv.symm)
  apply t.capHostPatches_subset_fixedPatches v hv
  exact (s.mem_capHostPatches v _).mpr ⟨z, hz, p, hp, rfl⟩

theorem capHostPatch_embeds (z v : V) (hz : (frame.rectangle z).normal = .z)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z v = some p) :
    BoxesEmbed ((s.capHostPatch z v p).plate s.hpos) (r.originalPlate v) :=
  r.fixedPatch_embeds v _ (capHostPatch_mem_fixedPatches (t := t) z v hz hp)

theorem capHostPatch_solid_subset (z v : V) (hz : (frame.rectangle z).normal = .z)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z v = some p) :
    ((s.capHostPatch z v p).plate s.hpos).solid ⊆ (r.originalPlate v).solid :=
  (r.capHostPatch_embeds z v hz hp).solid_subset

/-- A proved local positive face survives the actual full original assembly. -/
theorem capHostPatch_contact (z v : V) (hz : (frame.rectangle z).normal = .z)
    {p : GlobalLayout.CapPort (s.capData z)} (hp : s.capChoice z v = some p)
    (hc : FaceContact (s.capPlate z) ((s.capHostPatch z v p).plate s.hpos)) :
    FaceContact (r.originalPlate z) (r.originalPlate v) := by
  apply faceContact_of_embeds (p := s.capPlate z)
    (q := (s.capHostPatch z v p).plate s.hpos)
  · rw [r.originalPlate_eq_cap z hz]
    exact fun _ hb => hb
  · exact r.capHostPatch_embeds z v hz hp
  · exact hc

end RoutedCores
end XYLayout

#print axioms XYLayout.RoutedCores.fixedPatch_embeds
#print axioms XYLayout.RoutedCores.capHostPatch_contact

end
end GlueGeom
end Conj1
