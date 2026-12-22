import Mathlib
import Conj1.GlueMotionSchedule
import Conj1.GlueGeomPanelFamily

/-!
# Exact adapter to U's labelled routed profiles

Every route rectangle and every port of the label is retained. In particular
no label filter depends on the extraction order or the remaining neighbors.
The cover is proved from U's actual rectangle-membership equality.
-/
namespace Conj1
namespace GlueMotion
open GlueGeom

section Labelled
variable {A E : Type*} [DecidableEq A] [Fintype E] [DecidableEq E]

def labelPartBoxes (route : A → Profile) (lab : E → A) (port : E → Profile)
    (a : A) (normal : Axis) (s h : ℝ) (hh : 0 < h) :
    Option {e : E // lab e = a} → List Box
  | none => (plateFromProfile normal s h hh (route a)).boxes
  | some e => (plateFromProfile normal s h hh (port e.val)).boxes

theorem labelPartBoxes_cover (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (a : A) (normal : Axis) (s h : ℝ) (hh : 0 < h) :
    Covers (labelPartBoxes route lab port a normal s h hh)
      (plateFromProfile normal s h hh (labelProfile route lab port hjoin a)).boxes := by
  intro b hb
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  rcases (labelProfile_mem_rectangles route lab port hjoin a r).mp hr with hr | ⟨e, he, hr⟩
  · refine ⟨none, ?_⟩
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  · refine ⟨some ⟨e, he⟩, ?_⟩
    exact List.mem_map.mpr ⟨r, hr, rfl⟩

/-- Full U-profile motion, derived from route/port coordinate inequalities.
Both labels keep every permanent port, including those of removed neighbors. -/
theorem labelled_profile_complete_motion
    (route : A → Profile) (lab : E → A) (port : E → Profile)
    (hjoin : ∀ e, (interior (route (lab e)).carrier ∩ interior (port e).carrier).Nonempty)
    (normal : A → Axis) (support : A → ℝ) (a b : A) (role : PanelRole)
    {h Δ Θ : ℝ} (hh : 0 < h) (hΔ : 0 < Δ) (hΘ : 0 < Θ)
    (hparts : ∀ i j,
      PanelTable
        (labelPartBoxes route lab port a (normal a) (support a) h hh i)
        (labelPartBoxes route lab port b (normal b) (support b) h hh j)
        role h Δ Θ) :
    ∀ u ∈ (panelPath role h Δ Θ hh hΔ hΘ).trace,
      ¬ Collision
        (plateFromProfile (normal a) (support a) h hh (labelProfile route lab port hjoin a))
        (plateFromProfile (normal b) (support b) h hh (labelProfile route lab port hjoin b)) u := by
  exact whole_plate_of_material_tables _ _
    (labelPartBoxes_cover route lab port hjoin a _ _ _ hh)
    (labelPartBoxes_cover route lab port hjoin b _ _ _ hh)
    role hh hΔ hΘ hparts
end Labelled

#print axioms labelPartBoxes_cover
#print axioms labelled_profile_complete_motion
end GlueMotion
end Conj1
