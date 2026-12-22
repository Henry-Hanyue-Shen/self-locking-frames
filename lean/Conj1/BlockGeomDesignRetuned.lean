import Mathlib
import Conj1.BlockGeomRetune
import Conj1.BlockGeomDesign

/-!
# Actual block Design without an input numerical routing margin

Routes and their qualitative window conditions remain visible premises.
The finite positive margin and the final thickness are chosen internally.
The output has exactly the prescribed original key, no auxiliary pieces,
and the actual retuned finalPlate family.
-/

namespace Conj1
namespace BlockGeom
namespace CapAssembly

open BlockMotion

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {frame : EndpointFrame V}

/-- Full witness, recording the SAME routes and the resulting actual plates.
The st-numbering and rank remain unchanged under thickness retuning. -/
theorem Setup.exists_retuned_design (s : Setup frame) (routes : HostRoutes s)
    (sep : ActualRouteSeparation s routes) (cross : CrossRouteGeometry s routes)
    (hX : KeyXRouteLow s routes) (hY : KeyYRouteLow s routes)
    {H : V} (o : STNumbering frame.graph Finset.univ s.key H)
    (hKH : frame.graph.Adj s.key H) (hrank : s.rank = stRank o)
    (gap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    ∃ (h : ℝ) (hh : 0 < h) (hs : h < 1/1000) (rho : ℝ) (d : Design frame),
      RetunedRouteGeometry s routes h hh hs rho ∧ d.numAux = 0 ∧ d.h = h ∧
      (∀ v, d.plate (Sum.inl v) =
        (s.withThickness h hh hs).finalPlate (routes.withThickness h hh hs) v) ∧
      d.keys = {Sum.inl s.key} ∧ d.keyCount = 1 := by
  obtain ⟨h, hh, hs, rho, data⟩ :=
    s.exists_retuned_route_geometry routes sep cross hX hY gap
  let d := (s.withThickness h hh hs).designFromRoutes
    (routes.withThickness h hh hs) rho data.separated data.cross data.margins
    data.keyX_low data.keyY_low o hKH hrank data.support_gap
  refine ⟨h, hh, hs, rho, d, data, rfl, rfl, ?_, rfl, ?_⟩
  · intro v
    rfl
  · exact (s.withThickness h hh hs).designFromRoutes_keyCount
      (routes.withThickness h hh hs) rho data.separated data.cross data.margins
      data.keyX_low data.keyY_low o hKH hrank data.support_gap

theorem Setup.exists_design_from_route_windows (s : Setup frame) (routes : HostRoutes s)
    (sep : ActualRouteSeparation s routes) (cross : CrossRouteGeometry s routes)
    (hX : KeyXRouteLow s routes) (hY : KeyYRouteLow s routes)
    {H : V} (o : STNumbering frame.graph Finset.univ s.key H)
    (hKH : frame.graph.Adj s.key H) (hrank : s.rank = stRank o)
    (gap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|) :
    ∃ d : Design frame, d.numAux = 0 ∧ d.keys = {Sum.inl s.key} ∧ d.keyCount = 1 := by
  obtain ⟨h, hh, hs, rho, d, _, haux, _, _, hkeys, hcount⟩ :=
    s.exists_retuned_design routes sep cross hX hY o hKH hrank gap
  exact ⟨d, haux, hkeys, hcount⟩

variable (s : Setup frame) (routes : HostRoutes s)
    (sep : ActualRouteSeparation s routes) (cross : CrossRouteGeometry s routes)
    (hX : KeyXRouteLow s routes) (hY : KeyYRouteLow s routes)
    {H : V} (o : STNumbering frame.graph Finset.univ s.key H)
    (hKH : frame.graph.Adj s.key H) (hrank : s.rank = stRank o)
    (gap : ∀ p q, (frame.rectangle p).support ≠ (frame.rectangle q).support →
      20*s.h < |(frame.rectangle p).support-(frame.rectangle q).support|)

/-- A concrete choice of the conditional Design, with no rho argument. -/
def Setup.designFromRouteWindows : Design frame :=
  Classical.choose (s.exists_design_from_route_windows routes sep cross hX hY o hKH hrank gap)

@[simp] theorem Setup.designFromRouteWindows_numAux :
    (s.designFromRouteWindows routes sep cross hX hY o hKH hrank gap).numAux = 0 :=
  (Classical.choose_spec
    (s.exists_design_from_route_windows routes sep cross hX hY o hKH hrank gap)).1

@[simp] theorem Setup.designFromRouteWindows_keys :
    (s.designFromRouteWindows routes sep cross hX hY o hKH hrank gap).keys =
      {Sum.inl s.key} :=
  (Classical.choose_spec
    (s.exists_design_from_route_windows routes sep cross hX hY o hKH hrank gap)).2.1

@[simp] theorem Setup.designFromRouteWindows_keyCount :
    (s.designFromRouteWindows routes sep cross hX hY o hKH hrank gap).keyCount = 1 :=
  (Classical.choose_spec
    (s.exists_design_from_route_windows routes sep cross hX hY o hKH hrank gap)).2.2

#print axioms Setup.exists_retuned_design
#print axioms Setup.exists_design_from_route_windows
#print axioms Setup.designFromRouteWindows
#print axioms Setup.designFromRouteWindows_keys
#print axioms Setup.designFromRouteWindows_keyCount

end
end CapAssembly
end BlockGeom
end Conj1
