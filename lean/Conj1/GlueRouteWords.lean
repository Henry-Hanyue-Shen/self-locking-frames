import Mathlib
import Conj1.GlueRouteWordsX
import Conj1.GlueRouteWordsY

/-!
# Actual global routing inputs with the word hypothesis discharged

Both channel inputs use one unchanged GateChoices, obtained from the proved
incidence forest and simultaneous gate words. All numerical/channel hypotheses
come from G's adapter; nonalternation is proved for the actual physical slots.
The returned channel profiles use virtual gates. G retains ownership of the
actual fixed-gate hooks and final RoutedCores/RouteWindows construction.
-/

namespace Conj1
namespace GlueRouteWords

open GlueGeom GlueGateLayout

noncomputable section

attribute [local instance] Classical.propDecidable

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V}
variable {orders : GlobalOrderData frame.graph (frameColor frame)}
variable (c : GateChoices orders) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)

def xChannels : GlueRoutingApp.ChannelInput (GlueRoutingApp.XLabel frame) :=
  GlueRoutingApp.xChannelInput (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs)
    (x_core_nonalternating c h hh hs)

def yChannels : GlueRoutingApp.ChannelInput (GlueRoutingApp.YLabel frame) :=
  GlueRoutingApp.yChannelInput (c.toGlobalLayout h hh hs) (c.toXYLayout h hh hs)
    (y_core_nonalternating c h hh hs)

/-- The actual core labels, sorted in physical slot order, form a cyclic
nonalternating word. This includes X's label-unique dummy cores. -/
theorem x_sorted_core_word_cyclic :
    CyclicNonAlternating
      (((List.finRange (xChannels c h hh hs).n).filter
        (fun i => decide ((xChannels c h hh hs).core i))).map (xChannels c h hh hs).label) := by
  apply cyclicNonAlternating_iff.mpr
  exact (Routing.core_word_iff_list (xChannels c h hh hs).label
    (xChannels c h hh hs).core).mp (xChannels c h hh hs).nonalternating

/-- The actual Y core word retains every macro anchor and distinguishes
different top hosts even when their root label is the same. -/
theorem y_sorted_core_word_cyclic :
    CyclicNonAlternating
      (((List.finRange (yChannels c h hh hs).n).filter
        (fun i => decide ((yChannels c h hh hs).core i))).map (yChannels c h hh hs).label) := by
  apply cyclicNonAlternating_iff.mpr
  exact (Routing.core_word_iff_list (yChannels c h hh hs).label
    (yChannels c h hh hs).core).mp (yChannels c h hh hs).nonalternating

theorem x_channel_profiles_exists :
    Nonempty (GlueRoutingApp.ChannelProfiles (xChannels c h hh hs)) :=
  GlueRoutingApp.channelProfiles_exists _

theorem y_channel_profiles_exists :
    Nonempty (GlueRoutingApp.ChannelProfiles (yChannels c h hh hs)) :=
  GlueRoutingApp.channelProfiles_exists _

/-- No GateChoices-existence or nonalternation hypothesis remains: the SAME
actual order supplies both compatible input words and both channel profiles. -/
theorem chosen_channel_profiles_exists
    (orders : GlobalOrderData frame.graph (frameColor frame)) :
    Nonempty (GlueRoutingApp.ChannelProfiles
      (xChannels (chooseGateLayout orders) h hh hs)) ∧
    Nonempty (GlueRoutingApp.ChannelProfiles
      (yChannels (chooseGateLayout orders) h hh hs)) :=
  ⟨x_channel_profiles_exists _ h hh hs, y_channel_profiles_exists _ h hh hs⟩

#print axioms xChannels
#print axioms yChannels
#print axioms x_sorted_core_word_cyclic
#print axioms y_sorted_core_word_cyclic
#print axioms chosen_channel_profiles_exists

end
end GlueRouteWords
end Conj1
