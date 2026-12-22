import Mathlib
import Conj1.GlueGeomKeyCover
import Conj1.GlueGeomFamily
import Conj1.GlueMaskRealize

/-!
# Actual block-key repair rows via real open-material coverage

Fable's verified placed-plugin row and lock-composition theorem are reused.
The long root-Z source is covered by overlapping actual cap pieces, so the
transfer is by OpenBoxesCover rather than a false literal box embedding.
No route-window, initial safety, free direction, or lock is assumed.
-/

namespace Conj1
namespace GlueGeom

theorem menuRow_of_openCover {k : PluginKind} {pf ps pw Pf Ps Pw : Plate}
    (h : GlueMaskRealize.MenuRow k pf ps pw)
    (hf : OpenBoxesCover pf Pf) (hs : OpenBoxesCover ps Ps)
    (hw : OpenBoxesCover pw Pw) : GlueMaskRealize.MenuRow k Pf Ps Pw where
  panel := (freeRays_subset_of_openCover hf hs).trans h.panel
  wedge_in := fun hd => h.wedge_in (freeRays_subset_of_openCover hf hw hd)
  wedge_out := fun hd => h.wedge_out (freeRays_subset_of_openCover hw hs hd)

namespace XYLayout.RoutedCores

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable {frame : EndpointFrame V} {s : GlobalLayout frame} {t : XYLayout s}
variable (r : t.RoutedCores)

theorem key_menuRow (i : Fin (numBlocks frame.graph)) :
    GlueMaskRealize.MenuRow (t.keyHosts i).kind
      (r.originalPlate (t.keyHosts i).first)
      (r.originalPlate (t.keyHosts i).second) (t.keyPlate i) := by
  have localRow := GlueMaskRealize.placedPlugin_menuRow (t.keyHosts i).kind
    (t.keySite i) s.h s.hpos s.hsmall (t.pluginSite_identity (t.keyHosts i))
  exact menuRow_of_openCover localRow (r.keyFirst_openCover i) (r.keySecond_openCover i)
    (fun b hb x hx => ⟨b, hb, hx⟩)

theorem assembly_key_menuRow (i : Fin (numBlocks frame.graph)) :
    GlueMaskRealize.MenuRow (r.assemblyData.hosts i).kind
      (r.assemblyData.plate (.inl (r.assemblyData.hosts i).first))
      (r.assemblyData.plate (.inl (r.assemblyData.hosts i).second))
      (r.assemblyData.plate (.inr i)) := r.key_menuRow i

end XYLayout.RoutedCores

#print axioms menuRow_of_openCover
#print axioms XYLayout.RoutedCores.key_menuRow
#print axioms XYLayout.RoutedCores.assembly_key_menuRow

end GlueGeom
end Conj1
