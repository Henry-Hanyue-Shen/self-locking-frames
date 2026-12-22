import Mathlib
import Conj1.GlueGeomCapHosts

/-! The finite host/source templates do not contain the cap-arm reach.
These equalities allow exact comparison with a PluginSite carrying its actual
long-arm reach, while CapHosts uses the harmless representative -2. -/

namespace Conj1
namespace GlueGeom
namespace CapHosts

theorem profile_eq_of_rectangles {p q : Profile}
    (h : p.rectangles = q.rectangles) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem stdHostProfile_reach (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L K : ℝ) (hL : L < -1) (hK : K < -1) :
    Gadgets.Full.stdHostProfile o h hh hs L hL =
      Gadgets.Full.stdHostProfile o h hh hs K hK := by
  apply profile_eq_of_rectangles
  simp only [Gadgets.Full.stdHostProfile_rectangles, Gadgets.Full.stdHostRects]

theorem rootZYHostProfile_reach (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L K : ℝ) (hL : L < -1) (hK : K < -1) :
    Gadgets.Full.rootZYHostProfile o h hh hs L hL =
      Gadgets.Full.rootZYHostProfile o h hh hs K hK := by
  apply profile_eq_of_rectangles
  simp only [Gadgets.Full.rootZYHostProfile_rectangles, Gadgets.Full.rootZYHostRects]

theorem rootYZRootProfile_reach (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L K : ℝ) (hL : L < -1) (hK : K < -1) :
    Gadgets.Full.rootYZRootProfile o h hh hs L hL =
      Gadgets.Full.rootYZRootProfile o h hh hs K hK := by
  apply profile_eq_of_rectangles
  simp only [Gadgets.Full.rootYZRootProfile_rectangles, Gadgets.Full.rootYZRootRects]

theorem bridgeXZXProfile_reach (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L K : ℝ) (hL : L < -1) (hK : K < -1) :
    Gadgets.Full.bridgeXZXProfile o h hh hs L hL =
      Gadgets.Full.bridgeXZXProfile o h hh hs K hK := by
  apply profile_eq_of_rectangles
  simp only [Gadgets.Full.bridgeXZXProfile_rectangles, Gadgets.Full.bridgeXZXRects]

theorem bridgeYZYProfile_reach (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L K : ℝ) (hL : L < -1) (hK : K < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    Gadgets.Full.bridgeYZYProfile o h hh hs L hL s lam hsh hlam =
      Gadgets.Full.bridgeYZYProfile o h hh hs K hK s lam hsh hlam := by
  apply profile_eq_of_rectangles
  simp only [Gadgets.Full.bridgeYZYProfile_rectangles, Gadgets.Full.bridgeYZYRects]

#print axioms stdHostProfile_reach
#print axioms rootYZRootProfile_reach
#print axioms bridgeYZYProfile_reach

end CapHosts
end GlueGeom
end Conj1
