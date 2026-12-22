import Mathlib
import Conj1.BlockMotionCoord
import Conj1.BlockGeomXY

namespace Conj1
namespace BlockMotion

open BlockGeom

theorem xy_x_first (L a b z h t : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (ha : L+1 < a) (ht : 0 ≤ t) (i : Fin 3) (j : Fin 5) :
    BoxSeparated ((xyXSenderRect b z h hh hs i).extrude .x a h hh.le)
      ((xyYReceiverRect L a z h hh hs ha j).extrude .y b h hh.le)
      (Dir.posY.displacement t) := by
  apply separated_of_six
  fin_cases i <;> fin_cases j <;>
    norm_num [xyXSenderRect, xyXSenderCoordinates, xyYReceiverRect,
      xyYReceiverCoordinates, Rect.extrude, Axis.tangent, rectangle,
      Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;> block_motion_linear_separation

theorem xy_y_first (L a b z h t : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (ha : L+1 < a) (ht : 0 ≤ t) (i : Fin 3) (j : Fin 6) :
    BoxSeparated ((xyYSenderRect L a z h hh hs ha i).extrude .y b h hh.le)
      ((ordinaryHostRect .zBeforeX b z h hh hs j).extrude .x a h hh.le)
      (Dir.negX.displacement t) := by
  apply separated_of_six
  fin_cases i <;> fin_cases j <;>
    norm_num [xyYSenderRect, xyYSenderCoordinates, ordinaryHostRect,
      ordinaryHostCoordinates, Rect.extrude, Axis.tangent, rectangle,
      Dir.displacement, Dir.vec, Dir.axis, Dir.sign] <;> block_motion_linear_separation

#print axioms xy_x_first
#print axioms xy_y_first

end BlockMotion
end Conj1
