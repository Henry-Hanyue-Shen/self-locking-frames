import Mathlib
import Conj1.BlockMotionWindows
import Conj1.BlockGeomCaps
import Conj1.BlockGeomHostPorts

namespace Conj1
namespace BlockMotion

open BlockGeom

def ColumnObstacle (d : Caps.Data) (p : Caps.YPort d) (c : ℝ) (b : Box) : Prop :=
  OutsideColumn b p.xi c ∨ b.hi .z ≤ c-d.h ∨
    ∃ i : Fin 6, b =
      (ordinaryHostRect .zBeforeY p.xi c d.h d.hpos d.hsmall i).extrude
        .y p.b d.h d.hpos.le

theorem column_obstacle_after_release (d : Caps.Data) (p : Caps.YPort d)
    (c : ℝ) (b : Box) (hb : ColumnObstacle d p c b) :
    OutsideColumn b p.xi c ∨ p.xi ≤ b.lo .x ∨ b.hi .z ≤ c-d.h := by
  rcases hb with hf | hl | ⟨i, rfl⟩
  · exact Or.inl hf
  · exact Or.inr (Or.inr hl)
  · right
    simpa [Rect.extrude, Axis.tangent] using
      zBeforeY_host_right_or_below p.xi c d.h d.hpos d.hsmall i


end BlockMotion
end Conj1
