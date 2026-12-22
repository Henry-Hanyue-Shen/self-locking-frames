import Mathlib
import Conj1.GadgetsIntervals

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

namespace Full

noncomputable def positiveT (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (3/5) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (5*h) (-2*h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (1/2) (1) (-1/10) (1/10) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def positiveTHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (-2*h) (-h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (h) (2*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-2*h) (2*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-2*h) (2*h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-h/2) (h/2) (L) (-h) (by linarith) (by linarith) (by linarith)]

noncomputable def negativeT (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (-h) (-2*h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (L) (-1/2) (-1/10) (1/10) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def negativeTHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (-2*h) (-h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (h) (2*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-2*h) (2*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-2*h) (2*h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (h) (3/5) (-h/2) (h/2) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (1/2) (1) (-1/10) (1/10) (by linarith) (by linarith) (by linarith)]

noncomputable def halfLap (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (h) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (0) (11*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (0) (11*h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (10*h) (3/5) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (1/2) (1) (-1/10) (-h) (by linarith) (by linarith) (by linarith)]

noncomputable def halfLapCap (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (L) (-4*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (3*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (-h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def lowLeftLap (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (10*h) (11*h) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (11*h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (0) (11*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (0) (11*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-3/5) (11*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-1) (-1/2) (-h) (h) (-1/10) (-h) (by linarith) (by linarith) (by linarith)]

noncomputable def lowLeftCap (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (0) (h) (L) (-4*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (0) (h) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (0) (11*h) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (0) (11*h) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def capSlot (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (L) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def finiteSlot (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-3*h) (6*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (-h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (20*h) (23*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-19/20) (-2*h) (21*h) (22*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-1) (-9/10) (-1/10) (1/10) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def slotHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (20*h) (23*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (22*h) (23*h) (-h) (0) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (20*h) (21*h) (-1/2) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-1/10) (1/5) (-1) (-9/20) (by linarith) (by linarith) (by linarith)]

noncomputable def stdWedge (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (30*h) (32*h) (h) (3*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (8*h) (21*h) (33*h) (h) (3*h) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeXYX (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (h) (5*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (1/2) (1) (-1/10) (1/10) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-5*h) (-4*h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-2*h) (-h) (-1/4-2*h) (-1/4+2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-5*h) (-h) (-1/4-2*h) (-1/4-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-5*h) (-h) (-1/4+h) (-1/4+2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-2*h) (8*h) (-1/4-2*h) (-1/4-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (7*h) (8*h) (-1/4-2*h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (11/20) (13/20) (0) (3/5) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-1) (13/20) (1/2) (3/5) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeXYY (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-2*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (2*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (L) (-h) (-h) (h) (-h/2) (h/2) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (6*h) (-h) (h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (-h) (h) (-1/4-h) (2*h) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeXYW (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (-4*h) (-2*h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (8*h) (-5*h) (-h) (-1/4-h) (-1/4+h) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeXZX (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (10*h) (11*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (h) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (0) (11*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (0) (11*h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (1/2) (1) (-1/10) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (10*h) (11*h) (-5*h) (-2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (10*h) (3/5) (-5*h) (-4*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (10*h) (39*h) (h) (2*h) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeXZZ (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (L) (-4*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (3*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (-h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (0) (11*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (-4*h) (0) (43*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (4*h) (38*h) (39*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (4*h) (41*h) (42*h) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeXZW (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (5*h) (6*h) (39*h) (41*h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-4*h) (6*h) (39*h) (41*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (6*h) (39*h) (41*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (6*h) (39*h) (41*h) (h) (2*h) (by linarith) (by linarith) (by linarith)]

noncomputable def stdHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (20*h) (23*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (20*h) (21*h) (-h) (0) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (22*h) (23*h) (-h) (0) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (20*h) (21*h) (-1/2) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-1/10) (1/5) (-1) (-9/20) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (22*h) (30*h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (29*h) (30*h) (-2*h) (4*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (32*h) (33*h) (0) (4*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (29*h) (33*h) (0) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (29*h) (33*h) (3*h) (4*h) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeYZY (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Box :=
  [rawBrick o (-6*s) (-5*s) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-15*s) (-5*s) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-16*s) (-5*s) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-16*s) (-5*s) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-16*s-3*lam/5) (-5*s) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-16*s-lam) (-16*s-lam/2) (-h) (h) (-1/10) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (2*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (-h) (h) (-1/4) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-23*s/4) (-11*s/2) (-h) (h) (-1/4) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-23*s/4) (2*h) (-h) (h) (-1/4) (-6/25) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeYZZ (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Box :=
  [rawBrick o (-16*s) (-15*s) (L) (-4*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-16*s) (-15*s) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-16*s) (-5*s) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-16*s) (-5*s) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-16*s) (12*s+6*h) (-4*h) (-3*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (12*s+4*h) (12*s+6*h) (-4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (12*s+6*h) (4*h) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def bridgeYZW (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1)
    (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) : List Box :=
  [rawBrick o (-h) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (h) (8*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith)]

noncomputable def rootZYRoot (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (21*h) (22*h) (L) (6*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (20*h) (23*h) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (20*h) (23*h) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def rootZYHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (20*h) (23*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (20*h) (21*h) (-h) (h) (-h) (0) (by linarith) (by linarith) (by linarith),
   rawBrick o (22*h) (23*h) (-h) (h) (-h) (0) (by linarith) (by linarith) (by linarith),
   rawBrick o (20*h) (21*h) (-h) (h) (-1/2) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-1/10) (1/5) (-h) (h) (-1) (-9/20) (by linarith) (by linarith) (by linarith),
   rawBrick o (22*h) (30*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (29*h) (30*h) (-h) (h) (-2*h) (4*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (32*h) (33*h) (-h) (h) (0) (4*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (29*h) (33*h) (-h) (h) (0) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (29*h) (33*h) (-h) (h) (3*h) (4*h) (by linarith) (by linarith) (by linarith)]

noncomputable def rootZYWedge (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (30*h) (32*h) (-h) (h) (h) (3*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (21*h) (33*h) (h) (8*h) (h) (3*h) (by linarith) (by linarith) (by linarith)]

noncomputable def rootYXRoot (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (L) (6*h) (-h) (h) (21*h) (22*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (-h) (-h) (h) (20*h) (23*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (-h) (h) (20*h) (23*h) (by linarith) (by linarith) (by linarith)]

noncomputable def rootYXHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (-2*h) (-h) (20*h) (23*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-h) (0) (20*h) (21*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-h) (0) (22*h) (23*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-1/2) (-h) (20*h) (21*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-1) (-9/20) (-1/10) (1/5) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-2*h) (-h) (22*h) (30*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (-2*h) (4*h) (29*h) (30*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (0) (4*h) (32*h) (33*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (0) (h) (29*h) (33*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (3*h) (4*h) (29*h) (33*h) (by linarith) (by linarith) (by linarith)]

noncomputable def rootYXWedge (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (h) (3*h) (30*h) (32*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (8*h) (h) (3*h) (21*h) (33*h) (by linarith) (by linarith) (by linarith)]

noncomputable def rootYZRoot (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (21*h) (22*h) (-h) (h) (-3*h) (6*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (20*h) (23*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (20*h) (23*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (21*h) (22*h) (-h) (h) (-19/20) (-2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-1/10) (1/10) (-h) (h) (-1) (-9/10) (by linarith) (by linarith) (by linarith)]

noncomputable def rootYZHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (20*h) (23*h) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (20*h) (21*h) (-h) (0) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (22*h) (23*h) (-h) (0) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (20*h) (21*h) (-1/2) (-h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-1/10) (1/5) (-1) (-9/20) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (22*h) (30*h) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (29*h) (30*h) (-2*h) (4*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (32*h) (33*h) (0) (4*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (29*h) (33*h) (0) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (29*h) (33*h) (3*h) (4*h) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def rootYZWedge (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (30*h) (32*h) (h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (21*h) (33*h) (h) (3*h) (h) (8*h) (by linarith) (by linarith) (by linarith)]

noncomputable def reflectedLap (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-(11*h)) (-(10*h)) (-h) (h) (-3*h) (3*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-(11*h)) (-(h)) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-(11*h)) (-(0)) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-(11*h)) (-(0)) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-(3/5)) (-(10*h)) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-(1)) (-(1/2)) (-h) (h) (-1/10) (-h) (by linarith) (by linarith) (by linarith)]

noncomputable def reflectedCap (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-(h)) (-(0)) (L) (-4*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-(h)) (-(0)) (-5*h) (3*h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-(11*h)) (-(0)) (-2*h) (-h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-(11*h)) (-(0)) (h) (2*h) (-h) (h) (by linarith) (by linarith) (by linarith)]

noncomputable def positiveXYSender (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-h) (h) (-h) (3/5) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (h) (5*h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-h) (h) (1/2) (1) (-1/10) (1/10) (by linarith) (by linarith) (by linarith)]

noncomputable def positiveXYHost (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-2*h) (2*h) (-h) (h) (-2*h) (-h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (2*h) (-h) (h) (h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-2*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (h) (2*h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (L) (-h) (-h) (h) (-h/2) (h/2) (by linarith) (by linarith) (by linarith)]

noncomputable def negativeXYSender (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) : List Box :=
  [rawBrick o (-3/5) (h) (-h) (h) (-h) (h) (by linarith) (by linarith) (by linarith),
   rawBrick o (-5*h) (-h) (-h) (h) (-2*h) (2*h) (by linarith) (by linarith) (by linarith),
   rawBrick o (L) (-1/2) (-h) (h) (-1/10) (1/10) (by linarith) (by linarith) (by linarith)]

end Full

#print axioms Full.negativeXYSender

end Gadgets
end Conj1

