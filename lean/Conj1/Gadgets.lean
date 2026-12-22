import Mathlib
import Conj1.Model
import Conj1.LockComb
import Conj1.GadgetsIntervals
import Conj1.GadgetsBoxes
import Conj1.GadgetsPorts
import Conj1.GadgetsRootZX
import Conj1.GadgetsBridgeXY
import Conj1.GadgetsBridgeXZ
import Conj1.GadgetsPortPaths
import Conj1.GadgetsBridgeYZ
import Conj1.GadgetsRootZY
import Conj1.GadgetsRootYX
import Conj1.GadgetsRootYZ
import Conj1.GadgetsProfileTools
import Conj1.GadgetsProfilesT
import Conj1.GadgetsProfilesLap
import Conj1.GadgetsProfilesSlots
import Conj1.GadgetsProfilesBridgeXY
import Conj1.GadgetsProfilesBridgeXZ
import Conj1.GadgetsProfilesBridgeYZ
import Conj1.GadgetsProfilesRootZY
import Conj1.GadgetsProfilesRootYX
import Conj1.GadgetsProfilesRootYZ
import Conj1.GadgetsProfilesReflected
import Conj1.GadgetsProfilesXY
import Conj1.GadgetsTypes
import Conj1.GadgetsShoulder

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

namespace Full

theorem positiveT_positiveTHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (positiveTPlate o h hh hs L hL) (positiveTHostPlate o h hh hs L hL) .posX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (positiveTPlate o h hh hs L hL).boxes (positiveTHostPlate o h hh hs L hL).boxes 0
    rw [positiveTPlate_boxes, positiveTHostPlate_boxes]
    exact (positiveT_positiveTHost_window o h hh hs L hL).initial hh.le
  · exact positiveT_positiveTHost_face o h hh hs L hL _ _
      (positiveTPlate_boxes o h hh hs L hL) (positiveTHostPlate_boxes o h hh hs L hL)
  · exact (positiveT_positiveTHost_window o h hh hs L hL).exact_mask hh _ _
      (positiveTPlate_boxes o h hh hs L hL) (positiveTHostPlate_boxes o h hh hs L hL)

theorem negativeT_negativeTHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (negativeTPlate o h hh hs L hL) (negativeTHostPlate o h hh hs L hL) .negX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (negativeTPlate o h hh hs L hL).boxes (negativeTHostPlate o h hh hs L hL).boxes 0
    rw [negativeTPlate_boxes, negativeTHostPlate_boxes]
    exact (negativeT_negativeTHost_window o h hh hs L hL).initial hh.le
  · exact negativeT_negativeTHost_face o h hh hs L hL _ _
      (negativeTPlate_boxes o h hh hs L hL) (negativeTHostPlate_boxes o h hh hs L hL)
  · exact (negativeT_negativeTHost_window o h hh hs L hL).exact_mask hh _ _
      (negativeTPlate_boxes o h hh hs L hL) (negativeTHostPlate_boxes o h hh hs L hL)

theorem halfLap_halfLapCap_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (halfLapPlate o h hh hs L hL) (halfLapCapPlate o h hh hs L hL) .posY := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (halfLapPlate o h hh hs L hL).boxes (halfLapCapPlate o h hh hs L hL).boxes 0
    rw [halfLapPlate_boxes, halfLapCapPlate_boxes]
    exact (halfLap_halfLapCap_window o h hh hs L hL).initial hh.le
  · exact halfLap_halfLapCap_face o h hh hs L hL _ _
      (halfLapPlate_boxes o h hh hs L hL) (halfLapCapPlate_boxes o h hh hs L hL)
  · exact (halfLap_halfLapCap_window o h hh hs L hL).exact_mask hh _ _
      (halfLapPlate_boxes o h hh hs L hL) (halfLapCapPlate_boxes o h hh hs L hL)

theorem lowLeftLap_lowLeftCap_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (lowLeftLapPlate o h hh hs L hL) (lowLeftCapPlate o h hh hs L hL) .posX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (lowLeftLapPlate o h hh hs L hL).boxes (lowLeftCapPlate o h hh hs L hL).boxes 0
    rw [lowLeftLapPlate_boxes, lowLeftCapPlate_boxes]
    exact (lowLeftLap_lowLeftCap_window o h hh hs L hL).initial hh.le
  · exact lowLeftLap_lowLeftCap_face o h hh hs L hL _ _
      (lowLeftLapPlate_boxes o h hh hs L hL) (lowLeftCapPlate_boxes o h hh hs L hL)
  · exact (lowLeftLap_lowLeftCap_window o h hh hs L hL).exact_mask hh _ _
      (lowLeftLapPlate_boxes o h hh hs L hL) (lowLeftCapPlate_boxes o h hh hs L hL)

theorem capSlot_slotHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (capSlotPlate o h hh hs L hL) (slotHostPlate o h hh hs L hL) .posZ := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (capSlotPlate o h hh hs L hL).boxes (slotHostPlate o h hh hs L hL).boxes 0
    rw [capSlotPlate_boxes, slotHostPlate_boxes]
    exact (capSlot_slotHost_window o h hh hs L hL).initial hh.le
  · exact capSlot_slotHost_face o h hh hs L hL _ _
      (capSlotPlate_boxes o h hh hs L hL) (slotHostPlate_boxes o h hh hs L hL)
  · exact (capSlot_slotHost_window o h hh hs L hL).exact_mask hh _ _
      (capSlotPlate_boxes o h hh hs L hL) (slotHostPlate_boxes o h hh hs L hL)

theorem finiteSlot_slotHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (finiteSlotPlate o h hh hs L hL) (slotHostPlate o h hh hs L hL) .posZ := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (finiteSlotPlate o h hh hs L hL).boxes (slotHostPlate o h hh hs L hL).boxes 0
    rw [finiteSlotPlate_boxes, slotHostPlate_boxes]
    exact (finiteSlot_slotHost_window o h hh hs L hL).initial hh.le
  · exact finiteSlot_slotHost_face o h hh hs L hL _ _
      (finiteSlotPlate_boxes o h hh hs L hL) (slotHostPlate_boxes o h hh hs L hL)
  · exact (finiteSlot_slotHost_window o h hh hs L hL).exact_mask hh _ _
      (finiteSlotPlate_boxes o h hh hs L hL) (slotHostPlate_boxes o h hh hs L hL)

theorem capSlot_stdHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (capSlotPlate o h hh hs L hL) (stdHostPlate o h hh hs L hL) .posZ := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (capSlotPlate o h hh hs L hL).boxes (stdHostPlate o h hh hs L hL).boxes 0
    rw [capSlotPlate_boxes, stdHostPlate_boxes]
    exact (capSlot_stdHost_window o h hh hs L hL).initial hh.le
  · exact capSlot_stdHost_face o h hh hs L hL _ _
      (capSlotPlate_boxes o h hh hs L hL) (stdHostPlate_boxes o h hh hs L hL)
  · exact (capSlot_stdHost_window o h hh hs L hL).exact_mask hh _ _
      (capSlotPlate_boxes o h hh hs L hL) (stdHostPlate_boxes o h hh hs L hL)

theorem finiteSlot_stdHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (finiteSlotPlate o h hh hs L hL) (stdHostPlate o h hh hs L hL) .posZ := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (finiteSlotPlate o h hh hs L hL).boxes (stdHostPlate o h hh hs L hL).boxes 0
    rw [finiteSlotPlate_boxes, stdHostPlate_boxes]
    exact (finiteSlot_stdHost_window o h hh hs L hL).initial hh.le
  · exact finiteSlot_stdHost_face o h hh hs L hL _ _
      (finiteSlotPlate_boxes o h hh hs L hL) (stdHostPlate_boxes o h hh hs L hL)
  · exact (finiteSlot_stdHost_window o h hh hs L hL).exact_mask hh _ _
      (finiteSlotPlate_boxes o h hh hs L hL) (stdHostPlate_boxes o h hh hs L hL)

theorem stdWedge_stdHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (stdWedgePlate o h hh hs L hL) (stdHostPlate o h hh hs L hL) .posX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (stdWedgePlate o h hh hs L hL).boxes (stdHostPlate o h hh hs L hL).boxes 0
    rw [stdWedgePlate_boxes, stdHostPlate_boxes]
    exact (stdWedge_stdHost_window o h hh hs L hL).initial hh.le
  · exact stdWedge_stdHost_face o h hh hs L hL _ _
      (stdWedgePlate_boxes o h hh hs L hL) (stdHostPlate_boxes o h hh hs L hL)
  · exact (stdWedge_stdHost_window o h hh hs L hL).exact_mask hh _ _
      (stdWedgePlate_boxes o h hh hs L hL) (stdHostPlate_boxes o h hh hs L hL)

theorem bridgeXYX_bridgeXYY_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (bridgeXYXPlate o h hh hs L hL) (bridgeXYYPlate o h hh hs L hL) .posY := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (bridgeXYXPlate o h hh hs L hL).boxes (bridgeXYYPlate o h hh hs L hL).boxes 0
    rw [bridgeXYXPlate_boxes, bridgeXYYPlate_boxes]
    exact (bridgeXYX_bridgeXYY_window o h hh hs L hL).initial hh.le
  · exact bridgeXYX_bridgeXYY_face o h hh hs L hL _ _
      (bridgeXYXPlate_boxes o h hh hs L hL) (bridgeXYYPlate_boxes o h hh hs L hL)
  · exact (bridgeXYX_bridgeXYY_window o h hh hs L hL).exact_mask hh _ _
      (bridgeXYXPlate_boxes o h hh hs L hL) (bridgeXYYPlate_boxes o h hh hs L hL)

theorem bridgeXYW_bridgeXYX_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (bridgeXYWPlate o h hh hs L hL) (bridgeXYXPlate o h hh hs L hL) .posX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (bridgeXYWPlate o h hh hs L hL).boxes (bridgeXYXPlate o h hh hs L hL).boxes 0
    rw [bridgeXYWPlate_boxes, bridgeXYXPlate_boxes]
    exact (bridgeXYW_bridgeXYX_window o h hh hs L hL).initial hh.le
  · exact bridgeXYW_bridgeXYX_face o h hh hs L hL _ _
      (bridgeXYWPlate_boxes o h hh hs L hL) (bridgeXYXPlate_boxes o h hh hs L hL)
  · exact (bridgeXYW_bridgeXYX_window o h hh hs L hL).exact_mask hh _ _
      (bridgeXYWPlate_boxes o h hh hs L hL) (bridgeXYXPlate_boxes o h hh hs L hL)

theorem bridgeXZX_bridgeXZZ_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (bridgeXZXPlate o h hh hs L hL) (bridgeXZZPlate o h hh hs L hL) .posY := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (bridgeXZXPlate o h hh hs L hL).boxes (bridgeXZZPlate o h hh hs L hL).boxes 0
    rw [bridgeXZXPlate_boxes, bridgeXZZPlate_boxes]
    exact (bridgeXZX_bridgeXZZ_window o h hh hs L hL).initial hh.le
  · exact bridgeXZX_bridgeXZZ_face o h hh hs L hL _ _
      (bridgeXZXPlate_boxes o h hh hs L hL) (bridgeXZZPlate_boxes o h hh hs L hL)
  · exact (bridgeXZX_bridgeXZZ_window o h hh hs L hL).exact_mask hh _ _
      (bridgeXZXPlate_boxes o h hh hs L hL) (bridgeXZZPlate_boxes o h hh hs L hL)

theorem bridgeXZW_bridgeXZZ_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (bridgeXZWPlate o h hh hs L hL) (bridgeXZZPlate o h hh hs L hL) .posX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (bridgeXZWPlate o h hh hs L hL).boxes (bridgeXZZPlate o h hh hs L hL).boxes 0
    rw [bridgeXZWPlate_boxes, bridgeXZZPlate_boxes]
    exact (bridgeXZW_bridgeXZZ_window o h hh hs L hL).initial hh.le
  · exact bridgeXZW_bridgeXZZ_face o h hh hs L hL _ _
      (bridgeXZWPlate_boxes o h hh hs L hL) (bridgeXZZPlate_boxes o h hh hs L hL)
  · exact (bridgeXZW_bridgeXZZ_window o h hh hs L hL).exact_mask hh _ _
      (bridgeXZWPlate_boxes o h hh hs L hL) (bridgeXZZPlate_boxes o h hh hs L hL)

theorem bridgeYZZ_bridgeYZY_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    LocalJoint (bridgeYZZPlate o h hh hs L hL s lam hsh hlam) (bridgeYZYPlate o h hh hs L hL s lam hsh hlam) .negX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (bridgeYZZPlate o h hh hs L hL s lam hsh hlam).boxes (bridgeYZYPlate o h hh hs L hL s lam hsh hlam).boxes 0
    rw [bridgeYZZPlate_boxes, bridgeYZYPlate_boxes]
    exact (bridgeYZZ_bridgeYZY_window o h hh hs L hL s lam hsh hlam).initial hh.le
  · exact bridgeYZZ_bridgeYZY_face o h hh hs L hL s lam hsh hlam _ _
      (bridgeYZZPlate_boxes o h hh hs L hL s lam hsh hlam) (bridgeYZYPlate_boxes o h hh hs L hL s lam hsh hlam)
  · exact (bridgeYZZ_bridgeYZY_window o h hh hs L hL s lam hsh hlam).exact_mask hh _ _
      (bridgeYZZPlate_boxes o h hh hs L hL s lam hsh hlam) (bridgeYZYPlate_boxes o h hh hs L hL s lam hsh hlam)

theorem bridgeYZW_bridgeYZY_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    LocalJoint (bridgeYZWPlate o h hh hs L hL s lam hsh hlam) (bridgeYZYPlate o h hh hs L hL s lam hsh hlam) .posY := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (bridgeYZWPlate o h hh hs L hL s lam hsh hlam).boxes (bridgeYZYPlate o h hh hs L hL s lam hsh hlam).boxes 0
    rw [bridgeYZWPlate_boxes, bridgeYZYPlate_boxes]
    exact (bridgeYZW_bridgeYZY_window o h hh hs L hL s lam hsh hlam).initial hh.le
  · exact bridgeYZW_bridgeYZY_face o h hh hs L hL s lam hsh hlam _ _
      (bridgeYZWPlate_boxes o h hh hs L hL s lam hsh hlam) (bridgeYZYPlate_boxes o h hh hs L hL s lam hsh hlam)
  · exact (bridgeYZW_bridgeYZY_window o h hh hs L hL s lam hsh hlam).exact_mask hh _ _
      (bridgeYZWPlate_boxes o h hh hs L hL s lam hsh hlam) (bridgeYZYPlate_boxes o h hh hs L hL s lam hsh hlam)

theorem rootZYRoot_rootZYHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (rootZYRootPlate o h hh hs L hL) (rootZYHostPlate o h hh hs L hL) .posZ := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (rootZYRootPlate o h hh hs L hL).boxes (rootZYHostPlate o h hh hs L hL).boxes 0
    rw [rootZYRootPlate_boxes, rootZYHostPlate_boxes]
    exact (rootZYRoot_rootZYHost_window o h hh hs L hL).initial hh.le
  · exact rootZYRoot_rootZYHost_face o h hh hs L hL _ _
      (rootZYRootPlate_boxes o h hh hs L hL) (rootZYHostPlate_boxes o h hh hs L hL)
  · exact (rootZYRoot_rootZYHost_window o h hh hs L hL).exact_mask hh _ _
      (rootZYRootPlate_boxes o h hh hs L hL) (rootZYHostPlate_boxes o h hh hs L hL)

theorem rootZYWedge_rootZYHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (rootZYWedgePlate o h hh hs L hL) (rootZYHostPlate o h hh hs L hL) .posY := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (rootZYWedgePlate o h hh hs L hL).boxes (rootZYHostPlate o h hh hs L hL).boxes 0
    rw [rootZYWedgePlate_boxes, rootZYHostPlate_boxes]
    exact (rootZYWedge_rootZYHost_window o h hh hs L hL).initial hh.le
  · exact rootZYWedge_rootZYHost_face o h hh hs L hL _ _
      (rootZYWedgePlate_boxes o h hh hs L hL) (rootZYHostPlate_boxes o h hh hs L hL)
  · exact (rootZYWedge_rootZYHost_window o h hh hs L hL).exact_mask hh _ _
      (rootZYWedgePlate_boxes o h hh hs L hL) (rootZYHostPlate_boxes o h hh hs L hL)

theorem rootYXRoot_rootYXHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (rootYXRootPlate o h hh hs L hL) (rootYXHostPlate o h hh hs L hL) .posY := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (rootYXRootPlate o h hh hs L hL).boxes (rootYXHostPlate o h hh hs L hL).boxes 0
    rw [rootYXRootPlate_boxes, rootYXHostPlate_boxes]
    exact (rootYXRoot_rootYXHost_window o h hh hs L hL).initial hh.le
  · exact rootYXRoot_rootYXHost_face o h hh hs L hL _ _
      (rootYXRootPlate_boxes o h hh hs L hL) (rootYXHostPlate_boxes o h hh hs L hL)
  · exact (rootYXRoot_rootYXHost_window o h hh hs L hL).exact_mask hh _ _
      (rootYXRootPlate_boxes o h hh hs L hL) (rootYXHostPlate_boxes o h hh hs L hL)

theorem rootYXWedge_rootYXHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (rootYXWedgePlate o h hh hs L hL) (rootYXHostPlate o h hh hs L hL) .posX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (rootYXWedgePlate o h hh hs L hL).boxes (rootYXHostPlate o h hh hs L hL).boxes 0
    rw [rootYXWedgePlate_boxes, rootYXHostPlate_boxes]
    exact (rootYXWedge_rootYXHost_window o h hh hs L hL).initial hh.le
  · exact rootYXWedge_rootYXHost_face o h hh hs L hL _ _
      (rootYXWedgePlate_boxes o h hh hs L hL) (rootYXHostPlate_boxes o h hh hs L hL)
  · exact (rootYXWedge_rootYXHost_window o h hh hs L hL).exact_mask hh _ _
      (rootYXWedgePlate_boxes o h hh hs L hL) (rootYXHostPlate_boxes o h hh hs L hL)

theorem rootYZRoot_rootYZHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (rootYZRootPlate o h hh hs L hL) (rootYZHostPlate o h hh hs L hL) .posY := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (rootYZRootPlate o h hh hs L hL).boxes (rootYZHostPlate o h hh hs L hL).boxes 0
    rw [rootYZRootPlate_boxes, rootYZHostPlate_boxes]
    exact (rootYZRoot_rootYZHost_window o h hh hs L hL).initial hh.le
  · exact rootYZRoot_rootYZHost_face o h hh hs L hL _ _
      (rootYZRootPlate_boxes o h hh hs L hL) (rootYZHostPlate_boxes o h hh hs L hL)
  · exact (rootYZRoot_rootYZHost_window o h hh hs L hL).exact_mask hh _ _
      (rootYZRootPlate_boxes o h hh hs L hL) (rootYZHostPlate_boxes o h hh hs L hL)

theorem rootYZWedge_rootYZHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (rootYZWedgePlate o h hh hs L hL) (rootYZHostPlate o h hh hs L hL) .posZ := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (rootYZWedgePlate o h hh hs L hL).boxes (rootYZHostPlate o h hh hs L hL).boxes 0
    rw [rootYZWedgePlate_boxes, rootYZHostPlate_boxes]
    exact (rootYZWedge_rootYZHost_window o h hh hs L hL).initial hh.le
  · exact rootYZWedge_rootYZHost_face o h hh hs L hL _ _
      (rootYZWedgePlate_boxes o h hh hs L hL) (rootYZHostPlate_boxes o h hh hs L hL)
  · exact (rootYZWedge_rootYZHost_window o h hh hs L hL).exact_mask hh _ _
      (rootYZWedgePlate_boxes o h hh hs L hL) (rootYZHostPlate_boxes o h hh hs L hL)

theorem reflectedLap_reflectedCap_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (reflectedLapPlate o h hh hs L hL) (reflectedCapPlate o h hh hs L hL) .negX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (reflectedLapPlate o h hh hs L hL).boxes (reflectedCapPlate o h hh hs L hL).boxes 0
    rw [reflectedLapPlate_boxes, reflectedCapPlate_boxes]
    exact (reflectedLap_reflectedCap_window o h hh hs L hL).initial hh.le
  · exact reflectedLap_reflectedCap_face o h hh hs L hL _ _
      (reflectedLapPlate_boxes o h hh hs L hL) (reflectedCapPlate_boxes o h hh hs L hL)
  · exact (reflectedLap_reflectedCap_window o h hh hs L hL).exact_mask hh _ _
      (reflectedLapPlate_boxes o h hh hs L hL) (reflectedCapPlate_boxes o h hh hs L hL)

theorem stdWedge_capSlot_plate_weak_mask (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    F (stdWedgePlate o h hh hs L hL) (capSlotPlate o h hh hs L hL) = Finset.univ.erase .negZ :=
  (stdWedge_capSlot_weak o h hh hs L hL).exact_mask hh _ _
    (stdWedgePlate_boxes o h hh hs L hL) (capSlotPlate_boxes o h hh hs L hL)

theorem stdWedge_finiteSlot_plate_weak_mask (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    F (stdWedgePlate o h hh hs L hL) (finiteSlotPlate o h hh hs L hL) = Finset.univ.erase .negZ :=
  (stdWedge_finiteSlot_weak o h hh hs L hL).exact_mask hh _ _
    (stdWedgePlate_boxes o h hh hs L hL) (finiteSlotPlate_boxes o h hh hs L hL)

theorem bridgeXYW_bridgeXYY_plate_weak_mask (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    F (bridgeXYWPlate o h hh hs L hL) (bridgeXYYPlate o h hh hs L hL) = Finset.univ.erase .posY :=
  (bridgeXYW_bridgeXYY_weak o h hh hs L hL).exact_mask hh _ _
    (bridgeXYWPlate_boxes o h hh hs L hL) (bridgeXYYPlate_boxes o h hh hs L hL)

theorem bridgeXZW_bridgeXZX_plate_weak_mask (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    F (bridgeXZWPlate o h hh hs L hL) (bridgeXZXPlate o h hh hs L hL) = Finset.univ.erase .negY :=
  (bridgeXZW_bridgeXZX_weak o h hh hs L hL).exact_mask hh _ _
    (bridgeXZWPlate_boxes o h hh hs L hL) (bridgeXZXPlate_boxes o h hh hs L hL)

theorem bridgeYZW_bridgeYZZ_plate_weak_mask (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    F (bridgeYZWPlate o h hh hs L hL s lam hsh hlam) (bridgeYZZPlate o h hh hs L hL s lam hsh hlam) = Finset.univ.erase .posX :=
  (bridgeYZW_bridgeYZZ_weak o h hh hs L hL s lam hsh hlam).exact_mask hh _ _
    (bridgeYZWPlate_boxes o h hh hs L hL s lam hsh hlam) (bridgeYZZPlate_boxes o h hh hs L hL s lam hsh hlam)

theorem rootZYWedge_rootZYRoot_plate_weak_mask (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    F (rootZYWedgePlate o h hh hs L hL) (rootZYRootPlate o h hh hs L hL) = Finset.univ.erase .negZ :=
  (rootZYWedge_rootZYRoot_weak o h hh hs L hL).exact_mask hh _ _
    (rootZYWedgePlate_boxes o h hh hs L hL) (rootZYRootPlate_boxes o h hh hs L hL)

theorem rootYXWedge_rootYXRoot_plate_weak_mask (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    F (rootYXWedgePlate o h hh hs L hL) (rootYXRootPlate o h hh hs L hL) = Finset.univ.erase .negY :=
  (rootYXWedge_rootYXRoot_weak o h hh hs L hL).exact_mask hh _ _
    (rootYXWedgePlate_boxes o h hh hs L hL) (rootYXRootPlate_boxes o h hh hs L hL)

theorem rootYZWedge_rootYZRoot_plate_weak_mask (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    F (rootYZWedgePlate o h hh hs L hL) (rootYZRootPlate o h hh hs L hL) = Finset.univ.erase .negY :=
  (rootYZWedge_rootYZRoot_weak o h hh hs L hL).exact_mask hh _ _
    (rootYZWedgePlate_boxes o h hh hs L hL) (rootYZRootPlate_boxes o h hh hs L hL)

theorem positiveXYSender_positiveXYHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (positiveXYSenderPlate o h hh hs L hL) (positiveXYHostPlate o h hh hs L hL) .posY := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (positiveXYSenderPlate o h hh hs L hL).boxes (positiveXYHostPlate o h hh hs L hL).boxes 0
    rw [positiveXYSenderPlate_boxes, positiveXYHostPlate_boxes]
    exact (positiveXYSender_positiveXYHost_window o h hh hs L hL).initial hh.le
  · exact positiveXYSender_positiveXYHost_face o h hh hs L hL _ _
      (positiveXYSenderPlate_boxes o h hh hs L hL) (positiveXYHostPlate_boxes o h hh hs L hL)
  · exact (positiveXYSender_positiveXYHost_window o h hh hs L hL).exact_mask hh _ _
      (positiveXYSenderPlate_boxes o h hh hs L hL) (positiveXYHostPlate_boxes o h hh hs L hL)

theorem negativeXYSender_negativeTHost_joint (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalJoint (negativeXYSenderPlate o h hh hs L hL) (negativeTHostPlate o h hh hs L hL) .negX := by
  refine ⟨?_, ?_, ?_⟩
  · change ¬ Hits (negativeXYSenderPlate o h hh hs L hL).boxes (negativeTHostPlate o h hh hs L hL).boxes 0
    rw [negativeXYSenderPlate_boxes, negativeTHostPlate_boxes]
    exact (negativeXYSender_negativeTHost_window o h hh hs L hL).initial hh.le
  · exact negativeXYSender_negativeTHost_face o h hh hs L hL _ _
      (negativeXYSenderPlate_boxes o h hh hs L hL) (negativeTHostPlate_boxes o h hh hs L hL)
  · exact (negativeXYSender_negativeTHost_window o h hh hs L hL).exact_mask hh _ _
      (negativeXYSenderPlate_boxes o h hh hs L hL) (negativeTHostPlate_boxes o h hh hs L hL)

theorem lowLeftCap_lowLeftLap_joint (o : Point) (h : ℝ) (hh : 0 < h)
    (hs : h < 1/1000) (L : ℝ) (hL : L < -1) :
    LocalJoint (lowLeftCapPlate o h hh hs L hL) (lowLeftLapPlate o h hh hs L hL) .negX :=
  (lowLeftLap_lowLeftCap_joint o h hh hs L hL).reverse

theorem standardZX_plugin (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalWedge (capSlotPlate o h hh hs L hL) (stdHostPlate o h hh hs L hL)
      (stdWedgePlate o h hh hs L hL) .posZ .posX := by
  refine ⟨capSlot_stdHost_joint o h hh hs L hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ Hits (stdWedgePlate o h hh hs L hL).boxes (capSlotPlate o h hh hs L hL).boxes 0
    rw [stdWedgePlate_boxes, capSlotPlate_boxes]
    exact (stdWedge_capSlot_weak o h hh hs L hL).initial hh.le
  · exact (stdWedge_stdHost_joint o h hh hs L hL).disjoint
  · exact stdWedge_capSlot_weak_face o h hh hs L hL _ _
      (stdWedgePlate_boxes o h hh hs L hL) (capSlotPlate_boxes o h hh hs L hL)
  · exact (stdWedge_stdHost_joint o h hh hs L hL).face
  · rw [(stdWedge_stdHost_joint o h hh hs L hL).mask,
      stdWedge_capSlot_plate_weak_mask o h hh hs L hL]
    decide
  · exact stdWedge_capSlot_front o h hh hs L hL _ _
      (stdWedgePlate_boxes o h hh hs L hL) (capSlotPlate_boxes o h hh hs L hL)
  · exact stdWedge_stdHost_front o h hh hs L hL _ _
      (stdWedgePlate_boxes o h hh hs L hL) (stdHostPlate_boxes o h hh hs L hL)
  · intro t ht
    simpa only [collision_eq_hits, stdWedgePlate_boxes, capSlotPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      stdWedge_extract_root o h hh hs L hL t ht
  · intro t ht
    simpa only [collision_eq_hits, stdWedgePlate_boxes, stdHostPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      stdWedge_extract_host o h hh hs L hL t ht

theorem standardZY_plugin (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalWedge (rootZYRootPlate o h hh hs L hL) (rootZYHostPlate o h hh hs L hL)
      (rootZYWedgePlate o h hh hs L hL) .posZ .posY := by
  refine ⟨rootZYRoot_rootZYHost_joint o h hh hs L hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ Hits (rootZYWedgePlate o h hh hs L hL).boxes (rootZYRootPlate o h hh hs L hL).boxes 0
    rw [rootZYWedgePlate_boxes, rootZYRootPlate_boxes]
    exact (rootZYWedge_rootZYRoot_weak o h hh hs L hL).initial hh.le
  · exact (rootZYWedge_rootZYHost_joint o h hh hs L hL).disjoint
  · exact rootZYWedge_rootZYRoot_weak_face o h hh hs L hL _ _
      (rootZYWedgePlate_boxes o h hh hs L hL) (rootZYRootPlate_boxes o h hh hs L hL)
  · exact (rootZYWedge_rootZYHost_joint o h hh hs L hL).face
  · rw [(rootZYWedge_rootZYHost_joint o h hh hs L hL).mask,
      rootZYWedge_rootZYRoot_plate_weak_mask o h hh hs L hL]
    decide
  · exact rootZYWedge_rootZYRoot_front o h hh hs L hL _ _
      (rootZYWedgePlate_boxes o h hh hs L hL) (rootZYRootPlate_boxes o h hh hs L hL)
  · exact rootZYWedge_rootZYHost_front o h hh hs L hL _ _
      (rootZYWedgePlate_boxes o h hh hs L hL) (rootZYHostPlate_boxes o h hh hs L hL)
  · intro t ht
    simpa only [collision_eq_hits, rootZYWedgePlate_boxes, rootZYRootPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      rootZYWedge_extract_rootZYRoot o h hh hs L hL t ht
  · intro t ht
    simpa only [collision_eq_hits, rootZYWedgePlate_boxes, rootZYHostPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      rootZYWedge_extract_rootZYHost o h hh hs L hL t ht

theorem standardYX_plugin (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalWedge (rootYXRootPlate o h hh hs L hL) (rootYXHostPlate o h hh hs L hL)
      (rootYXWedgePlate o h hh hs L hL) .posY .posX := by
  refine ⟨rootYXRoot_rootYXHost_joint o h hh hs L hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ Hits (rootYXWedgePlate o h hh hs L hL).boxes (rootYXRootPlate o h hh hs L hL).boxes 0
    rw [rootYXWedgePlate_boxes, rootYXRootPlate_boxes]
    exact (rootYXWedge_rootYXRoot_weak o h hh hs L hL).initial hh.le
  · exact (rootYXWedge_rootYXHost_joint o h hh hs L hL).disjoint
  · exact rootYXWedge_rootYXRoot_weak_face o h hh hs L hL _ _
      (rootYXWedgePlate_boxes o h hh hs L hL) (rootYXRootPlate_boxes o h hh hs L hL)
  · exact (rootYXWedge_rootYXHost_joint o h hh hs L hL).face
  · rw [(rootYXWedge_rootYXHost_joint o h hh hs L hL).mask,
      rootYXWedge_rootYXRoot_plate_weak_mask o h hh hs L hL]
    decide
  · exact rootYXWedge_rootYXRoot_front o h hh hs L hL _ _
      (rootYXWedgePlate_boxes o h hh hs L hL) (rootYXRootPlate_boxes o h hh hs L hL)
  · exact rootYXWedge_rootYXHost_front o h hh hs L hL _ _
      (rootYXWedgePlate_boxes o h hh hs L hL) (rootYXHostPlate_boxes o h hh hs L hL)
  · intro t ht
    simpa only [collision_eq_hits, rootYXWedgePlate_boxes, rootYXRootPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      rootYXWedge_extract_rootYXRoot o h hh hs L hL t ht
  · intro t ht
    simpa only [collision_eq_hits, rootYXWedgePlate_boxes, rootYXHostPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      rootYXWedge_extract_rootYXHost o h hh hs L hL t ht

theorem standardYZ_plugin (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalWedge (rootYZRootPlate o h hh hs L hL) (rootYZHostPlate o h hh hs L hL)
      (rootYZWedgePlate o h hh hs L hL) .posY .posZ := by
  refine ⟨rootYZRoot_rootYZHost_joint o h hh hs L hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ Hits (rootYZWedgePlate o h hh hs L hL).boxes (rootYZRootPlate o h hh hs L hL).boxes 0
    rw [rootYZWedgePlate_boxes, rootYZRootPlate_boxes]
    exact (rootYZWedge_rootYZRoot_weak o h hh hs L hL).initial hh.le
  · exact (rootYZWedge_rootYZHost_joint o h hh hs L hL).disjoint
  · exact rootYZWedge_rootYZRoot_weak_face o h hh hs L hL _ _
      (rootYZWedgePlate_boxes o h hh hs L hL) (rootYZRootPlate_boxes o h hh hs L hL)
  · exact (rootYZWedge_rootYZHost_joint o h hh hs L hL).face
  · rw [(rootYZWedge_rootYZHost_joint o h hh hs L hL).mask,
      rootYZWedge_rootYZRoot_plate_weak_mask o h hh hs L hL]
    decide
  · exact rootYZWedge_rootYZRoot_front o h hh hs L hL _ _
      (rootYZWedgePlate_boxes o h hh hs L hL) (rootYZRootPlate_boxes o h hh hs L hL)
  · exact rootYZWedge_rootYZHost_front o h hh hs L hL _ _
      (rootYZWedgePlate_boxes o h hh hs L hL) (rootYZHostPlate_boxes o h hh hs L hL)
  · intro t ht
    simpa only [collision_eq_hits, rootYZWedgePlate_boxes, rootYZRootPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      rootYZWedge_extract_rootYZRoot o h hh hs L hL t ht
  · intro t ht
    simpa only [collision_eq_hits, rootYZWedgePlate_boxes, rootYZHostPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      rootYZWedge_extract_rootYZHost o h hh hs L hL t ht

theorem ordinaryXY_plugin (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalWedge (bridgeXYXPlate o h hh hs L hL) (bridgeXYYPlate o h hh hs L hL)
      (bridgeXYWPlate o h hh hs L hL) .posY .posX := by
  refine ⟨bridgeXYX_bridgeXYY_joint o h hh hs L hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (bridgeXYW_bridgeXYX_joint o h hh hs L hL).disjoint
  · change ¬ Hits (bridgeXYWPlate o h hh hs L hL).boxes (bridgeXYYPlate o h hh hs L hL).boxes 0
    rw [bridgeXYWPlate_boxes, bridgeXYYPlate_boxes]
    exact (bridgeXYW_bridgeXYY_weak o h hh hs L hL).initial hh.le
  · exact (bridgeXYW_bridgeXYX_joint o h hh hs L hL).face
  · exact bridgeXYW_bridgeXYY_weak_face o h hh hs L hL _ _
      (bridgeXYWPlate_boxes o h hh hs L hL) (bridgeXYYPlate_boxes o h hh hs L hL)
  · rw [(bridgeXYW_bridgeXYX_joint o h hh hs L hL).mask,
      bridgeXYW_bridgeXYY_plate_weak_mask o h hh hs L hL]
    decide
  · exact bridgeXYW_bridgeXYX_front o h hh hs L hL _ _
      (bridgeXYWPlate_boxes o h hh hs L hL) (bridgeXYXPlate_boxes o h hh hs L hL)
  · exact bridgeXYW_bridgeXYY_front o h hh hs L hL _ _
      (bridgeXYWPlate_boxes o h hh hs L hL) (bridgeXYYPlate_boxes o h hh hs L hL)
  · intro t ht
    simpa only [collision_eq_hits, bridgeXYWPlate_boxes, bridgeXYXPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      bridgeXYW_extract_X o h hh hs L hL t ht
  · intro t ht
    simpa only [collision_eq_hits, bridgeXYWPlate_boxes, bridgeXYYPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      bridgeXYW_extract_Y o h hh hs L hL t ht

theorem ordinaryXZ_plugin (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) :
    LocalWedge (bridgeXZXPlate o h hh hs L hL) (bridgeXZZPlate o h hh hs L hL)
      (bridgeXZWPlate o h hh hs L hL) .posY .posX := by
  refine ⟨bridgeXZX_bridgeXZZ_joint o h hh hs L hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ Hits (bridgeXZWPlate o h hh hs L hL).boxes (bridgeXZXPlate o h hh hs L hL).boxes 0
    rw [bridgeXZWPlate_boxes, bridgeXZXPlate_boxes]
    exact (bridgeXZW_bridgeXZX_weak o h hh hs L hL).initial hh.le
  · exact (bridgeXZW_bridgeXZZ_joint o h hh hs L hL).disjoint
  · exact bridgeXZW_bridgeXZX_weak_face o h hh hs L hL _ _
      (bridgeXZWPlate_boxes o h hh hs L hL) (bridgeXZXPlate_boxes o h hh hs L hL)
  · exact (bridgeXZW_bridgeXZZ_joint o h hh hs L hL).face
  · rw [(bridgeXZW_bridgeXZZ_joint o h hh hs L hL).mask,
      bridgeXZW_bridgeXZX_plate_weak_mask o h hh hs L hL]
    decide
  · exact bridgeXZW_bridgeXZX_front o h hh hs L hL _ _
      (bridgeXZWPlate_boxes o h hh hs L hL) (bridgeXZXPlate_boxes o h hh hs L hL)
  · exact bridgeXZW_bridgeXZZ_front o h hh hs L hL _ _
      (bridgeXZWPlate_boxes o h hh hs L hL) (bridgeXZZPlate_boxes o h hh hs L hL)
  · intro t ht
    simpa only [collision_eq_hits, bridgeXZWPlate_boxes, bridgeXZXPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      bridgeXZW_extract_X o h hh hs L hL t ht
  · intro t ht
    simpa only [collision_eq_hits, bridgeXZWPlate_boxes, bridgeXZZPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      bridgeXZW_extract_Z o h hh hs L hL t ht

theorem ordinaryYZ_plugin (o : Point) (h : ℝ) (hh : 0 < h) (hs : h < 1/1000)
    (L : ℝ) (hL : L < -1) (s lam : ℝ) (hsh : h < s) (hlam : 0 < lam) :
    LocalWedge (bridgeYZZPlate o h hh hs L hL s lam hsh hlam) (bridgeYZYPlate o h hh hs L hL s lam hsh hlam)
      (bridgeYZWPlate o h hh hs L hL s lam hsh hlam) .negX .posY := by
  refine ⟨bridgeYZZ_bridgeYZY_joint o h hh hs L hL s lam hsh hlam, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ¬ Hits (bridgeYZWPlate o h hh hs L hL s lam hsh hlam).boxes (bridgeYZZPlate o h hh hs L hL s lam hsh hlam).boxes 0
    rw [bridgeYZWPlate_boxes, bridgeYZZPlate_boxes]
    exact (bridgeYZW_bridgeYZZ_weak o h hh hs L hL s lam hsh hlam).initial hh.le
  · exact (bridgeYZW_bridgeYZY_joint o h hh hs L hL s lam hsh hlam).disjoint
  · exact bridgeYZW_bridgeYZZ_face o h hh hs L hL s lam hsh hlam _ _
      (bridgeYZWPlate_boxes o h hh hs L hL s lam hsh hlam) (bridgeYZZPlate_boxes o h hh hs L hL s lam hsh hlam)
  · exact (bridgeYZW_bridgeYZY_joint o h hh hs L hL s lam hsh hlam).face
  · rw [(bridgeYZW_bridgeYZY_joint o h hh hs L hL s lam hsh hlam).mask,
      bridgeYZW_bridgeYZZ_plate_weak_mask o h hh hs L hL s lam hsh hlam]
    decide
  · exact bridgeYZW_bridgeYZZ_front o h hh hs L hL s lam hsh hlam _ _
      (bridgeYZWPlate_boxes o h hh hs L hL s lam hsh hlam) (bridgeYZZPlate_boxes o h hh hs L hL s lam hsh hlam)
  · exact bridgeYZW_bridgeYZY_front o h hh hs L hL s lam hsh hlam _ _
      (bridgeYZWPlate_boxes o h hh hs L hL s lam hsh hlam) (bridgeYZYPlate_boxes o h hh hs L hL s lam hsh hlam)
  · intro t ht
    simpa only [collision_eq_hits, bridgeYZWPlate_boxes, bridgeYZZPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      bridgeYZW_extract_Z o h hh hs L hL s lam hsh hlam t ht
  · intro t ht
    simpa only [collision_eq_hits, bridgeYZWPlate_boxes, bridgeYZYPlate_boxes,
      posX_displacement, posY_displacement, posZ_displacement] using
      bridgeYZW_extract_Y o h hh hs L hL s lam hsh hlam t ht

end Full

#print axioms Full.standardZX_plugin
#print axioms Full.standardZY_plugin
#print axioms Full.standardYX_plugin
#print axioms Full.standardYZ_plugin
#print axioms Full.ordinaryXY_plugin
#print axioms Full.ordinaryXZ_plugin
#print axioms Full.ordinaryYZ_plugin
#print axioms Full.positiveXYSender_positiveXYHost_joint
#print axioms Full.negativeXYSender_negativeTHost_joint

end Gadgets
end Conj1

