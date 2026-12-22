import Mathlib
import Conj1.Model
import Conj1.BlockGeomHostPorts

/- -/

namespace Conj1
namespace BlockGeom

noncomputable section

def xyXSenderCoordinates (h : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![-h, 3/5, -h, h], ![h, 5*h, -2*h, 2*h], ![1/2, 1, -1/10, 1/10]]

def xyXSenderRect (b z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (i : Fin 3) : Rect :=
  rectangle (b + xyXSenderCoordinates h i 0) (b + xyXSenderCoordinates h i 1)
    (z + xyXSenderCoordinates h i 2) (z + xyXSenderCoordinates h i 3)
    (by fin_cases i <;> norm_num [xyXSenderCoordinates] <;> linarith)
    (by fin_cases i <;> norm_num [xyXSenderCoordinates] <;> linarith)

theorem xyXSender_join (b z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (i : Fin 3) : RectJoin (xyXSenderRect b z h hh hsmall 0)
      (xyXSenderRect b z h hh hsmall i) := by
  apply RectJoin.of_overlap
  intro j
  constructor <;> fin_cases i <;> fin_cases j <;>
    norm_num [xyXSenderRect, xyXSenderCoordinates, rectangle] <;> linarith

theorem xyXSender_chain (b z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000) :
    RectChain (List.ofFn (xyXSenderRect b z h hh hsmall)) := by
  apply RectChain.ofFn
  · omega
  · intro i hi
    exact ⟨0, by omega, xyXSender_join b z h hh hsmall i⟩

def xyXSenderProfile (b z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000) : Profile :=
  profileOfChain _ (xyXSender_chain b z h hh hsmall)

@[simp] theorem xyXSenderProfile_rectangles (b z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) : (xyXSenderProfile b z h hh hsmall).rectangles =
      List.ofFn (xyXSenderRect b z h hh hsmall) := profileOfChain_rectangles _ _

def xyXGate (b z : ℝ) : Rect :=
  rectangle (b+99/100) (b+101/100) (z-1/100) (z+1/100) (by linarith) (by linarith)

theorem xyXSender_gate_overlap (b z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) :
    RectOverlap (xyXSenderRect b z h hh hsmall 2) (xyXGate b z) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [xyXSenderRect, xyXSenderCoordinates, xyXGate, rectangle] <;> linarith

theorem xyXReceiver_gate_overlap (b z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) :
    RectOverlap (ordinaryHostRect .zBeforeX b z h hh hsmall 5) (xyXGate b z) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [ordinaryHostRect, ordinaryHostCoordinates, xyXGate, rectangle] <;> linarith

theorem xyXSenderRect_bounds (b z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (i : Fin 3) :
    b-1 ≤ (xyXSenderRect b z h hh hsmall i).lo 0 ∧
    (xyXSenderRect b z h hh hsmall i).hi 0 ≤ b+1 ∧
    z-1/10 ≤ (xyXSenderRect b z h hh hsmall i).lo 1 ∧
    (xyXSenderRect b z h hh hsmall i).hi 1 ≤ z+1/10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;>
    norm_num [xyXSenderRect, xyXSenderCoordinates, rectangle] <;> linarith

/-- Local bounds are already absolute here because the long Y connector
starts at the common L rather than at a support-dependent offset. -/
def xyYReceiverCoordinates (L a z h : ℝ) : Fin 5 → Fin 4 → ℝ :=
  ![![a-2*h, a-h, z-2*h, z+2*h], ![a-2*h, a+2*h, z-2*h, z-h],
    ![a+h, a+2*h, z-2*h, z+2*h], ![a-2*h, a+2*h, z+h, z+2*h],
    ![L, a-h, z-h/2, z+h/2]]

def xyYReceiverRect (L a z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (hgap : L+1 < a) (i : Fin 5) : Rect :=
  rectangle (xyYReceiverCoordinates L a z h i 0) (xyYReceiverCoordinates L a z h i 1)
    (xyYReceiverCoordinates L a z h i 2) (xyYReceiverCoordinates L a z h i 3)
    (by fin_cases i <;> norm_num [xyYReceiverCoordinates] <;> linarith)
    (by fin_cases i <;> norm_num [xyYReceiverCoordinates] <;> linarith)

def xyYReceiverParent : Fin 5 → Fin 5 := ![0, 0, 1, 0, 0]

theorem xyYReceiver_join (L a z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (hgap : L+1 < a) (i : Fin 5) :
    RectJoin (xyYReceiverRect L a z h hh hsmall hgap (xyYReceiverParent i))
      (xyYReceiverRect L a z h hh hsmall hgap i) := by
  apply RectJoin.of_overlap
  intro j
  constructor <;> fin_cases i <;> fin_cases j <;>
    norm_num [xyYReceiverRect, xyYReceiverCoordinates, xyYReceiverParent, rectangle] <;>
    linarith

theorem xyYReceiver_chain (L a z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (hgap : L+1 < a) : RectChain (List.ofFn (xyYReceiverRect L a z h hh hsmall hgap)) := by
  apply RectChain.ofFn
  · omega
  · intro i hi
    refine ⟨xyYReceiverParent i, ?_, xyYReceiver_join L a z h hh hsmall hgap i⟩
    fin_cases i <;> norm_num [xyYReceiverParent] at *

def xyYReceiverProfile (L a z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (hgap : L+1 < a) : Profile :=
  profileOfChain _ (xyYReceiver_chain L a z h hh hsmall hgap)

@[simp] theorem xyYReceiverProfile_rectangles (L a z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (hgap : L+1 < a) :
    (xyYReceiverProfile L a z h hh hsmall hgap).rectangles =
      List.ofFn (xyYReceiverRect L a z h hh hsmall hgap) := profileOfChain_rectangles _ _

def xyYSenderCoordinates (L a z h : ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![a-3/5, a+h, z-h, z+h], ![a-5*h, a-h, z-2*h, z+2*h],
    ![L, a-1/2, z-1/10, z+1/10]]

def xyYSenderRect (L a z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (hgap : L+1 < a) (i : Fin 3) : Rect :=
  rectangle (xyYSenderCoordinates L a z h i 0) (xyYSenderCoordinates L a z h i 1)
    (xyYSenderCoordinates L a z h i 2) (xyYSenderCoordinates L a z h i 3)
    (by fin_cases i <;> norm_num [xyYSenderCoordinates] <;> linarith)
    (by fin_cases i <;> norm_num [xyYSenderCoordinates] <;> linarith)

theorem xyYSender_join (L a z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (hgap : L+1 < a) (i : Fin 3) :
    RectJoin (xyYSenderRect L a z h hh hsmall hgap 0)
      (xyYSenderRect L a z h hh hsmall hgap i) := by
  apply RectJoin.of_overlap
  intro j
  constructor <;> fin_cases i <;> fin_cases j <;>
    norm_num [xyYSenderRect, xyYSenderCoordinates, rectangle] <;> linarith

theorem xyYSender_chain (L a z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (hgap : L+1 < a) : RectChain (List.ofFn (xyYSenderRect L a z h hh hsmall hgap)) := by
  apply RectChain.ofFn
  · omega
  · intro i hi
    exact ⟨0, by omega, xyYSender_join L a z h hh hsmall hgap i⟩

def xyYSenderProfile (L a z h : ℝ) (hh : 0 < h) (hsmall : h < 1/1000)
    (hgap : L+1 < a) : Profile :=
  profileOfChain _ (xyYSender_chain L a z h hh hsmall hgap)

@[simp] theorem xyYSenderProfile_rectangles (L a z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (hgap : L+1 < a) :
    (xyYSenderProfile L a z h hh hsmall hgap).rectangles =
      List.ofFn (xyYSenderRect L a z h hh hsmall hgap) := profileOfChain_rectangles _ _

theorem xyYReceiverRect_bounds (L a z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (hgap : L+1 < a) (i : Fin 5) :
    L ≤ (xyYReceiverRect L a z h hh hsmall hgap i).lo 0 ∧
    (xyYReceiverRect L a z h hh hsmall hgap i).hi 0 ≤ a+2*h ∧
    z-1/10 ≤ (xyYReceiverRect L a z h hh hsmall hgap i).lo 1 ∧
    (xyYReceiverRect L a z h hh hsmall hgap i).hi 1 ≤ z+1/10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;>
    norm_num [xyYReceiverRect, xyYReceiverCoordinates, rectangle] <;> linarith

theorem xyYSenderRect_bounds (L a z h : ℝ) (hh : 0 < h)
    (hsmall : h < 1/1000) (hgap : L+1 < a) (i : Fin 3) :
    L ≤ (xyYSenderRect L a z h hh hsmall hgap i).lo 0 ∧
    (xyYSenderRect L a z h hh hsmall hgap i).hi 0 ≤ a+2*h ∧
    z-1/10 ≤ (xyYSenderRect L a z h hh hsmall hgap i).lo 1 ∧
    (xyYSenderRect L a z h hh hsmall hgap i).hi 1 ≤ z+1/10 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;>
    norm_num [xyYSenderRect, xyYSenderCoordinates, rectangle] <;> linarith

/-- One low macro band; p is the number of X labels, not the number of edges. -/
structure XYBandData where
  L : ℝ
  A : ℝ
  B : ℝ
  h : ℝ
  p : ℕ
  ppos : 0 < p
  hpos : 0 < h
  hsmall : h < 1/1000
  left_room : L+1 < A

def XYBandData.spine (d : XYBandData) : Rect :=
  rectangle d.L (d.L+1/10) (d.B+8-1/20) (d.B+10*d.p+1)
    (by linarith) (by
      have hp : (1 : ℝ) ≤ d.p := by exact_mod_cast (show 1 ≤ d.p from d.ppos)
      linarith)

def XYBandData.collar (d : XYBandData) : Rect :=
  rectangle (d.L-1/10) (d.L+1/10) (d.B+8-1/20) (d.B+8+1/20)
    (by linarith) (by linarith)

theorem XYBandData.spine_collar_overlap (d : XYBandData) :
    RectOverlap d.spine d.collar := by
  have hp : (1 : ℝ) ≤ d.p := by exact_mod_cast (show 1 ≤ d.p from d.ppos)
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [XYBandData.spine, XYBandData.collar, rectangle] <;> linarith

def XYBandData.baseProfile (d : XYBandData) : Profile :=
  profileOfChain [d.spine, d.collar] (by
    apply RectChain.append (RectChain.singleton d.spine) d.collar
    exact ⟨d.spine, by simp, Or.inl d.spine_collar_overlap⟩)

@[simp] theorem XYBandData.baseProfile_rectangles (d : XYBandData) :
    d.baseProfile.rectangles = [d.spine, d.collar] := profileOfChain_rectangles _ _

structure XYBandPort (d : XYBandData) where
  a : ℝ
  index : Fin d.p
  a_bound : a ≤ d.A
  arm_room : d.L+1 < a
  xFirst : Bool

def XYBandPort.height {d : XYBandData} (e : XYBandPort d) : ℝ :=
  d.B + 10*(e.index.val+1 : ℕ)

theorem XYBandPort.height_bounds {d : XYBandData} (e : XYBandPort d) :
    d.B+10 ≤ e.height ∧ e.height ≤ d.B+10*d.p := by
  have hiNat : e.index.val+1 ≤ d.p := e.index.isLt
  have hi : (e.index.val : ℝ)+1 ≤ d.p := by exact_mod_cast hiNat
  have hi0 : (0 : ℝ) ≤ e.index.val := Nat.cast_nonneg _
  constructor <;> dsimp [XYBandPort.height] <;> push_cast <;> linarith

def XYBandPort.profile {d : XYBandData} (e : XYBandPort d) : Profile :=
  if e.xFirst then xyYReceiverProfile d.L e.a e.height d.h d.hpos d.hsmall e.arm_room
  else xyYSenderProfile d.L e.a e.height d.h d.hpos d.hsmall e.arm_room

def XYBandPort.terminal {d : XYBandData} (e : XYBandPort d) : Rect :=
  if e.xFirst then xyYReceiverRect d.L e.a e.height d.h d.hpos d.hsmall e.arm_room 4
  else xyYSenderRect d.L e.a e.height d.h d.hpos d.hsmall e.arm_room 2

theorem XYBandPort.terminal_mem {d : XYBandData} (e : XYBandPort d) :
    e.terminal ∈ e.profile.rectangles := by
  unfold XYBandPort.terminal XYBandPort.profile
  split <;> simp only [xyYReceiverProfile_rectangles, xyYSenderProfile_rectangles]
  · exact List.mem_ofFn.mpr ⟨4, rfl⟩
  · exact List.mem_ofFn.mpr ⟨2, rfl⟩

theorem XYBandPort.spine_overlap {d : XYBandData} (e : XYBandPort d) :
    RectOverlap d.spine e.terminal := by
  obtain ⟨hl, hu⟩ := e.height_bounds
  have hh := d.hpos
  have hs := d.hsmall
  have ha := e.arm_room
  rw [rectOverlap_iff]
  intro j
  unfold XYBandPort.terminal
  split <;> constructor <;> fin_cases j <;>
    norm_num [XYBandData.spine, xyYReceiverRect, xyYReceiverCoordinates,
      xyYSenderRect, xyYSenderCoordinates, rectangle] <;> linarith

theorem XYBandPort.overlaps_base {d : XYBandData} (e : XYBandPort d) :
    (interior d.baseProfile.carrier ∩ interior e.profile.carrier).Nonempty := by
  obtain ⟨x, hxspine, hxterm⟩ := rectOverlap_interior e.spine_overlap
  have hm : d.spine ∈ d.baseProfile.rectangles := by simp
  exact ⟨x, interior_mono (rect_subset_profile hm) hxspine,
    interior_mono (rect_subset_profile e.terminal_mem) hxterm⟩

/-- The entire actual macro material, including all mixed-direction XY edges.
No absent edge contributes a port; the caller supplies exactly the edge list. -/
def xyYMacroProfile (d : XYBandData) (ports : List (XYBandPort d)) : Profile :=
  mergeStarProfiles d.baseProfile (ports.map XYBandPort.profile) (by
    intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact e.overlaps_base)

@[simp] theorem xyYMacroProfile_rectangles (d : XYBandData) (ports : List (XYBandPort d)) :
    (xyYMacroProfile d ports).rectangles =
      [d.spine, d.collar] ++ (ports.map XYBandPort.profile).flatMap Profile.rectangles := by
  simp only [xyYMacroProfile, mergeStarProfiles_rectangles, XYBandData.baseProfile_rectangles]

theorem XYBandPort.rect_bounds {d : XYBandData} (e : XYBandPort d)
    {r : Rect} (hr : r ∈ e.profile.rectangles) :
    d.L ≤ r.lo 0 ∧ r.hi 0 ≤ d.A+2*d.h ∧
    d.B+7 ≤ r.lo 1 ∧ r.hi 1 ≤ d.B+10*d.p+2 := by
  obtain ⟨hl, hu⟩ := e.height_bounds
  have ha := e.a_bound
  have hrbounds : d.L ≤ r.lo 0 ∧ r.hi 0 ≤ e.a+2*d.h ∧
      e.height-1/10 ≤ r.lo 1 ∧ r.hi 1 ≤ e.height+1/10 := by
    unfold XYBandPort.profile at hr
    split at hr <;> simp only [xyYReceiverProfile_rectangles, xyYSenderProfile_rectangles] at hr
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact xyYReceiverRect_bounds _ _ _ _ _ _ _ i
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact xyYSenderRect_bounds _ _ _ _ _ _ _ i
  rcases hrbounds with ⟨h0, h1, h2, h3⟩
  exact ⟨h0, by linarith, by linarith, by linarith⟩

/-- Every piece of the complete macro body, including the collar and all
receiver frames left after earlier neighbours have gone, has these bounds. -/
theorem xyYMacroProfile_rect_bounds (d : XYBandData) (ports : List (XYBandPort d))
    {r : Rect} (hr : r ∈ (xyYMacroProfile d ports).rectangles) :
    d.L-1/10 ≤ r.lo 0 ∧ r.hi 0 ≤ d.A+2*d.h ∧
    d.B+7 ≤ r.lo 1 ∧ r.hi 1 ≤ d.B+10*d.p+2 := by
  have hh := d.hpos
  have hL := d.left_room
  have hp : (1 : ℝ) ≤ d.p := by exact_mod_cast (show 1 ≤ d.p from d.ppos)
  rw [xyYMacroProfile_rectangles] at hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      norm_num [XYBandData.spine, XYBandData.collar, rectangle] <;> linarith
  · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h0, h1, h2, h3⟩ := e.rect_bounds hr
    exact ⟨by linarith, h1, h2, h3⟩

def XYBandData.gate (d : XYBandData) : Rect :=
  rectangle (d.L-11/100) (d.L-9/100) (d.B+8-1/100) (d.B+8+1/100)
    (by linarith) (by linarith)

theorem XYBandData.collar_gate_overlap (d : XYBandData) :
    RectOverlap d.collar d.gate := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [XYBandData.collar, XYBandData.gate, rectangle] <;> linarith

theorem xyYMacroProfile_overlaps_route (d : XYBandData) (ports : List (XYBandPort d))
    (route : Profile) (hgate : d.gate.closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior (xyYMacroProfile d ports).carrier).Nonempty := by
  obtain ⟨x, hxcol, hxgate⟩ := rectOverlap_interior d.collar_gate_overlap
  have hm : d.collar ∈ (xyYMacroProfile d ports).rectangles := by
    rw [xyYMacroProfile_rectangles]
    simp
  exact ⟨x, interior_mono hgate hxgate, interior_mono (rect_subset_profile hm) hxcol⟩

/-- The source's private macro heights, using zero-based finite labels. -/
def xyBandBase (cMin : ℝ) (p q : ℕ) (j : Fin q) : ℝ :=
  cMin-1000-100*((p : ℝ)+1)*((q : ℝ)-j.val)

theorem xyBandBase_below_caps (cMin : ℝ) (p q : ℕ) (j : Fin q) :
    xyBandBase cMin p q j + 10*p+2 < cMin-1000 := by
  have hjNat : j.val+1 ≤ q := j.isLt
  have hj : (j.val : ℝ)+1 ≤ q := by exact_mod_cast hjNat
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hprod : ((p : ℝ)+1) ≤ ((p : ℝ)+1)*((q : ℝ)-j.val) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p : ℝ)+1 by linarith)
      (show (0 : ℝ) ≤ (q : ℝ)-j.val-1 by linarith)]
  unfold xyBandBase
  nlinarith

theorem xyBandBase_separated (cMin : ℝ) (p q : ℕ) (j k : Fin q) (hjk : j < k) :
    xyBandBase cMin p q j + 10*p+2 < xyBandBase cMin p q k + 7 := by
  have hjkNat : j.val+1 ≤ k.val := hjk
  have hgap : (j.val : ℝ)+1 ≤ k.val := by exact_mod_cast hjkNat
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hprod : ((p : ℝ)+1) ≤ ((p : ℝ)+1)*((k.val : ℝ)-j.val) := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (p : ℝ)+1 by linarith)
      (show (0 : ℝ) ≤ (k.val : ℝ)-j.val-1 by linarith)]
  unfold xyBandBase
  nlinarith

#print axioms xyXSenderProfile
#print axioms xyYReceiverProfile
#print axioms xyYSenderProfile
#print axioms xyYMacroProfile
#print axioms xyYMacroProfile_rect_bounds
#print axioms xyBandBase_separated

end

end BlockGeom
end Conj1
