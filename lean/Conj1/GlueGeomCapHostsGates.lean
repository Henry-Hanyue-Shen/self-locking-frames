import Mathlib
import Conj1.GlueGeomCapHosts

/-! Positive-area attachment of the actual local host material to fixed gates.
Only the listed pad rectangle is used; a protection envelope is never filled. -/

namespace Conj1
namespace GlueGeom
namespace CapHosts

open BlockGeom BlockGeom.Caps

noncomputable section

def Patch.Attached {h : ℝ} (p : Patch h) : Prop :=
  ∃ r ∈ p.profile.rectangles, RectOverlap r p.gate

theorem Patch.overlaps_route {h : ℝ} (p : Patch h) (ha : p.Attached)
    (route : Profile) (hgate : p.gate.closed ⊆ route.carrier) :
    (interior route.carrier ∩ interior p.profile.carrier).Nonempty := by
  obtain ⟨r, hr, hov⟩ := ha
  obtain ⟨x, hx, hy⟩ := rectOverlap_interior hov
  exact ⟨x, interior_mono hgate hy, interior_mono (rect_subset_profile hr) hx⟩

private theorem ordinary_core_attached (k : OrdinaryHostKind) (r c h : ℝ)
    (hh : 0 < h) (hs : h < 1/1000) :
    ∃ t ∈ (ordinaryHostProfile k r c h hh hs).rectangles,
      RectOverlap t (ordinaryHostGate k r c) := by
  refine ⟨_, ?_, ordinaryHostGate_overlap k r c h hh hs⟩
  rw [ordinaryHostProfile_rectangles]
  exact List.mem_ofFn.mpr ⟨5, rfl⟩

private theorem key_core_attached (r c h : ℝ) (hh : 0 < h) (hs : h < 1/1000) :
    ∃ t ∈ (keyHostProfile r c h hh hs).rectangles,
      RectOverlap t (rootHostGate r c) := by
  refine ⟨_, ?_, keyHostGate_overlap r c h hh hs⟩
  rw [keyHostProfile_rectangles]
  exact List.mem_ofFn.mpr ⟨4, rfl⟩

theorem ordinary_attached (d : Data) (c : ℝ) (p : OrdinaryPort d) :
    (ordinary d c p).Attached := by
  cases p with
  | xEarlier p =>
    exact ordinary_core_attached .xBeforeZ p.eta c d.h d.hpos d.hsmall
  | zEarlierX p =>
    exact ordinary_core_attached .zBeforeX p.eta c d.h d.hpos d.hsmall
  | yEarlier p =>
    exact ordinary_core_attached .yBeforeZ p.xi c d.h d.hpos d.hsmall
  | zEarlierY p =>
    exact ordinary_core_attached .zBeforeY p.xi c d.h d.hpos d.hsmall

def rootPad (r c : ℝ) : Rect :=
  Gadgets.rawRect r c (-1/10) (1/5) (-1) (-9/20) (by norm_num) (by norm_num)

theorem rootPad_overlap (r c : ℝ) : RectOverlap (rootPad r c) (rootHostGate r c) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [rootPad, rootHostGate, Gadgets.rawRect, Gadgets.uv, rectangle] <;> linarith

theorem rootZ_attached (d : Data) (c : ℝ) (framed : Bool) (p : KeyPort d) :
    (rootZ d c framed p).Attached := by
  cases p with
  | xHost p =>
    cases framed
    · exact key_core_attached p.eta c d.h d.hpos d.hsmall
    · refine ⟨rootPad p.eta c, ?_, rootPad_overlap p.eta c⟩
      simp [rootZ, Gadgets.Full.stdHostProfile_rectangles, Gadgets.Full.stdHostRects,
        rootPad, Gadgets.xyz]
  | yHost p =>
    cases framed
    · exact key_core_attached p.xi c d.h d.hpos d.hsmall
    · refine ⟨rootPad p.xi c, ?_, rootPad_overlap p.xi c⟩
      simp [rootZ, Gadgets.Full.rootZYHostProfile_rectangles, Gadgets.Full.rootZYHostRects,
        rootPad, Gadgets.xyz]

def rootYPad (r c : ℝ) : Rect :=
  Gadgets.rawRect r c (-1/10) (1/10) (-1) (-9/10) (by norm_num) (by norm_num)

theorem rootYPad_overlap (r c : ℝ) : RectOverlap (rootYPad r c) (rootHostGate r c) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [rootYPad, rootHostGate, Gadgets.rawRect, Gadgets.uv, rectangle] <;> linarith

theorem rootY_attached (d : Data) (c : ℝ) (p : YPort d) : (rootY d c p).Attached := by
  refine ⟨rootYPad p.xi c, ?_, rootYPad_overlap p.xi c⟩
  simp [rootY, Gadgets.Full.rootYZRootProfile_rectangles, Gadgets.Full.rootYZRootRects,
    rootYPad, Gadgets.xyz]

def bridgeXPad (d : Data) (r c : ℝ) : Rect :=
  Gadgets.rawRect r c (1/2) 1 (-1/10) (-d.h) (by norm_num) (by linarith [d.hsmall])

theorem bridgeXPad_overlap (d : Data) (r c : ℝ) :
    RectOverlap (bridgeXPad d r c) (ordinaryHostGate .xBeforeZ r c) := by
  rw [rectOverlap_iff]
  intro j
  constructor <;> fin_cases j <;>
    norm_num [bridgeXPad, ordinaryHostGate, Gadgets.rawRect, Gadgets.uv, rectangle] <;>
    linarith [d.hsmall]

theorem bridgeX_attached (d : Data) (c : ℝ) (p : XPort d) : (bridgeX d c p).Attached := by
  refine ⟨bridgeXPad d p.eta c, ?_, bridgeXPad_overlap d p.eta c⟩
  simp [bridgeX, Gadgets.Full.bridgeXZXProfile_rectangles, Gadgets.Full.bridgeXZXRects,
    bridgeXPad, Gadgets.xyz]

def bridgeYPad (L lam : ℝ) (hlam : 1 < lam) (d : Data) (c : ℝ) (p : YPort d) : Rect :=
  Gadgets.rawRect (leftStretch L lam p.xi+16*(lam*d.h)) c
    (-16*(lam*d.h)-lam) (-16*(lam*d.h)-lam/2) (-1/10) (-d.h)
    (by linarith) (by linarith [d.hsmall])

theorem bridgeYPad_overlap (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (c : ℝ) (p : YPort d) (hleft : p.xi ≤ L) :
    RectOverlap (bridgeYPad L lam hlam d c p)
      (mapRect (xStretchPlaneAxes L lam (by linarith))
        (ordinaryHostGate .zBeforeY p.xi c)) := by
  rw [rectOverlap_iff]
  intro j
  fin_cases j
  · change leftStretch L lam p.xi+16*(lam*d.h)+(-16*(lam*d.h)-lam) <
        leftStretch L lam (p.xi + (-1) + 1/100) ∧
      leftStretch L lam (p.xi + (-1) - 1/100) <
        leftStretch L lam p.xi+16*(lam*d.h)+(-16*(lam*d.h)-lam/2)
    rw [leftStretch_of_le hleft,
      leftStretch_of_le (show p.xi + (-1) + 1/100 ≤ L by linarith),
      leftStretch_of_le (show p.xi + (-1) - 1/100 ≤ L by linarith)]
    constructor <;> nlinarith
  · constructor <;>
      norm_num [bridgeYPad, mapRect, xStretchPlaneAxes, ordinaryHostGate,
        Gadgets.rawRect, Gadgets.uv, rectangle] <;> linarith [d.hsmall]

theorem bridgeY_attached (L lam : ℝ) (hlam : 1 < lam)
    (d : Data) (c : ℝ) (p : YPort d) (hleft : p.xi ≤ L) :
    (bridgeY L lam hlam d c p).Attached := by
  refine ⟨bridgeYPad L lam hlam d c p, ?_, bridgeYPad_overlap L lam hlam d c p hleft⟩
  simp [bridgeY, Gadgets.Full.bridgeYZYProfile_rectangles, Gadgets.Full.bridgeYZYRects,
    bridgeYPad, yzOrigin, Gadgets.xyz]

theorem mapped_overlap (e : Fin 2 → ℝ ≃o ℝ) {r t : Rect}
    (h : RectOverlap r t) : RectOverlap (mapRect e r) (mapRect e t) := by
  rw [rectOverlap_iff] at h ⊢
  intro j
  exact ⟨(e j).strictMono (h j).1, (e j).strictMono (h j).2⟩

theorem Patch.attached_stretchY {h : ℝ} (L lam : ℝ) (hlam : 0 < lam)
    (p : Patch h) (hp : p.Attached) : (p.stretchY L lam hlam).Attached := by
  obtain ⟨r, hr, hov⟩ := hp
  by_cases hn : p.normal = .x
  · exact ⟨r, by simpa [Patch.stretchY, hn] using hr,
      by simpa [Patch.stretchY, hn] using hov⟩
  · refine ⟨mapRect (xStretchPlaneAxes L lam hlam) r, ?_, ?_⟩
    · simpa [Patch.stretchY, hn, stretchProfile] using
        (List.mem_map.mpr ⟨r, hr, rfl⟩ :
          mapRect (xStretchPlaneAxes L lam hlam) r ∈
            p.profile.rectangles.map (mapRect (xStretchPlaneAxes L lam hlam)))
    · simpa [Patch.stretchY, hn] using mapped_overlap (xStretchPlaneAxes L lam hlam) hov

#print axioms rootZ_attached
#print axioms rootY_attached
#print axioms bridgeX_attached
#print axioms bridgeY_attached
#print axioms Patch.overlaps_route

end
end CapHosts
end GlueGeom
end Conj1
