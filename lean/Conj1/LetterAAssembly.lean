import Conj1.LetterAStageZContacts

/-! Complete X/Y/Z graph assembly from the explicit planar forest constructor.
This conditional theorem is an intermediate result, not the final existence
claim: AttachmentPrinciple must be proved by the geometric induction. -/
noncomputable section
namespace Conj1.LetterA.ZStage
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {D : TerminalData G χ s} {F : XStage D} {H : YStage F} (K : ZStage H)

def fullProfile (v : V) : Profile := by
  classical
  exact if hx : χ v = .x then F.profile ⟨v, hx⟩
    else if hy : χ v = .y then H.profile ⟨v, hy⟩
    else K.profile ⟨v, by cases hh : χ v <;> simp_all⟩
theorem full_simple (v : V) : IsSimpleProfile (K.fullProfile v) := by
  cases h : χ v with
  | x => simpa [fullProfile, h] using F.simple ⟨v, h⟩
  | y => simpa [fullProfile, h] using H.simple ⟨v, h⟩
  | z => simpa [fullProfile, h] using K.simple ⟨v, h⟩

theorem full_same (u v : V) (huv : u ≠ v) (hc : χ u = χ v) :
    Disjoint (polygonSet (χ u) (s u) (K.fullProfile u))
      (polygonSet (χ v) (s v) (K.fullProfile v)) := by
  cases hu : χ u with
  | x =>
    have hv : χ v = .x := hc.symm.trans hu
    simpa [fullProfile, hu, hv] using F.disjoint ⟨u, hu⟩ ⟨v, hv⟩
      (fun he => huv (congrArg Subtype.val he))
  | y =>
    have hv : χ v = .y := hc.symm.trans hu
    simpa [fullProfile, hu, hv] using H.disjoint ⟨u, hu⟩ ⟨v, hv⟩
      (fun he => huv (congrArg Subtype.val he))
  | z =>
    have hv : χ v = .z := hc.symm.trans hu
    simpa [fullProfile, hu, hv] using K.disjoint ⟨u, hu⟩ ⟨v, hv⟩
      (fun he => huv (congrArg Subtype.val he))

theorem full_edge (u v : V) (huv : G.Adj u v) (hc : colourIndex (χ u) < colourIndex (χ v)) :
    OrientedSegmentContact (χ u) (χ v) (s u) (s v) (K.fullProfile u) (K.fullProfile v) := by
  rcases ordered_colours hc with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simpa [fullProfile, hu, hv] using H.xy_contact ⟨u, hu⟩ ⟨v, hv⟩ huv
  · simpa [fullProfile, hu, hv, priorNormal, priorVertex, YStage.priorProfile] using
      K.prior_contact (Sum.inl ⟨u, hu⟩) ⟨v, hv⟩ huv
  · simpa [fullProfile, hu, hv, priorNormal, priorVertex, YStage.priorProfile] using
      K.prior_contact (Sum.inr ⟨u, hu⟩) ⟨v, hv⟩ huv

theorem full_nonedge (u v : V) (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    Disjoint (polygonSet (χ u) (s u) (K.fullProfile u))
      (polygonSet (χ v) (s v) (K.fullProfile v)) := by
  have hnr : ¬ G.Adj v u := fun h => hn h.symm
  by_cases he : χ u = χ v
  · exact K.full_same u v huv he
  cases hu : χ u <;> cases hv : χ v
  · exact (he (hu.trans hv.symm)).elim
  · simpa [fullProfile, hu, hv] using H.xy_nonedge ⟨u, hu⟩ ⟨v, hv⟩ hn
  · simpa [fullProfile, hu, hv, priorNormal, priorVertex, YStage.priorProfile] using
      K.prior_nonedge (Sum.inl ⟨u, hu⟩) ⟨v, hv⟩ hn
  · simpa [fullProfile, hu, hv] using (H.xy_nonedge ⟨v, hv⟩ ⟨u, hu⟩ hnr).symm
  · exact (he (hu.trans hv.symm)).elim
  · simpa [fullProfile, hu, hv, priorNormal, priorVertex, YStage.priorProfile] using
      K.prior_nonedge (Sum.inr ⟨u, hu⟩) ⟨v, hv⟩ hn
  · simpa [fullProfile, hu, hv, priorNormal, priorVertex, YStage.priorProfile] using
      (K.prior_nonedge (Sum.inl ⟨v, hv⟩) ⟨u, hu⟩ hnr).symm
  · simpa [fullProfile, hu, hv, priorNormal, priorVertex, YStage.priorProfile] using
      (K.prior_nonedge (Sum.inr ⟨v, hv⟩) ⟨u, hu⟩ hnr).symm
  · exact (he (hu.trans hv.symm)).elim

def zeroRepresentation : ZeroRepresentation G χ s where
  profile := K.fullProfile
  simple := K.full_simple
  edge := K.full_edge
  nonedge := K.full_nonedge
  no_triple := by
    apply Trace.no_triples_of_xy_below
      (fun v => polygonSet (χ v) (s v) (K.fullProfile v)) χ s (-2 * D.R)
    · exact fun _ _ hp => hp.1
    · exact K.full_same
    · intro u v hu hv p hp
      apply H.xy_below ⟨u, hu⟩ ⟨v, hv⟩ p
      simpa [fullProfile, hu, hv] using hp
    · intro v hv
      have hb := (abs_lt.mp (D.bounds v)).1
      linarith [D.radius]

#print axioms zeroRepresentation
end Conj1.LetterA.ZStage

namespace Conj1.LetterA

theorem zero_of_attachment (hF : Forest.AttachmentPrinciple) : ZeroThicknessStatement := by
  intro V _ G χ s hχ
  obtain ⟨D⟩ := exists_terminalData G χ s
  obtain ⟨F⟩ := exists_xStage hF D
  obtain ⟨H⟩ := exists_yStage hF F
  obtain ⟨K⟩ := exists_zStage hF H
  exact ⟨K.zeroRepresentation⟩

#print axioms zero_of_attachment
end Conj1.LetterA
end

