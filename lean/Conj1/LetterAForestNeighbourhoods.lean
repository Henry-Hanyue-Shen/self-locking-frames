import Conj1.LetterAForestWhiskerFinite
import Conj1.LetterAAmbientDisks

/-! Complement paths from actual arbitrarily small disk envelopes.  The
envelope property for a disk with finitely many controlled interval whiskers
is constructed using the preceding finite ambient attachment theorem. -/

noncomputable section

namespace Conj1.LetterA.Forest

def HasAmbientDiskEnvelopes (K : Set PlanePoint) : Prop :=
  ∀ U : Set PlanePoint, IsOpen U → K ⊆ U →
    ∃ h : PlanePoint ≃ₜ PlanePoint, K ⊆ Detour.ambientBall h 1 ∧ Detour.ambientBall h 1 ⊆ U

theorem ambientBall_image (e h : PlanePoint ≃ₜ PlanePoint) :
    Detour.ambientBall (h.symm.trans e) 1 = h '' Detour.ambientBall e 1 := by
  ext x
  constructor
  · intro hx
    exact ⟨h.symm x, hx, h.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    change ‖e (h.symm (h y))‖ ≤ 1
    rwa [h.symm_apply_apply]

theorem whisker_envelopes {A : Type*} [Fintype A]
    (q : Profile) (e : PlanePoint ≃ₜ PlanePoint) (he : q.carrier = Detour.ambientBall e 1)
    (I : A → ObstacleInterval) (J : ∀ a, ContactInterval (I a))
    (Z : ∀ a, LeafTipZone q (I a) (J a))
    (hc : ∀ a, q.carrier ∩ (I a).carrier = (J a).carrier)
    (hII : ∀ a b, a ≠ b → Disjoint (I a).carrier (I b).carrier) :
    HasAmbientDiskEnvelopes (q.carrier ∪ ⋃ a, (I a).carrier) := by
  intro U hU hsub
  obtain ⟨p, h, him, hcontain, hpU⟩ := exists_whisker_envelope q I J Z hc hII hU
    (Set.Subset.trans Set.subset_union_left hsub)
    (fun a x hx => hsub (Or.inr (Set.mem_iUnion.mpr ⟨a, hx⟩)))
  refine ⟨h.symm.trans e, ?_, ?_⟩
  · rw [ambientBall_image, ← he, him]
    exact hcontain
  · rw [ambientBall_image, ← he, him]
    exact hpU

theorem closedBox_envelopes (b : Detour.ClosedBox) : HasAmbientDiskEnvelopes b.carrier := by
  intro U hU hsub
  have hd : Disjoint b.carrier Uᶜ := Set.disjoint_left.mpr (fun _ hx hn => hn (hsub hx))
  obtain ⟨δ, hδ, havoid⟩ := closedBox_enlargement_avoid hU.isClosed_compl b hd
  let r := b.enlarge δ hδ
  have hr : Detour.ambientBall (Detour.rectChart r) 1 = r.closed := by
    ext x
    exact Detour.rectChart_norm_le_iff r x
  refine ⟨Detour.rectChart r, ?_, ?_⟩
  · rw [hr]
    exact (b.localPush δ hδ).subset
  · rw [hr]
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp (havoid δ hδ le_rfl) hx hn

theorem joinedIn_of_disjoint_envelopes {A : Type*} [Fintype A]
    (K : A → Set PlanePoint) (hK : ∀ a, IsCompact (K a))
    (hd : ∀ a b, a ≠ b → Disjoint (K a) (K b))
    (henv : ∀ a, HasAmbientDiskEnvelopes (K a)) (x y : PlanePoint)
    (hx : x ∉ ⋃ a, K a) (hy : y ∉ ⋃ a, K a) :
    JoinedIn (⋃ a, K a)ᶜ x y := by
  obtain ⟨U, hU, hKU, hUU, hxU, hyU⟩ := Detour.finite_compact_neighbourhoods K hK hd x y
    (fun a ha => hx (Set.mem_iUnion.mpr ⟨a, ha⟩))
    (fun a ha => hy (Set.mem_iUnion.mpr ⟨a, ha⟩))
  choose e hKe heU using (fun a => henv a (U a) (hU a) (hKU a))
  have hdisj : ∀ a b, a ≠ b → Disjoint (Detour.ambientBall (e a) 1) (Detour.ambientBall (e b) 1) :=
    fun a b hab => (hUU a b hab).mono (heU a) (heU b)
  have hx' : x ∉ ⋃ a, Detour.ambientBall (e a) 1 := by
    intro hm
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hm
    exact hxU a (heU a ha)
  have hy' : y ∉ ⋃ a, Detour.ambientBall (e a) 1 := by
    intro hm
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hm
    exact hyU a (heU a ha)
  apply (Detour.joinedIn_disjoint_ambient_disks e hdisj x y hx' hy').mono
  intro z hz hm
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hm
  exact hz (Set.mem_iUnion.mpr ⟨a, hKe a ha⟩)

theorem disjoint_envelopes_complement_pathConnected {A : Type*} [Fintype A]
    (K : A → Set PlanePoint) (hK : ∀ a, IsCompact (K a))
    (hd : ∀ a b, a ≠ b → Disjoint (K a) (K b))
    (henv : ∀ a, HasAmbientDiskEnvelopes (K a)) :
    IsPathConnected (⋃ a, K a)ᶜ := by
  have hcompact : IsCompact (⋃ a, K a) := isCompact_iUnion hK
  obtain ⟨r, hr, _, _⟩ := exists_free_terminal_rectangles (I := Unit)
    (⋃ a, K a) hcompact (fun _ => ∅)
  let z : PlanePoint := (r ()).lo
  have hz : z ∉ ⋃ a, K a := by
    intro hm
    exact Set.disjoint_left.mp (hr ())
      (show z ∈ (r ()).closed from fun j => ⟨le_rfl, (r ()).positive j |>.le⟩) hm
  apply isPathConnected_iff.mpr
  exact ⟨⟨z, hz⟩, fun x hx y hy => joinedIn_of_disjoint_envelopes K hK hd henv x y hx hy⟩

#print axioms whisker_envelopes
#print axioms closedBox_envelopes
#print axioms disjoint_envelopes_complement_pathConnected

end Conj1.LetterA.Forest

end
