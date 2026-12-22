import Conj1.LetterATrace3D
import Conj1.LetterASeparation

/-! Section obstacles inherit disjointness from the actual earlier polygons.
In particular the X/Y sections on a Z plane are disjoint whenever every
X/Y intersection is below that plane.  Repeated supports need no exception. -/

noncomputable section

namespace Conj1.LetterA.Trace

def planeSection (S : Set Point) (b : Axis) (t : ℝ) : Set Point :=
  S ∩ {p : Point | p b = t}

theorem section_disjoint_of_disjoint {S T : Set Point} (h : Disjoint S T)
    (b : Axis) (t : ℝ) : Disjoint (planeSection S b t) (planeSection T b t) :=
  h.mono Set.inter_subset_left Set.inter_subset_left

theorem section_disjoint_of_below {S T : Set Point} {b : Axis} {d t : ℝ}
    (hbelow : ∀ p ∈ S ∩ T, p b < d) (hdt : d ≤ t) :
    Disjoint (planeSection S b t) (planeSection T b t) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hb := hbelow p ⟨hp.1, hq.1⟩
  have hpb : p b = t := hp.2
  linarith

theorem triple_empty_of_cross_below {S T U : Set Point} {b : Axis} {d : ℝ}
    (hbelow : ∀ p ∈ S ∩ T, p b < d) (hU : ∀ p ∈ U, d ≤ p b) :
    S ∩ T ∩ U = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨hpST, hpU⟩
  exact (not_lt_of_ge (hU p hpU)) (hbelow p hpST)

/-- Once each colour family is disjoint and every XY contact is below
the Z support planes, all triple intersections are excluded.  This is
independent of support injectivity and of how the Z contacts were routed. -/
theorem no_triples_of_xy_below {V : Type*} (P : V → Set Point)
    (colour : V → Axis) (support : V → ℝ) (d : ℝ)
    (hplane : ∀ v p, p ∈ P v → p (colour v) = support v)
    (hsame : ∀ u v, u ≠ v → colour u = colour v → Disjoint (P u) (P v))
    (hXY : ∀ u v, colour u = .x → colour v = .y →
      ∀ p ∈ P u ∩ P v, p .z < d)
    (hZ : ∀ v, colour v = .z → d ≤ support v) :
    ∀ u v w, u ≠ v → u ≠ w → v ≠ w → P u ∩ P v ∩ P w = ∅ := by
  intro u v w huv huw hvw
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨⟨hpu, hpv⟩, hpw⟩
  have hncUV : colour u ≠ colour v := by
    intro h
    exact Set.disjoint_left.mp (hsame u v huv h) hpu hpv
  have hncUW : colour u ≠ colour w := by
    intro h
    exact Set.disjoint_left.mp (hsame u w huw h) hpu hpw
  have hncVW : colour v ≠ colour w := by
    intro h
    exact Set.disjoint_left.mp (hsame v w hvw h) hpv hpw
  have noxyz (i j k : V) (hi : colour i = .x) (hj : colour j = .y)
      (hk : colour k = .z) (hpi : p ∈ P i) (hpj : p ∈ P j) (hpk : p ∈ P k) : False := by
    have hb := hXY i j hi hj p ⟨hpi, hpj⟩
    have hp := hplane k p hpk
    rw [hk] at hp
    have hz := hZ k hk
    linarith
  cases hu : colour u <;> cases hv : colour v <;> cases hw : colour w
  all_goals first
    | exact hncUV (hu.trans hv.symm)
    | exact hncUW (hu.trans hw.symm)
    | exact hncVW (hv.trans hw.symm)
    | exact noxyz u v w hu hv hw hpu hpv hpw
    | exact noxyz u w v hu hw hv hpu hpw hpv
    | exact noxyz v u w hv hu hw hpv hpu hpw
    | exact noxyz v w u hv hw hu hpv hpw hpu
    | exact noxyz w u v hw hu hv hpw hpu hpv
    | exact noxyz w v u hw hv hu hpw hpv hpu

/-- The XY-below-Z invariant gives the entire mixed obstacle family at Z,
including all accidental traces and all equal-support colour copies. -/
theorem mixed_sections_pairwise {I J : Type*}
    (X : I → Set Point) (Y : J → Set Point)
    (hX : Pairwise (fun i k => Disjoint (X i) (X k)))
    (hY : Pairwise (fun i k => Disjoint (Y i) (Y k)))
    (d t : ℝ) (hdt : d ≤ t)
    (hXY : ∀ i k, ∀ p ∈ X i ∩ Y k, p .z < d) :
    Pairwise (fun i k : I ⊕ J =>
      Disjoint (planeSection (Sum.elim X Y i) .z t) (planeSection (Sum.elim X Y k) .z t)) := by
  intro i k hik
  cases i with
  | inl i =>
    cases k with
    | inl k =>
      exact section_disjoint_of_disjoint (hX (fun h => hik (congrArg Sum.inl h))) .z t
    | inr k => exact section_disjoint_of_below (hXY i k) hdt
  | inr i =>
    cases k with
    | inl k => exact (section_disjoint_of_below (hXY k i) hdt).symm
    | inr k =>
      exact section_disjoint_of_disjoint (hY (fun h => hik (congrArg Sum.inr h))) .z t

theorem eq_of_plane_project_eq {b : Axis} {p q : Point}
    (hn : p b = q b) (hp : b.project p = b.project q) : p = q := by
  funext d
  cases b <;> cases d
  · exact hn
  · simpa only [Axis.project, Axis.tangent, if_pos] using congrFun hp 0
  · simpa [Axis.project, Axis.tangent] using congrFun hp 1
  · simpa only [Axis.project, Axis.tangent, if_pos] using congrFun hp 0
  · exact hn
  · simpa [Axis.project, Axis.tangent] using congrFun hp 1
  · simpa only [Axis.project, Axis.tangent, if_pos] using congrFun hp 0
  · simpa [Axis.project, Axis.tangent] using congrFun hp 1
  · exact hn

theorem projected_sections_disjoint {S T : Set Point} {b : Axis} {t : ℝ}
    (hd : Disjoint (planeSection S b t) (planeSection T b t)) :
    Disjoint (b.project '' planeSection S b t) (b.project '' planeSection T b t) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
  have heq := eq_of_plane_project_eq (hx.2.trans hy.2.symm) (hxp.trans hyp.symm)
  subst y
  exact Set.disjoint_left.mp hd hx hy

theorem sectionPieceSegment_subset {a b : Axis} (hab : a ≠ b)
    (s t : ℝ) (q : Profile) (C : SectionPiece q a b t) :
    (sectionPieceSegment hab s t q C).box.closed ⊆ planeSection (polygonSet a s q) b t := by
  change (sectionPieceSegment hab s t q C).box.closed ⊆
    polygonSet a s q ∩ {p : Point | p b = t}
  rw [polygon_section_decomposition hab]
  intro p hp
  exact Set.mem_iUnion.mpr ⟨C, hp⟩

abbrev FamilySectionPiece {V : Type*} (q : V → Profile) (normal : V → Axis)
    (b : Axis) (t : ℝ) := Σ v, SectionPiece (q v) (normal v) b t

def familySectionBox {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (C : FamilySectionPiece q normal b t) : Box :=
  (sectionPieceSegment (hab C.1) (support C.1) t (q C.1) C.2).box

theorem familySectionBox_pairwise {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (hsep : Pairwise (fun u v =>
      Disjoint (planeSection (polygonSet (normal u) (support u) (q u)) b t)
        (planeSection (polygonSet (normal v) (support v) (q v)) b t))) :
    Pairwise (fun C D : FamilySectionPiece q normal b t =>
      Disjoint (familySectionBox q normal support b t hab C).closed
        (familySectionBox q normal support b t hab D).closed) := by
  rintro ⟨u, C⟩ ⟨v, D⟩ hne
  by_cases huv : u = v
  · subst v
    exact sectionPieceSegment_pairwise (hab u) (support u) t (q u)
      (fun h => hne (congrArg (Sigma.mk u) h))
  · exact (hsep huv).mono
      (sectionPieceSegment_subset (hab u) (support u) t (q u) C)
      (sectionPieceSegment_subset (hab v) (support v) t (q v) D)

def planarFamilyPiece {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (C : FamilySectionPiece q normal b t) : Set PlanePoint :=
  b.project '' (familySectionBox q normal support b t hab C).closed

/-- Each projected obstacle is exactly an axis-parallel interval, rather
than a bounding box around possibly disconnected material. -/
theorem planarFamilyPiece_interval {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (C : FamilySectionPiece q normal b t) :
    planarFamilyPiece q normal support b t hab C =
      linePoint (traceIndex b (normal C.1)) (support C.1) '' C.2.val := by
  unfold planarFamilyPiece familySectionBox
  rw [sectionPieceSegment_closed, Set.image_image]
  congr 1
  funext r
  exact jointPoint_project_second (hab C.1) _ _ _

theorem planarFamilyPiece_pairwise {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (hsep : Pairwise (fun u v =>
      Disjoint (planeSection (polygonSet (normal u) (support u) (q u)) b t)
        (planeSection (polygonSet (normal v) (support v) (q v)) b t))) :
    Pairwise (fun C D : FamilySectionPiece q normal b t =>
      Disjoint (planarFamilyPiece q normal support b t hab C)
        (planarFamilyPiece q normal support b t hab D)) := by
  intro C D hne
  apply Set.disjoint_left.mpr
  rintro p ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
  have hx' := sectionPieceSegment_subset (hab C.1) (support C.1) t (q C.1) C.2 hx
  have hy' := sectionPieceSegment_subset (hab D.1) (support D.1) t (q D.1) D.2 hy
  have heq := eq_of_plane_project_eq (hx'.2.trans hy'.2.symm) (hxp.trans hyp.symm)
  subst y
  exact Set.disjoint_left.mp (familySectionBox_pairwise q normal support b t hab hsep hne) hx hy

theorem planarFamilyPiece_compact {V : Type*} (q : V → Profile) (normal : V → Axis)
    (support : V → ℝ) (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (C : FamilySectionPiece q normal b t) :
    IsCompact (planarFamilyPiece q normal support b t hab C) := by
  apply (box_compact (familySectionBox q normal support b t hab C)).image
  exact continuous_pi (fun j => continuous_apply (b.tangent j))

theorem planarFamilyPiece_clearance {V : Type*} [Fintype V]
    (q : V → Profile) (normal : V → Axis) (support : V → ℝ)
    (b : Axis) (t : ℝ) (hab : ∀ v, normal v ≠ b)
    (hsep : Pairwise (fun u v =>
      Disjoint (planeSection (polygonSet (normal u) (support u) (q u)) b t)
        (planeSection (polygonSet (normal v) (support v) (q v)) b t))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ C D : FamilySectionPiece q normal b t, C ≠ D →
      ∀ x ∈ planarFamilyPiece q normal support b t hab C,
      ∀ y ∈ planarFamilyPiece q normal support b t hab D, ρ ≤ dist x y := by
  exact BlockTwoNormalCycle.finite_envelope_clearance
    (planarFamilyPiece q normal support b t hab)
    (planarFamilyPiece_compact q normal support b t hab)
    (fun _ _ h => planarFamilyPiece_pairwise q normal support b t hab hsep h)

#print axioms mixed_sections_pairwise
#print axioms planarFamilyPiece_pairwise
#print axioms planarFamilyPiece_interval
#print axioms triple_empty_of_cross_below
#print axioms no_triples_of_xy_below
#print axioms planarFamilyPiece_clearance

end Conj1.LetterA.Trace
