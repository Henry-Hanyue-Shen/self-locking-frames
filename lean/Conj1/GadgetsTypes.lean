import Mathlib
import Conj1.GadgetsIntervals

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

structure LocalJoint (p q : Plate) (e : Dir) : Prop where
  disjoint : ¬ Collision p q 0
  face : FaceContact p q
  mask : F p q = {e}

theorem LocalJoint.realJoint {p q : Plate} {e : Dir}
    (H : LocalJoint p q e) : RealJoint p q :=
  realJoint_of_singleton H.mask

theorem LocalJoint.five_blocked {p q : Plate} {e : Dir}
    (H : LocalJoint p q e) : ∀ d : Dir, d ≠ e → d ∉ F p q := by
  intro d hd
  rw [H.mask]
  simpa using hd

theorem LocalJoint.reverse {p q : Plate} {e : Dir}
    (H : LocalJoint p q e) : LocalJoint q p (-e) := by
  refine ⟨?_, faceContact_symm.mp H.face, ?_⟩
  · intro hc
    apply H.disjoint
    simpa using (collision_reverse q p 0).mp hc
  · rw [F_reverse, H.mask]
    simp

theorem LocalJoint.blocked_card {p q : Plate} {e : Dir}
    (H : LocalJoint p q e) : (Finset.univ \ F p q).card = 5 := by
  rw [H.mask]
  cases e <;> decide

theorem OneBlockedWindow.initial {bs cs : List Box} {bad : Dir} {h : ℝ}
    (H : OneBlockedWindow bs cs bad h) (hh : 0 ≤ h) : ¬ Hits bs cs 0 := by
  have he : ∃ d : Dir, d ≠ bad := by cases bad <;> decide
  obtain ⟨d, hd⟩ := he
  simpa using H.safe d hd 0 le_rfl hh

@[simp] theorem posX_displacement (t : ℝ) : Dir.posX.displacement t = xyz t 0 0 := by
  funext a
  cases a <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, xyz]

@[simp] theorem posY_displacement (t : ℝ) : Dir.posY.displacement t = xyz 0 t 0 := by
  funext a
  cases a <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, xyz]

@[simp] theorem posZ_displacement (t : ℝ) : Dir.posZ.displacement t = xyz 0 0 t := by
  funext a
  cases a <;> simp [Dir.displacement, Dir.vec, Dir.axis, Dir.sign, xyz]

structure LocalWedge (a b w : Plate) (first free : Dir) : Prop where
  joint : LocalJoint a b first
  disjointA : ¬ Collision w a 0
  disjointB : ¬ Collision w b 0
  faceA : FaceContact w a
  faceB : FaceContact w b
  mask : F w a ∩ F w b = {free}
  frontA : Disjoint (FrontRegion w free) a.solid
  frontB : Disjoint (FrontRegion w free) b.solid
  extractA : ∀ t : ℝ, 0 ≤ t → ¬ Collision w a (free.displacement t)
  extractB : ∀ t : ℝ, 0 ≤ t → ¬ Collision w b (free.displacement t)

def localTriple (a b w : Plate) : Fin 3 → Plate := ![w, a, b]

theorem localTriple_freeRays (a b w : Plate) :
    FreeRays (localTriple a b w) 0 = F w a ∩ F w b := by
  classical
  ext d
  simp only [FreeRays, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter]
  constructor
  · intro hd
    exact ⟨by simpa [localTriple] using hd 1 (by decide),
      by simpa [localTriple] using hd 2 (by decide)⟩
  · rintro ⟨ha, hb⟩ q hq
    fin_cases q
    · exact False.elim (hq rfl)
    · simpa [localTriple] using ha
    · simpa [localTriple] using hb

theorem LocalWedge.unique_free_ray {a b w : Plate} {first free : Dir}
    (H : LocalWedge a b w first free) :
    FreeRays (localTriple a b w) 0 = {free} := by
  rw [localTriple_freeRays, H.mask]

theorem LocalWedge.hand_rule {a b w : Plate} {first free : Dir}
    (H : LocalWedge a b w first free) : HandRule (localTriple a b w) 0 := by
  refine ⟨free, ?_⟩
  intro q hq
  fin_cases q
  · exact False.elim (hq rfl)
  · simpa [localTriple] using H.frontA
  · simpa [localTriple] using H.frontB

theorem faceContact_touching {p q : Plate} (H : FaceContact p q) : Touching p q := by
  obtain ⟨a, f, hf⟩ := H
  refine ⟨f.box.lo, ?_⟩
  exact hf (fun i => ⟨le_rfl, f.box.ordered i⟩)

theorem LocalWedge.contacts_exactly_hosts {a b w : Plate} {first free : Dir}
    (H : LocalWedge a b w first free) (q : Fin 3) (hq : q ≠ 0) :
    Touching (localTriple a b w 0) (localTriple a b w q) ↔ q = 1 ∨ q = 2 := by
  fin_cases q
  · exact False.elim (hq rfl)
  · constructor
    · intro _
      exact Or.inl rfl
    · intro _
      simpa [localTriple] using faceContact_touching H.faceA
  · constructor
    · intro _
      exact Or.inr rfl
    · intro _
      simpa [localTriple] using faceContact_touching H.faceB

def OpenSolid (bs : List Box) : Set Point :=
  {x | ∃ b ∈ bs, x ∈ b.openSet}

theorem box_closed_pi (b : Box) :
    b.closed = Set.pi Set.univ (fun i => Set.Icc (b.lo i) (b.hi i)) := by
  ext x
  simp only [Box.closed, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Icc]

theorem box_open_pi (b : Box) :
    b.openSet = Set.pi Set.univ (fun i => Set.Ioo (b.lo i) (b.hi i)) := by
  ext x
  simp only [Box.openSet, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Ioo]

theorem box_interior_open (b : Box) : interior b.closed = b.openSet := by
  rw [box_closed_pi, interior_pi_set Set.finite_univ, box_open_pi]
  simp only [interior_Icc]

theorem box_closure_open (b : Box) (hb : ∀ i, b.lo i < b.hi i) :
    closure b.openSet = b.closed := by
  rw [box_open_pi, closure_pi_set, box_closed_pi]
  congr 1
  funext i
  exact closure_Ioo (hb i).ne

theorem openSolid_cons (b : Box) (bs : List Box) :
    OpenSolid (b :: bs) = b.openSet ∪ OpenSolid bs := by
  ext x
  simp [OpenSolid, or_and_right, exists_or]

theorem solid_cons (b : Box) (bs : List Box) :
    Solid (b :: bs) = b.closed ∪ Solid bs := by
  ext x
  simp [Solid, or_and_right, exists_or]

theorem openSolid_isOpen (bs : List Box) : IsOpen (OpenSolid bs) := by
  induction bs with
  | nil => simpa [OpenSolid] using (isOpen_empty : IsOpen (∅ : Set Point))
  | cons b bs ih =>
    rw [openSolid_cons]
    have hb : IsOpen b.openSet := by rw [← box_interior_open]; exact isOpen_interior
    exact hb.union ih

theorem closure_openSolid (bs : List Box)
    (hbs : ∀ b ∈ bs, ∀ i, b.lo i < b.hi i) :
    closure (OpenSolid bs) = Solid bs := by
  induction bs with
  | nil => simp [OpenSolid, Solid]
  | cons b bs ih =>
    rw [openSolid_cons, solid_cons, closure_union,
      box_closure_open b (hbs b (by simp))]
    rw [ih (fun c hc => hbs c (List.mem_cons_of_mem b hc))]

theorem plate_boxes_positive (p : Plate) (b : Box) (hb : b ∈ p.boxes) :
    ∀ i, b.lo i < b.hi i := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  intro i
  dsimp [Rect.extrude]
  split_ifs
  · linarith [p.thickness_pos]
  · exact r.positive 0
  · exact r.positive 1

theorem closure_plate_openSolid (p : Plate) :
    closure (OpenSolid p.boxes) = p.solid :=
  closure_openSolid p.boxes (plate_boxes_positive p)

theorem collision_zero_openSolid (p q : Plate) :
    Collision p q 0 ↔ (OpenSolid p.boxes ∩ OpenSolid q.boxes).Nonempty := by
  constructor
  · rintro ⟨b, hb, c, hc, x, hx, hy⟩
    exact ⟨x, ⟨b, hb, by simpa using hx⟩, ⟨c, hc, hy⟩⟩
  · rintro ⟨x, ⟨b, hb, hx⟩, ⟨c, hc, hy⟩⟩
    exact ⟨b, hb, c, hc, x, by simpa using hx, hy⟩

theorem collision_zero_iff_interiors_overlap (p q : Plate) :
    Collision p q 0 ↔ (interior p.solid ∩ interior q.solid).Nonempty := by
  have hpOpen := openSolid_isOpen p.boxes
  have hqOpen := openSolid_isOpen q.boxes
  have hpSub : OpenSolid p.boxes ⊆ p.solid := by
    rw [← closure_plate_openSolid p]
    exact subset_closure
  have hqSub : OpenSolid q.boxes ⊆ q.solid := by
    rw [← closure_plate_openSolid q]
    exact subset_closure
  constructor
  · intro hc
    obtain ⟨x, hx, hy⟩ := (collision_zero_openSolid p q).mp hc
    exact ⟨x, interior_maximal hpSub hpOpen hx, interior_maximal hqSub hqOpen hy⟩
  · rintro ⟨x, hx, hy⟩
    by_contra hc
    have hv : OpenSolid q.boxes ⊆ (OpenSolid p.boxes)ᶜ := by
      intro y hy' hx'
      exact hc ((collision_zero_openSolid p q).mpr ⟨y, hx', hy'⟩)
    have hcv : closure (OpenSolid q.boxes) ⊆ (OpenSolid p.boxes)ᶜ :=
      closure_minimal hv hpOpen.isClosed_compl
    have hu : OpenSolid p.boxes ⊆ (interior (closure (OpenSolid q.boxes)))ᶜ := by
      intro y hy' hz
      exact hcv (interior_subset hz) hy'
    have hcu : closure (OpenSolid p.boxes) ⊆
        (interior (closure (OpenSolid q.boxes)))ᶜ :=
      closure_minimal hu isOpen_interior.isClosed_compl
    rw [closure_plate_openSolid p, closure_plate_openSolid q] at hcu
    exact hcu (interior_subset hx) hy

theorem LocalJoint.interiors_disjoint {p q : Plate} {e : Dir}
    (H : LocalJoint p q e) : Disjoint (interior p.solid) (interior q.solid) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact H.disjoint ((collision_zero_iff_interiors_overlap p q).mpr ⟨x, hx, hy⟩)

#print axioms collision_zero_iff_interiors_overlap
#print axioms LocalJoint.interiors_disjoint
#print axioms LocalWedge.unique_free_ray

end Gadgets
end Conj1

