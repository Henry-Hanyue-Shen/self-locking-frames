import Mathlib
import Conj1.GadgetsCore

/- -/

set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Conj1
namespace Gadgets

def rawBrick (o : Point) (xl xu yl yu zl zu : ℝ)
    (hx : xl ≤ xu) (hy : yl ≤ yu) (hz : zl ≤ zu) : Box where
  lo := o + xyz xl yl zl
  hi := o + xyz xu yu zu
  ordered := by
    intro a
    cases a <;> simp only [Pi.add_apply, xyz] <;> linarith

structure WindowCore (bs cs : List Box) (e : Dir) (h : ℝ) : Prop where
  safe : ∀ t : ℝ, 0 ≤ t → t ≤ h → ¬ Hits bs cs (e.displacement t)
  blocked : ∀ d : Dir, d ≠ e → ∀ t : ℝ, 0 < t → t < h →
    Hits bs cs (d.displacement t)

theorem WindowCore.initial {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : WindowCore bs cs e h) (hh : 0 ≤ h) : ¬ Hits bs cs 0 := by
  simpa using H.safe 0 le_rfl hh

theorem WindowCore.exact_mask {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : WindowCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : p.boxes = bs) (hq : q.boxes = cs) : F p q = {e} := by
  apply F_singleton_of_window p q e h hh
  · intro t ht hth
    change ¬ Hits p.boxes q.boxes (e.displacement t)
    rw [hp, hq]
    exact H.safe t ht.le hth.le
  · intro d hd t ht hth
    change Hits p.boxes q.boxes (d.displacement t)
    rw [hp, hq]
    exact H.blocked d hd t ht hth

structure OneBlockedWindow (bs cs : List Box) (bad : Dir) (h : ℝ) : Prop where
  safe : ∀ d : Dir, d ≠ bad → ∀ t : ℝ, 0 ≤ t → t ≤ h →
    ¬ Hits bs cs (d.displacement t)
  blocked : ∀ t : ℝ, 0 < t → t < h → Hits bs cs (bad.displacement t)

theorem OneBlockedWindow.exact_mask {bs cs : List Box} {bad : Dir} {h : ℝ}
    (H : OneBlockedWindow bs cs bad h) (hh : 0 < h) (p q : Plate)
    (hp : p.boxes = bs) (hq : q.boxes = cs) :
    F p q = Finset.univ.erase bad := by
  classical
  ext d
  simp only [mem_F, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨η, hη, hf⟩ rfl
    let t := min η h / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htη : t < η := by dsimp [t]; have := min_le_left η h; linarith
    have hth : t < h := by dsimp [t]; have := min_le_right η h; linarith
    apply hf t ht htη
    change Hits p.boxes q.boxes (d.displacement t)
    rw [hp, hq]
    exact H.blocked t ht hth
  · intro hd
    refine ⟨h, hh, ?_⟩
    intro t ht hth
    change ¬ Hits p.boxes q.boxes (d.displacement t)
    rw [hp, hq]
    exact H.safe d hd t ht.le hth.le

theorem box_ext {b c : Box} (hlo : b.lo = c.lo) (hhi : b.hi = c.hi) : b = c := by
  cases b
  cases c
  cases hlo
  cases hhi
  rfl

def BoxEncloses (outer inner : Box) : Prop :=
  ∀ i, outer.lo i ≤ inner.lo i ∧ inner.hi i ≤ outer.hi i

def BoxesCovered (core full : List Box) : Prop :=
  ∀ b ∈ core, ∃ c ∈ full, BoxEncloses c b

theorem BoxEncloses.closed_subset {b c : Box} (H : BoxEncloses c b) :
    b.closed ⊆ c.closed := by
  intro x hx i
  exact ⟨le_trans (H i).1 (hx i).1, le_trans (hx i).2 (H i).2⟩

theorem hits_covered {bs cs bs' cs' : List Box} {u : Point}
    (hp : BoxesCovered bs bs') (hq : BoxesCovered cs cs') :
    Hits bs cs u → Hits bs' cs' u := by
  rintro ⟨b, hb, c, hc, x, hx, hy⟩
  obtain ⟨b', hb', hbb'⟩ := hp b hb
  obtain ⟨c', hc', hcc'⟩ := hq c hc
  refine ⟨b', hb', c', hc', x, ?_, ?_⟩
  · intro i
    have hi := hx i
    have hbnd := hbb' i
    change b.lo i + u i < x i ∧ x i < b.hi i + u i at hi
    change b'.lo i + u i < x i ∧ x i < b'.hi i + u i
    constructor <;> linarith
  · intro i
    exact ⟨lt_of_le_of_lt (hcc' i).1 (hy i).1,
      lt_of_lt_of_le (hy i).2 (hcc' i).2⟩

theorem solid_covered {bs cs : List Box} (H : BoxesCovered bs cs) :
    Solid bs ⊆ Solid cs := by
  rintro x ⟨b, hb, hx⟩
  obtain ⟨c, hc, hcb⟩ := H b hb
  exact ⟨c, hc, hcb.closed_subset hx⟩

theorem RayCore.full_mask_covered {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : RayCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : BoxesCovered bs p.boxes) (hq : BoxesCovered cs q.boxes)
    (hsafe : ∀ t, 0 < t → t < h → ¬ Collision p q (e.displacement t)) :
    F p q = {e} := by
  apply F_singleton_of_window p q e h hh hsafe
  intro d hd t ht hth
  exact hits_covered hp hq (H.blocked d hd t ht hth)

theorem WindowCore.full_mask_covered {bs cs : List Box} {e : Dir} {h : ℝ}
    (H : WindowCore bs cs e h) (hh : 0 < h) (p q : Plate)
    (hp : BoxesCovered bs p.boxes) (hq : BoxesCovered cs q.boxes)
    (hsafe : ∀ t, 0 < t → t < h → ¬ Collision p q (e.displacement t)) :
    F p q = {e} := by
  apply F_singleton_of_window p q e h hh hsafe
  intro d hd t ht hth
  exact hits_covered hp hq (H.blocked d hd t ht hth)

theorem faceContact_of_box_subsets {p q : Plate} {b c : Box} (hb : b.closed ⊆ p.solid)
    (hc : c.closed ⊆ q.solid) (a : Axis) (heq : b.hi a = c.lo a)
    (hov : ∀ i, i ≠ a → max (b.lo i) (c.lo i) < min (b.hi i) (c.hi i)) :
    FaceContact p q := by
  let f : FacePatch a := {
    box := {
      lo := fun i => if i = a then b.hi a else max (b.lo i) (c.lo i)
      hi := fun i => if i = a then b.hi a else min (b.hi i) (c.hi i)
      ordered := by
        intro i
        split_ifs with hi
        · exact le_rfl
        · exact (hov i hi).le }
    flat := by simp
    positive := by intro i hi; simpa [hi] using hov i hi }
  refine ⟨a, f, ?_⟩
  intro x hx
  have hx' : ∀ i, (if i = a then b.hi a else max (b.lo i) (c.lo i)) ≤ x i ∧
      x i ≤ (if i = a then b.hi a else min (b.hi i) (c.hi i)) := hx
  constructor
  · apply hb
    intro i
    by_cases hi : i = a
    · subst i
      have hi := hx' a
      simp only [ite_true] at hi
      exact ⟨le_trans (b.ordered a) hi.1, hi.2⟩
    · have hh := hx' i
      simp only [if_neg hi] at hh
      exact ⟨le_trans (le_max_left _ _) hh.1, le_trans hh.2 (min_le_left _ _)⟩
  · apply hc
    intro i
    by_cases hi : i = a
    · subst i
      have hi := hx' a
      simp only [ite_true, heq] at hi
      exact ⟨hi.1, le_trans hi.2 (c.ordered a)⟩
    · have hh := hx' i
      simp only [if_neg hi] at hh
      exact ⟨le_trans (le_max_right _ _) hh.1, le_trans hh.2 (min_le_right _ _)⟩

def BoxSeparated (b c : Box) (u : Point) : Prop :=
  ∃ i, b.hi i + u i ≤ c.lo i ∨ c.hi i ≤ b.lo i + u i

theorem not_hits_of_boxSeparated {bs cs : List Box} {u : Point}
    (H : ∀ b ∈ bs, ∀ c ∈ cs, BoxSeparated b c u) : ¬ Hits bs cs u := by
  rintro ⟨b, hb, c, hc, x, hx, hy⟩
  obtain ⟨i, hi⟩ := H b hb c hc
  have hxi := hx i
  have hyi := hy i
  change b.lo i + u i < x i ∧ x i < b.hi i + u i at hxi
  rcases hi with hi | hi
  · linarith only [hxi.2, hyi.1, hi]
  · linarith only [hxi.1, hyi.2, hi]

#print axioms faceContact_of_box_subsets
#print axioms not_hits_of_boxSeparated

end Gadgets
end Conj1

