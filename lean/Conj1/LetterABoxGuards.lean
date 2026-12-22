import Conj1.LetterAGuards

/-! Small coordinate boxes around an entire contact segment, including its
endpoints. These guards have compact closures and explicit metric control. -/
noncomputable section
namespace Conj1.LetterA
namespace BoxGuard

def closed (b : Box) (ε : ℝ) : Set Point :=
  {p | ∀ a, b.lo a - ε ≤ p a ∧ p a ≤ b.hi a + ε}
def opened (b : Box) (ε : ℝ) : Set Point :=
  {p | ∀ a, b.lo a - ε < p a ∧ p a < b.hi a + ε}

theorem compact (b : Box) (ε : ℝ) : IsCompact (closed b ε) := by
  have he : closed b ε = Set.Icc (fun a => b.lo a - ε) (fun a => b.hi a + ε) := by
    ext p
    exact forall_and
  rw [he]
  exact isCompact_Icc

theorem isOpen (b : Box) (ε : ℝ) : IsOpen (opened b ε) := by
  have he : opened b ε = ⋂ a, {p : Point | b.lo a - ε < p a ∧ p a < b.hi a + ε} := by
    ext p
    simp [opened]
  rw [he]
  apply isOpen_iInter_of_finite
  intro a
  exact (isOpen_lt continuous_const (continuous_apply a)).inter
    (isOpen_lt (continuous_apply a) continuous_const)

theorem closure_subset (b : Box) (ε : ℝ) : closure (opened b ε) ⊆ closed b ε :=
  closure_minimal (fun _ hp a => ⟨(hp a).1.le, (hp a).2.le⟩) (compact b ε).isClosed

theorem closure_compact (b : Box) (ε : ℝ) : IsCompact (closure (opened b ε)) :=
  (compact b ε).of_isClosed_subset isClosed_closure (closure_subset b ε)

theorem nested (b : Box) {ε δ : ℝ} (h : ε < δ) :
    closure (opened b ε) ⊆ opened b δ := by
  intro p hp a
  have hm := closure_subset b ε hp a
  constructor <;> linarith [hm.1, hm.2]

theorem contains (b : Box) {ε : ℝ} (hε : 0 < ε) : b.closed ⊆ opened b ε := by
  intro p hp a
  constructor <;> linarith [(hp a).1, (hp a).2]

def clamp (b : Box) (p : Point) : Point := fun a => max (b.lo a) (min (b.hi a) (p a))

theorem clamp_mem (b : Box) (p : Point) : clamp b p ∈ b.closed := by
  intro a
  exact ⟨le_max_left _ _, max_le (b.ordered a) (min_le_left _ _)⟩

theorem closed_near (b : Box) {ε : ℝ} (hε : 0 ≤ ε) : closed b ε ⊆ nearSet ε b.closed := by
  intro p hp
  refine ⟨clamp b p, clamp_mem b p, (dist_pi_le_iff hε).mpr ?_⟩
  intro a
  rw [Real.dist_eq, abs_le]
  dsimp [clamp]
  have hlo := (hp a).1
  have hhi := (hp a).2
  have hmax : max (b.lo a) (min (b.hi a) (p a)) ≤ p a + ε := by
    apply max_le
    · linarith
    · exact (min_le_right _ _).trans (by linarith)
  have hmin : p a - ε ≤ max (b.lo a) (min (b.hi a) (p a)) := by
    apply le_trans _ (le_max_right _ _)
    apply le_min <;> linarith
  constructor <;> linarith

theorem small_inside (b : Box) {U : Set Point} (hU : IsOpen U) (hbU : b.closed ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ closed b ε ⊆ U := by
  have hb : IsCompact b.closed := by
    have he : b.closed = Set.Icc b.lo b.hi := by ext p; exact forall_and
    rw [he]
    exact isCompact_Icc
  obtain ⟨δ, hδ, hguard⟩ := compact_guard_margin hb hU hbU
  refine ⟨δ / 2, by positivity, ?_⟩
  intro p hp
  obtain ⟨q, hq, hd⟩ := closed_near b (by positivity : 0 ≤ δ / 2) hp
  exact hguard q hq p (hd.trans_lt (by linarith))

theorem closed_mono (b : Box) {ε δ : ℝ} (h : ε ≤ δ) : closed b ε ⊆ closed b δ := by
  intro p hp a
  constructor <;> linarith [(hp a).1, (hp a).2]

theorem finite_disjoint {I : Type*} [Fintype I] (b : I → Box)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).closed (b j).closed) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, i ≠ j → Disjoint (closed (b i) ε) (closed (b j) ε) := by
  classical
  let E := {ij : I × I // ij.1 ≠ ij.2}
  have hc (i : I) : IsCompact (b i).closed := by
    have he : (b i).closed = Set.Icc (b i).lo (b i).hi := by ext p; exact forall_and
    rw [he]
    exact isCompact_Icc
  have hex (e : E) := compact_closed_clearance (hc e.val.1) (hc e.val.2).isClosed
    (hd e.val.1 e.val.2 e.property)
  choose d hdpos hgap using hex
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hdpos
  refine ⟨δ / 3, by positivity, ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  obtain ⟨p, hp, hxp⟩ := closed_near (b i) (by positivity : 0 ≤ δ / 3) hxi
  obtain ⟨q, hq, hxq⟩ := closed_near (b j) (by positivity : 0 ≤ δ / 3) hxj
  have hg := (hmin ⟨(i, j), hij⟩).trans (hgap ⟨(i, j), hij⟩ p hp q hq)
  have ht := dist_triangle p x q
  rw [dist_comm p x] at ht
  linarith

theorem finite_inside_disjoint {I : Type*} [Fintype I] (b : I → Box)
    (hd : ∀ i j, i ≠ j → Disjoint (b i).closed (b j).closed)
    (U : I → Set Point) (hU : ∀ i, IsOpen (U i)) (hinside : ∀ i, (b i).closed ⊆ U i) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ i, closed (b i) ε ⊆ U i) ∧
      (∀ i j, i ≠ j → Disjoint (closed (b i) ε) (closed (b j) ε)) := by
  obtain ⟨δ, hδ, hsep⟩ := finite_disjoint b hd
  have hx i := small_inside (b i) (hU i) (hinside i)
  choose d hdpos hsub using hx
  obtain ⟨η, hη, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hdpos
  refine ⟨min δ η, lt_min hδ hη, ?_, ?_⟩
  · intro i
    exact (closed_mono (b i) ((min_le_right _ _).trans (hmin i))).trans (hsub i)
  · intro i j hij
    exact (hsep i j hij).mono (closed_mono (b i) (min_le_left _ _))
      (closed_mono (b j) (min_le_left _ _))
#print axioms finite_inside_disjoint
#print axioms closed_near
#print axioms small_inside
#print axioms closure_compact
end BoxGuard
end Conj1.LetterA
end


