import Conj1.LetterATraceTubes
import Conj1.LetterARectilinearCollar

noncomputable section

namespace Conj1.LetterA.Rectilinear

theorem segment_compact (x y : PlanePoint) : IsCompact (segment x y) := by
  have he : segment x y = Set.pi Set.univ (fun j => Set.Icc (min (x j) (y j))
      (max (x j) (y j))) := by
    ext p
    change (∀ j, min (x j) (y j) ≤ p j ∧ p j ≤ max (x j) (y j)) ↔
      ∀ j, j ∈ (Set.univ : Set (Fin 2)) → min (x j) (y j) ≤ p j ∧ p j ≤ max (x j) (y j)
    constructor
    · exact fun h j _ => h j
    · exact fun h j => h j (Set.mem_univ j)
  rw [he]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

def clamp (lo hi t : ℝ) : ℝ := if t < lo then lo else if hi < t then hi else t

theorem clamp_mem {lo hi t : ℝ} (h : lo ≤ hi) : lo ≤ clamp lo hi t ∧ clamp lo hi t ≤ hi := by
  unfold clamp
  split_ifs <;> constructor <;> linarith

theorem clamp_dist {lo hi t ε : ℝ} (h : lo ≤ hi) (hε : 0 ≤ ε)
    (ht : lo - ε ≤ t ∧ t ≤ hi + ε) : |clamp lo hi t - t| ≤ ε := by
  unfold clamp
  split_ifs with hlo hhi
  · rw [abs_of_nonneg (by linarith : 0 ≤ lo - t)]
    linarith [ht.1]
  · rw [abs_of_nonpos (by linarith : hi - t ≤ 0)]
    linarith [ht.2]
  · simpa using hε

def nearestPoint (x y p : PlanePoint) : PlanePoint :=
  fun j => clamp (min (x j) (y j)) (max (x j) (y j)) (p j)

theorem nearestPoint_mem (x y p : PlanePoint) : nearestPoint x y p ∈ segment x y :=
  fun _ => clamp_mem (min_le_max)

theorem tube_near_segment (x y : PlanePoint) (ε : ℝ) (hε : 0 < ε)
    {p : PlanePoint} (hp : p ∈ (Trace.tubeRect x y ε hε).closed) :
    ∃ q ∈ segment x y, dist q p ≤ ε := by
  refine ⟨nearestPoint x y p, nearestPoint_mem x y p, ?_⟩
  apply (dist_pi_le_iff hε.le).mpr
  intro j
  rw [Real.dist_eq]
  exact clamp_dist min_le_max hε.le (hp j)

theorem tube_contains_segment (x y : PlanePoint) (ε : ℝ) (hε : 0 < ε) :
    segment x y ⊆ (Trace.tubeRect x y ε hε).closed := by
  intro p hp j
  change min (x j) (y j) - ε ≤ p j ∧ p j ≤ max (x j) (y j) + ε
  constructor <;> linarith [(hp j).1, (hp j).2]

theorem tube_end_interior (x y : PlanePoint) (ε : ℝ) (hε : 0 < ε) :
    x ∈ interior (Trace.tubeRect x y ε hε).closed ∧
      y ∈ interior (Trace.tubeRect x y ε hε).closed := by
  rw [GlueGeom.rect_interior_eq_pi]
  constructor <;> intro j _
  all_goals
    change min (x j) (y j) - ε < _ ∧ _ < max (x j) (y j) + ε
    constructor <;> linarith [min_le_left (x j) (y j), min_le_right (x j) (y j),
      le_max_left (x j) (y j), le_max_right (x j) (y j)]

theorem disjoint_tubes_of_disjoint_segments {a b c d : PlanePoint}
    (hd : Disjoint (segment a b) (segment c d)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      Disjoint (Trace.tubeRect a b ε hε).closed (Trace.tubeRect c d ε hε).closed := by
  obtain ⟨r, hr, hg⟩ := Metric.exists_pos_forall_lt_edist (segment_compact a b)
    (segment_compact c d).isClosed hd
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(r : ℝ) / 3, by positivity, ?_⟩
  intro ε hε hbound
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨u, hu, hup⟩ := tube_near_segment a b ε hε hp
  obtain ⟨v, hv, hvp⟩ := tube_near_segment c d ε hε hq
  have hrlt := hg u hu v hv
  rw [edist_nndist, ENNReal.coe_lt_coe] at hrlt
  have hdist : (r : ℝ) < dist u v := by
    rw [← coe_nndist]
    exact_mod_cast hrlt
  have htri := dist_triangle u p v
  rw [dist_comm p v] at htri
  linarith

theorem tube_subset_open {U : Set PlanePoint} (hU : IsOpen U) {x y : PlanePoint}
    (hs : segment x y ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ δ →
      (Trace.tubeRect x y ε hε).closed ⊆ U := by
  have hd : Disjoint (segment x y) Uᶜ := Set.disjoint_left.mpr (fun _ hp hn => hn (hs hp))
  obtain ⟨r, hr, hg⟩ := Metric.exists_pos_forall_lt_edist (segment_compact x y)
    hU.isClosed_compl hd
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  refine ⟨(r : ℝ) / 2, by positivity, ?_⟩
  intro ε hε hbound p hp
  by_contra hn
  obtain ⟨q, hq, hqp⟩ := tube_near_segment x y ε hε hp
  have hrlt := hg q hq p hn
  rw [edist_nndist, ENNReal.coe_lt_coe] at hrlt
  have hdist : (r : ℝ) < dist q p := by
    rw [← coe_nndist]
    exact_mod_cast hrlt
  linarith

#print axioms disjoint_tubes_of_disjoint_segments
#print axioms tube_subset_open

end Conj1.LetterA.Rectilinear
