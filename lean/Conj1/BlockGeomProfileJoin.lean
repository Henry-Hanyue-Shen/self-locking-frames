import Mathlib
import Conj1.Model
import Conj1.GlueGeomProfiles

/-!
# Exact finite-list profiles with positive-length seam attachments

The auxiliary rectangle used across a shared edge is contained in the original
two rectangles. It is a proof device only: every public profile constructor
retains the original rectangle list, with no additional material.
-/

namespace Conj1
namespace BlockGeom

theorem rect_mem_interior (r : Rect) (x : PlanePoint) :
    x ∈ interior r.closed ↔ ∀ j, r.lo j < x j ∧ x j < r.hi j := by
  rw [GlueGeom.rect_interior_eq_pi]
  change (∀ j ∈ (Set.univ : Set (Fin 2)), r.lo j < x j ∧ x j < r.hi j) ↔ _
  constructor
  · intro h j
    exact h j (Set.mem_univ j)
  · intro h j _
    exact h j

theorem rect_interior_nonempty (r : Rect) : (interior r.closed).Nonempty := by
  refine ⟨fun j => (r.lo j + r.hi j) / 2, (rect_mem_interior r _).mpr ?_⟩
  intro j
  have := r.positive j
  constructor <;> dsimp <;> linarith

theorem rect_regular (r : Rect) : closure (interior r.closed) = r.closed := by
  have h := (GlueGeom.rectangleProfile r).regular
  change closure (interior (GlueGeom.rectangleProfile r).carrier) =
    (GlueGeom.rectangleProfile r).carrier at h
  simpa only [GlueGeom.rectangleProfile_carrier] using h

theorem rect_connected_interior (r : Rect) : IsConnected (interior r.closed) := by
  have h := (GlueGeom.rectangleProfile r).connected_interior
  change IsConnected (interior (GlueGeom.rectangleProfile r).carrier) at h
  simpa only [GlueGeom.rectangleProfile_carrier] using h

/-- Strict overlap in both coordinates; positive-area overlap, not point contact. -/
def RectOverlap (r s : Rect) : Prop :=
  ∀ j, max (r.lo j) (s.lo j) < min (r.hi j) (s.hi j)

theorem rectOverlap_iff (r s : Rect) :
    RectOverlap r s ↔ ∀ j, r.lo j < s.hi j ∧ s.lo j < r.hi j := by
  constructor
  · intro h j
    exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) (h j)) (min_le_right _ _),
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (h j)) (min_le_left _ _)⟩
  · intro h j
    exact max_lt_iff.mpr ⟨lt_min (r.positive j) (h j).1,
      lt_min (h j).2 (s.positive j)⟩

theorem rectOverlap_interior {r s : Rect} (h : RectOverlap r s) :
    (interior r.closed ∩ interior s.closed).Nonempty := by
  let x : PlanePoint := fun j =>
    (max (r.lo j) (s.lo j) + min (r.hi j) (s.hi j)) / 2
  have hx j : max (r.lo j) (s.lo j) < x j ∧
      x j < min (r.hi j) (s.hi j) := by
    dsimp [x]
    constructor <;> linarith [h j]
  refine ⟨x, (rect_mem_interior r x).mpr ?_, (rect_mem_interior s x).mpr ?_⟩
  · intro j
    exact ⟨lt_of_le_of_lt (le_max_left _ _) (hx j).1,
      lt_of_lt_of_le (hx j).2 (min_le_left _ _)⟩
  · intro j
    exact ⟨lt_of_le_of_lt (le_max_right _ _) (hx j).1,
      lt_of_lt_of_le (hx j).2 (min_le_right _ _)⟩

/-- r is on the negative side and s on the positive side of coordinate i.
Every other coordinate has a positive-length overlap. -/
structure RectSeam (r s : Rect) (i : Fin 2) : Prop where
  edge : r.hi i = s.lo i
  transverse : ∀ j, j ≠ i → max (r.lo j) (s.lo j) < min (r.hi j) (s.hi j)

/-- Explicit witness rectangle spanning the seam, without adding material. -/
noncomputable def seamRectangle {r s : Rect} {i : Fin 2} (h : RectSeam r s i) : Rect where
  lo j := if j = i then (r.lo i + r.hi i) / 2 else max (r.lo j) (s.lo j)
  hi j := if j = i then (s.lo i + s.hi i) / 2 else min (r.hi j) (s.hi j)
  positive j := by
    by_cases hj : j = i
    · subst j
      simp only [ite_true]
      linarith [r.positive i, s.positive i, h.edge]
    · simp only [if_neg hj]
      exact h.transverse j hj

theorem seamRectangle_subset {r s : Rect} {i : Fin 2} (h : RectSeam r s i) :
    (seamRectangle h).closed ⊆ r.closed ∪ s.closed := by
  intro x hx
  by_cases hxedge : x i ≤ r.hi i
  · left
    intro j
    have hj := hx j
    by_cases hji : j = i
    · subst j
      simp only [seamRectangle, ite_true] at hj
      exact ⟨by linarith [r.positive i], hxedge⟩
    · simp only [seamRectangle, if_neg hji] at hj
      exact ⟨le_trans (le_max_left _ _) hj.1, le_trans hj.2 (min_le_left _ _)⟩
  · right
    intro j
    have hj := hx j
    by_cases hji : j = i
    · subst j
      simp only [seamRectangle, ite_true] at hj
      exact ⟨by linarith [h.edge], by linarith [s.positive i]⟩
    · simp only [seamRectangle, if_neg hji] at hj
      exact ⟨le_trans (le_max_right _ _) hj.1, le_trans hj.2 (min_le_right _ _)⟩

theorem seamRectangle_left_overlap {r s : Rect} {i : Fin 2}
    (h : RectSeam r s i) : RectOverlap r (seamRectangle h) := by
  apply (rectOverlap_iff r (seamRectangle h)).mpr
  intro j
  by_cases hji : j = i
  · subst j
    simp only [seamRectangle, ite_true]
    constructor <;> linarith [r.positive i, s.positive i, h.edge]
  · have ht := h.transverse j hji
    have h₁ := lt_of_le_of_lt (le_max_left (r.lo j) (s.lo j)) ht
    have h₂ := lt_of_lt_of_le ht (min_le_left (r.hi j) (s.hi j))
    simp only [seamRectangle, if_neg hji]
    exact ⟨h₁, h₂⟩

theorem seamRectangle_right_overlap {r s : Rect} {i : Fin 2}
    (h : RectSeam r s i) : RectOverlap (seamRectangle h) s := by
  apply (rectOverlap_iff (seamRectangle h) s).mpr
  intro j
  by_cases hji : j = i
  · subst j
    simp only [seamRectangle, ite_true]
    constructor <;> linarith [r.positive i, s.positive i, h.edge]
  · have ht := h.transverse j hji
    have h₁ := lt_of_lt_of_le ht (min_le_right (r.hi j) (s.hi j))
    have h₂ := lt_of_le_of_lt (le_max_right (r.lo j) (s.lo j)) ht
    simp only [seamRectangle, if_neg hji]
    exact ⟨h₁, h₂⟩

/-- The bridge is absorbed into the ORIGINAL union after proving connectivity. -/
theorem rectSeam_connected_interior {r s : Rect} {i : Fin 2}
    (h : RectSeam r s i) : IsConnected (interior (r.closed ∪ s.closed)) := by
  let b := seamRectangle h
  have hrb : IsConnected (interior (r.closed ∪ b.closed)) :=
    GlueGeom.connected_interior_union (rect_regular r) (rect_regular b)
      (rect_connected_interior r) (rect_connected_interior b)
      (rectOverlap_interior (seamRectangle_left_overlap h))
  have hbs : (interior (r.closed ∪ b.closed) ∩ interior s.closed).Nonempty := by
    obtain ⟨x, hb, hs⟩ := rectOverlap_interior (seamRectangle_right_overlap h)
    exact ⟨x, interior_mono Set.subset_union_right hb, hs⟩
  have hall := GlueGeom.connected_interior_union
    (GlueGeom.regular_union (rect_regular r) (rect_regular b)) (rect_regular s)
    hrb (rect_connected_interior s) hbs
  have heq : (r.closed ∪ b.closed) ∪ s.closed = r.closed ∪ s.closed := by
    ext x
    constructor
    · rintro ((hr | hb) | hs)
      · exact Or.inl hr
      · exact seamRectangle_subset h hb
      · exact Or.inr hs
    · rintro (hr | hs)
      · exact Or.inl (Or.inl hr)
      · exact Or.inr hs
  rw [heq] at hall
  exact hall

/-- Every permitted connection is checked by coordinates; point-only contact
is deliberately excluded. Either orientation of a shared edge is allowed. -/
def RectJoin (r s : Rect) : Prop :=
  RectOverlap r s ∨ (∃ i, RectSeam r s i) ∨ (∃ i, RectSeam s r i)

theorem RectJoin.of_overlap {r s : Rect}
    (h : ∀ j, r.lo j < s.hi j ∧ s.lo j < r.hi j) : RectJoin r s :=
  Or.inl ((rectOverlap_iff r s).mpr h)

theorem rectJoin_connected_interior {r s : Rect} (h : RectJoin r s) :
    IsConnected (interior (r.closed ∪ s.closed)) := by
  rcases h with h | ⟨i, h⟩ | ⟨i, h⟩
  · exact GlueGeom.connected_interior_union (rect_regular r) (rect_regular s)
      (rect_connected_interior r) (rect_connected_interior s) (rectOverlap_interior h)
  · exact rectSeam_connected_interior h
  · simpa only [Set.union_comm] using rectSeam_connected_interior h

theorem profileSet_single (r : Rect) : profileSet [r] = r.closed := by
  ext x
  simp [profileSet]

theorem rect_subset_profile {rs : List Rect} {r : Rect} (hr : r ∈ rs) :
    r.closed ⊆ profileSet rs := by
  intro x hx
  exact ⟨r, hr, hx⟩

/- -/
def appendRectangle (p : Profile) (s : Rect)
    (hattach : ∃ r ∈ p.rectangles, RectJoin r s) : Profile where
  rectangles := p.rectangles ++ [s]
  connected_interior := by
    obtain ⟨r, hr, hrs⟩ := hattach
    have hrp : r.closed ⊆ p.carrier := rect_subset_profile hr
    have hoverlap : (interior p.carrier ∩ interior (r.closed ∪ s.closed)).Nonempty := by
      obtain ⟨x, hx⟩ := rect_interior_nonempty r
      exact ⟨x, interior_mono hrp hx, interior_mono Set.subset_union_left hx⟩
    have hc := GlueGeom.connected_interior_union p.regular
      (GlueGeom.regular_union (rect_regular r) (rect_regular s))
      p.connected_interior (rectJoin_connected_interior hrs) hoverlap
    change IsConnected (interior (p.carrier ∪ (r.closed ∪ s.closed))) at hc
    have heq : p.carrier ∪ (r.closed ∪ s.closed) = p.carrier ∪ s.closed := by
      ext x
      constructor
      · rintro (hp | hr | hs)
        · exact Or.inl hp
        · exact Or.inl (hrp hr)
        · exact Or.inr hs
      · rintro (hp | hs)
        · exact Or.inl hp
        · exact Or.inr (Or.inr hs)
    rw [heq] at hc
    rw [GlueGeom.profileSet_append, profileSet_single]
    exact hc
  regular := by
    rw [GlueGeom.profileSet_append, profileSet_single]
    exact GlueGeom.regular_union p.regular (rect_regular s)

@[simp] theorem appendRectangle_rectangles (p : Profile) (s : Rect)
    (hattach : ∃ r ∈ p.rectangles, RectJoin r s) :
    (appendRectangle p s hattach).rectangles = p.rectangles ++ [s] := rfl

/-- A finite construction order. Each new rectangle may attach to ANY earlier
rectangle, not merely to the immediately preceding rectangle. -/
inductive RectChain : List Rect → Prop
  | singleton (r : Rect) : RectChain [r]
  | append {rs : List Rect} (h : RectChain rs) (s : Rect)
      (hattach : ∃ r ∈ rs, RectJoin r s) : RectChain (rs ++ [s])

theorem RectChain.four (a b c d : Rect) (hab : RectJoin a b)
    (hc : ∃ r ∈ [a, b], RectJoin r c)
    (hd : ∃ r ∈ [a, b, c], RectJoin r d) : RectChain [a, b, c, d] := by
  have h₂ : RectChain [a, b] := by
    simpa using RectChain.append (RectChain.singleton a) b ⟨a, by simp, hab⟩
  have h₃ : RectChain [a, b, c] := by
    simpa using RectChain.append h₂ c hc
  simpa using RectChain.append h₃ d hd

/- -/
theorem RectChain.ofFn : ∀ {n : ℕ} (f : Fin n → Rect) (hn : 0 < n)
    (hattach : ∀ i, i.val ≠ 0 →
      ∃ j : Fin n, j.val < i.val ∧ RectJoin (f j) (f i)),
    RectChain (List.ofFn f) := by
  intro n
  induction n with
  | zero =>
    intro f hn hattach
    omega
  | succ n ih =>
    intro f hn hattach
    cases n with
    | zero =>
      simpa using RectChain.singleton (f 0)
    | succ m =>
      let g : Fin (m + 1) → Rect := fun i => f i.castSucc
      have hg : ∀ i : Fin (m + 1), i.val ≠ 0 →
          ∃ j : Fin (m + 1), j.val < i.val ∧ RectJoin (g j) (g i) := by
        intro i hi
        obtain ⟨j, hji, hjoin⟩ := hattach i.castSucc hi
        let k : Fin (m + 1) := ⟨j.val, lt_trans hji i.isLt⟩
        have hk : k.castSucc = j := Fin.ext rfl
        refine ⟨k, hji, ?_⟩
        simpa only [g, hk] using hjoin
      have hc : RectChain (List.ofFn g) := ih g (by omega) hg
      obtain ⟨j, hj, hjoin⟩ := hattach (Fin.last (m + 1)) (by simp)
      let k : Fin (m + 1) := ⟨j.val, by simpa using hj⟩
      have hk : k.castSucc = j := Fin.ext rfl
      have hmem : f j ∈ List.ofFn g := by
        apply List.mem_ofFn.mpr
        refine ⟨k, ?_⟩
        change f k.castSucc = f j
        rw [hk]
      rw [List.ofFn_succ_last]
      exact RectChain.append hc (f (Fin.last (m + 1))) ⟨f j, hmem, hjoin⟩

theorem RectChain.exists_profile {rs : List Rect} (h : RectChain rs) :
    ∃ p : Profile, p.rectangles = rs := by
  induction h with
  | singleton r => exact ⟨GlueGeom.rectangleProfile r, rfl⟩
  | @append rs h s hattach ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨appendRectangle p s (by simpa only [hp] using hattach), ?_⟩
    simp only [appendRectangle_rectangles, hp]

noncomputable def profileOfChain (rs : List Rect) (h : RectChain rs) : Profile :=
  Classical.choose h.exists_profile

@[simp] theorem profileOfChain_rectangles (rs : List Rect) (h : RectChain rs) :
    (profileOfChain rs h).rectangles = rs := Classical.choose_spec h.exists_profile

@[simp] theorem profileOfChain_carrier (rs : List Rect) (h : RectChain rs) :
    (profileOfChain rs h).carrier = profileSet rs := by
  unfold Profile.carrier
  rw [profileOfChain_rectangles]

/-- Exact-list version of attaching finitely many actual port profiles to an
actual common core. The order of profiles and their rectangle lists is kept. -/
theorem exists_profile_append_star (p : Profile) (ps : List Profile)
    (hattach : ∀ q ∈ ps, (interior p.carrier ∩ interior q.carrier).Nonempty) :
    ∃ u : Profile, u.rectangles = p.rectangles ++ ps.flatMap Profile.rectangles := by
  induction ps generalizing p with
  | nil => exact ⟨p, by simp⟩
  | cons q rest ih =>
    let pq := GlueGeom.mergeProfiles p q (hattach q (by simp))
    have hpq : p.carrier ⊆ pq.carrier := by
      change p.carrier ⊆ (GlueGeom.mergeProfiles p q (hattach q (by simp))).carrier
      rw [GlueGeom.mergeProfiles_carrier]
      exact Set.subset_union_left
    have hrest : ∀ r ∈ rest,
        (interior pq.carrier ∩ interior r.carrier).Nonempty := by
      intro r hr
      obtain ⟨x, hp, hx⟩ := hattach r (List.mem_cons_of_mem q hr)
      exact ⟨x, interior_mono hpq hp, hx⟩
    obtain ⟨u, hu⟩ := ih pq hrest
    refine ⟨u, ?_⟩
    rw [hu]
    change (p.rectangles ++ q.rectangles) ++ rest.flatMap Profile.rectangles =
      p.rectangles ++ (q :: rest).flatMap Profile.rectangles
    simp only [List.flatMap_cons, List.append_assoc]

noncomputable def mergeStarProfiles (p : Profile) (ps : List Profile)
    (hattach : ∀ q ∈ ps, (interior p.carrier ∩ interior q.carrier).Nonempty) : Profile :=
  Classical.choose (exists_profile_append_star p ps hattach)

@[simp] theorem mergeStarProfiles_rectangles (p : Profile) (ps : List Profile)
    (hattach : ∀ q ∈ ps, (interior p.carrier ∩ interior q.carrier).Nonempty) :
    (mergeStarProfiles p ps hattach).rectangles =
      p.rectangles ++ ps.flatMap Profile.rectangles :=
  Classical.choose_spec (exists_profile_append_star p ps hattach)

theorem profileSet_flatMap (ps : List Profile) :
    profileSet (ps.flatMap Profile.rectangles) = {x | ∃ p ∈ ps, x ∈ p.carrier} := by
  ext x
  change (∃ r ∈ ps.flatMap Profile.rectangles, x ∈ r.closed) ↔
    ∃ p ∈ ps, ∃ r ∈ p.rectangles, x ∈ r.closed
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨r, ⟨p, hp, hr⟩, hx⟩
    exact ⟨p, hp, r, hr, hx⟩
  · rintro ⟨p, hp, r, hr, hx⟩
    exact ⟨r, ⟨p, hp, hr⟩, hx⟩

@[simp] theorem mergeStarProfiles_carrier (p : Profile) (ps : List Profile)
    (hattach : ∀ q ∈ ps, (interior p.carrier ∩ interior q.carrier).Nonempty) :
    (mergeStarProfiles p ps hattach).carrier =
      p.carrier ∪ {x | ∃ q ∈ ps, x ∈ q.carrier} := by
  unfold Profile.carrier
  rw [mergeStarProfiles_rectangles, GlueGeom.profileSet_append, profileSet_flatMap]
  rfl

#print axioms rectSeam_connected_interior
#print axioms appendRectangle
#print axioms profileOfChain
#print axioms mergeStarProfiles

end BlockGeom
end Conj1
