import Conj1.LetterAObstacleCollars

/- -/
noncomputable section
namespace Conj1.LetterA

namespace Assignment

variable {E K L : Type*}

def lookup (f : E → K) (k : K) : Option E := by
  classical
  exact if h : ∃ e, f e = k then some (Classical.choose h) else none

theorem lookup_eq_some_iff (f : E → K) (hf : Function.Injective f) (k : K) (e : E) :
    lookup f k = some e ↔ f e = k := by
  classical
  by_cases h : ∃ v, f v = k
  · have hc : f (Classical.choose h) = k := Classical.choose_spec h
    simp only [lookup, dif_pos h, Option.some.injEq]
    constructor
    · intro he; exact he ▸ hc
    · intro he; exact hf (hc.trans he.symm)
  · simp only [lookup, dif_neg h, reduceCtorEq, false_iff]
    exact fun he => h ⟨e, he⟩

theorem lookup_at (f : E → K) (hf : Function.Injective f) (e : E) :
    lookup f (f e) = some e := (lookup_eq_some_iff f hf _ _).mpr rfl

def owner (f : E → K) (label : E → L) (k : K) : Option L :=
  (lookup f k).map label

theorem owner_at (f : E → K) (hf : Function.Injective f) (label : E → L) (e : E) :
    owner f label (f e) = some (label e) := by rw [owner, lookup_at f hf]; rfl

theorem owner_eq_some_iff (f : E → K) (hf : Function.Injective f)
    (label : E → L) (k : K) (a : L) :
    owner f label k = some a ↔ ∃ e, f e = k ∧ label e = a := by
  classical
  unfold owner
  cases he : lookup f k with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    rintro ⟨e, hek, _⟩
    have hh := (lookup_eq_some_iff f hf k e).mpr hek
    rw [he] at hh
    cases hh
  | some e =>
    have hek := (lookup_eq_some_iff f hf k e).mp he
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · intro h; exact ⟨e, hek, h⟩
    · rintro ⟨v, hvk, hva⟩
      have hv : v = e := hf (hvk.trans hek.symm)
      exact hv ▸ hva

def dependentFill (f : E → K) {B : K → Sort*}
    (base : ∀ k, B k) (value : ∀ e, B (f e)) (k : K) : B k := by
  classical
  exact if h : ∃ e, f e = k then
    (Classical.choose_spec h) ▸ value (Classical.choose h) else base k

theorem dependentFill_at (f : E → K) (hf : Function.Injective f) {B : K → Sort*}
    (base : ∀ k, B k) (value : ∀ e, B (f e)) (e : E) :
    dependentFill f base value (f e) = value e := by
  classical
  have h : ∃ v, f v = f e := ⟨e, rfl⟩
  have hc : Classical.choose h = e := hf (Classical.choose_spec h)
  unfold dependentFill
  rw [dif_pos h]
  have transport {a b : E} (hab : a = b) :
      (congrArg f hab) ▸ value a = value b := by
    cases hab
    rfl
  exact transport hc

end Assignment

/- -/
def Forest.ObstacleInterval.defaultContact (I : Forest.ObstacleInterval) :
    Forest.ContactInterval I where
  lo := (3 * I.lo + I.hi) / 4
  hi := (I.lo + 3 * I.hi) / 4
  left_margin := by linarith [I.positive]
  positive := by linarith [I.positive]
  right_margin := by linarith [I.positive]

#print axioms Assignment.owner_eq_some_iff
#print axioms Assignment.dependentFill_at
end Conj1.LetterA
end

