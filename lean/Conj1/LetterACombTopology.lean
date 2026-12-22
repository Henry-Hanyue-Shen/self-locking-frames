import Conj1.LetterAStripFamily
import Conj1.LetterACombSpineTopology
import Conj1.LetterACombZTopology
import Conj1.LetterACombXYThick

/-! Simple-disk topology of the actual zero/thick comb profiles.
All local collars and their avoidance conditions come from the coordinates. -/

namespace Conj1.LetterA.GraphCombData

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {color : V → Axis}
  {p : CombParameters} (D : GraphCombData G color p)

theorem profile_simple_of_separation (hsep : D.CapSupportSeparation) (u : V) :
    IsSimpleProfile (D.profile u) := by
  classical
  let I := {v : V // G.Adj u v}
  let t : I → Rect := fun v => D.tooth u v.val v.property
  let axis : I → Fin 2 := fun v => if color u = .z then D.zBand v.val else 1
  let is : List I := Finset.univ.toList
  have hspine (hz : color u ≠ .z) : color u = .x ∨ color u = .y := by
    cases hu : color u <;> simp_all
  have hoverlap : ∀ v, (interior (D.core u).closed ∩ interior (t v).closed).Nonempty := by
    intro v
    exact D.tooth_attached u v.val v.property
  have hinside : ∀ v, (D.core u).lo (axis v) < (t v).lo (axis v) ∧
      (t v).hi (axis v) < (D.core u).hi (axis v) := by
    intro v
    by_cases hz : color u = .z
    · simpa only [axis, if_pos hz] using D.z_tooth_band_inside u v.val hz v.property
    · simpa only [axis, if_neg hz] using
        D.spine_tooth_band_inside u v.val v.property (hspine hz)
  have hclear : ∀ v w : I, v ≠ w →
      Disjoint (Leaf.intervalReplace (D.core u) (axis v)
        ((t v).lo (axis v)) ((t v).hi (axis v)) ((t v).positive (axis v))).closed
        (t w).closed := by
    intro v w hvw
    have hvw' : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    by_cases hz : color u = .z
    · simpa only [axis, if_pos hz] using
        D.z_tooth_strip_disjoint hsep u v.val w.val hz v.property w.property hvw'
    · simpa only [axis, if_neg hz] using
        D.spine_minimal_strip_clear hsep u v.val w.val v.property w.property (hspine hz) hvw'
  have hteeth : ∀ v w : I, v ≠ w → Disjoint (t v).closed (t w).closed := by
    intro v w hvw
    have hvw' : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    by_cases hz : color u = .z
    · exact D.z_teeth_disjoint hsep u v.val w.val hz v.property w.property hvw'
    · exact D.spine_teeth_disjoint hsep u v.val w.val v.property w.property (hspine hz) hvw'
  apply Leaf.stripFamily_profile_simple (D.core u) t axis hoverlap hinside hclear hteeth
    is (Finset.nodup_toList _) (D.profile u)
  ext x
  rw [D.mem_profile_iff]
  constructor
  · rintro (hx | ⟨v, hv, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨⟨v, hv⟩, by simp [is], hx⟩
  · rintro (hx | ⟨v, _, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨v.val, v.property, hx⟩

theorem thickProfile_simple_of_separation (hsep : D.CapSupportSeparation) (u : V) :
    IsSimpleProfile (D.thickProfile u) := by
  classical
  let I := {v : V // G.Adj u v}
  let t : I → Rect := fun v => D.thickTooth u v.val v.property
  let axis : I → Fin 2 := fun v => if color u = .z then D.zBand v.val else 1
  let is : List I := Finset.univ.toList
  have hspine (hz : color u ≠ .z) : color u = .x ∨ color u = .y := by
    cases hu : color u <;> simp_all
  have hoverlap : ∀ v, (interior (D.core u).closed ∩ interior (t v).closed).Nonempty := by
    intro v
    exact D.thickTooth_attached u v.val v.property
  have hinside : ∀ v, (D.core u).lo (axis v) < (t v).lo (axis v) ∧
      (t v).hi (axis v) < (D.core u).hi (axis v) := by
    intro v
    by_cases hz : color u = .z
    · simpa only [axis, if_pos hz] using D.z_thickTooth_band_inside u v.val hz v.property
    · simpa only [axis, if_neg hz] using
        D.spine_thickTooth_band_inside u v.val v.property (hspine hz)
  have hclear : ∀ v w : I, v ≠ w →
      Disjoint (Leaf.intervalReplace (D.core u) (axis v)
        ((t v).lo (axis v)) ((t v).hi (axis v)) ((t v).positive (axis v))).closed
        (t w).closed := by
    intro v w hvw
    have hvw' : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    by_cases hz : color u = .z
    · simpa only [axis, if_pos hz] using
        D.z_thickTooth_strip_disjoint hsep u v.val w.val hz v.property w.property hvw'
    · simpa only [axis, if_neg hz] using
        D.spine_thick_minimal_strip_clear hsep u v.val w.val v.property w.property (hspine hz) hvw'
  have hteeth : ∀ v w : I, v ≠ w → Disjoint (t v).closed (t w).closed := by
    intro v w hvw
    have hvw' : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    by_cases hz : color u = .z
    · exact D.z_thickTeeth_disjoint hsep u v.val w.val hz v.property w.property hvw'
    · exact D.spine_thickTeeth_disjoint hsep u v.val w.val v.property w.property (hspine hz) hvw'
  apply Leaf.stripFamily_profile_simple (D.core u) t axis hoverlap hinside hclear hteeth
    is (Finset.nodup_toList _) (D.thickProfile u)
  ext x
  rw [D.mem_thickProfile_iff]
  constructor
  · rintro (hx | ⟨v, hv, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨⟨v, hv⟩, by simp [is], hx⟩
  · rintro (hx | ⟨v, _, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨v.val, v.property, hx⟩

#print axioms profile_simple_of_separation
#print axioms thickProfile_simple_of_separation

end Conj1.LetterA.GraphCombData
