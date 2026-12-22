import Conj1.LetterAThickening
import Conj1.LetterATerminals

/-! Ordered-edge local data can be supplied once; reversing an edge preserves
the same geometric guard and swaps the two contact solids. -/
noncomputable section
namespace Conj1.LetterA

structure OrderedProtectedTrimming {V : Type*} {G : SimpleGraph V}
    {χ : V → Axis} {s : V → ℝ} (r : ZeroRepresentation G χ s) where
  limit : ℝ
  limit_pos : 0 < limit
  trimmed : (h : ℝ) → 0 < h → V → Profile
  simple : ∀ h hh, h < limit → ∀ v, IsSimpleProfile (trimmed h hh v)
  deletes : ∀ h hh, h < limit → ∀ v, (trimmed h hh v).carrier ⊆ (r.profile v).carrier
  inner : OrderedEdge G χ → Set Point
  outer : OrderedEdge G χ → Set Point
  inner_open : ∀ e, IsOpen (inner e)
  outer_open : ∀ e, IsOpen (outer e)
  inner_compact : ∀ e, IsCompact (closure (inner e))
  nested : ∀ e, closure (inner e) ⊆ outer e
  covers_contact : ∀ e,
    polygonSet (χ e.val.1) (s e.val.1) (r.profile e.val.1) ∩
      polygonSet (χ e.val.2) (s e.val.2) (r.profile e.val.2) ⊆ inner e
  axis : OrderedEdge G χ → Axis
  coordinate : OrderedEdge G χ → ℝ → ℝ
  local_flat : ∀ h hh, h < limit → ∀ e x, x ∈ outer e →
    x ∈ (profilePlate χ s (trimmed h hh) h hh e.val.1).solid →
    x ∈ (profilePlate χ s (trimmed h hh) h hh e.val.2).solid →
      x (axis e) = coordinate e h
  local_face : ∀ h hh, h < limit → ∀ e : OrderedEdge G χ,
    FaceContact (profilePlate χ s (trimmed h hh) h hh e.val.1)
      (profilePlate χ s (trimmed h hh) h hh e.val.2)

namespace OrderedProtectedTrimming
variable {V : Type*} {G : SimpleGraph V} {χ : V → Axis} {s : V → ℝ}
  {r : ZeroRepresentation G χ s}

def orderDirected (hχ : ProperColouring G χ) (e : DirectedEdge G) : OrderedEdge G χ := by
  classical
  exact if h : colourIndex (χ e.val.1) < colourIndex (χ e.val.2) then ⟨e.val, e.property, h⟩
    else ⟨(e.val.2, e.val.1), e.property.symm,
      lt_of_le_of_ne (le_of_not_gt h)
        (fun he => hχ e.val.1 e.val.2 e.property (colourIndex_injective he.symm))⟩

def toProtected (T : OrderedProtectedTrimming r) (hχ : ProperColouring G χ) :
    ProtectedTrimming r where
  limit := T.limit
  limit_pos := T.limit_pos
  trimmed := T.trimmed
  simple := T.simple
  deletes := T.deletes
  inner e := T.inner (orderDirected hχ e)
  outer e := T.outer (orderDirected hχ e)
  inner_open e := T.inner_open _
  outer_open e := T.outer_open _
  inner_compact e := T.inner_compact _
  nested e := T.nested _
  covers_contact e := by
    have hh := T.covers_contact (orderDirected hχ e)
    by_cases h : colourIndex (χ e.val.1) < colourIndex (χ e.val.2)
    · simpa only [orderDirected, dif_pos h] using hh
    · simpa only [orderDirected, dif_neg h, Set.inter_comm] using hh
  axis e := T.axis (orderDirected hχ e)
  coordinate e := T.coordinate (orderDirected hχ e)
  local_flat h hh hl e x hx hp hq := by
    by_cases he : colourIndex (χ e.val.1) < colourIndex (χ e.val.2)
    · exact T.local_flat h hh hl (orderDirected hχ e) x hx
        (by simpa only [orderDirected, dif_pos he] using hp)
        (by simpa only [orderDirected, dif_pos he] using hq)
    · exact T.local_flat h hh hl (orderDirected hχ e) x hx
        (by simpa only [orderDirected, dif_neg he] using hq)
        (by simpa only [orderDirected, dif_neg he] using hp)
  local_face h hh hl e := by
    have hf := T.local_face h hh hl (orderDirected hχ e)
    by_cases he : colourIndex (χ e.val.1) < colourIndex (χ e.val.2)
    · simpa only [orderDirected, dif_pos he] using hf
    · apply faceContact_symm.mpr
      simpa only [orderDirected, dif_neg he] using hf

theorem realize [Fintype V] (T : OrderedProtectedTrimming r) (hχ : ProperColouring G χ) :
    Nonempty (ThickRepresentation G χ s) := (T.toProtected hχ).realize

#print axioms toProtected
#print axioms realize
end OrderedProtectedTrimming
end Conj1.LetterA
end
