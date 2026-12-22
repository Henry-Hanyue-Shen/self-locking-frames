import Conj1.LetterAGuards
import Conj1.LetterACombXYThick

/-!
# From protected local tongue edits to a common positive thickness

This is the global step of the hand proof's thickening argument. Its input is
a zero-thickness representation together with actual trimmed profiles and
local face geometry inside nested contact guards. It proves the global
interior-disjointness and strict nonedge-separation conclusions. Constructing
the input edits for a forest representation is a separate obligation; this
module is not an unconditional existence theorem.
-/

noncomputable section

namespace Conj1.LetterA

abbrev DirectedEdge {V : Type*} (G : SimpleGraph V) :=
  {e : V × V // G.Adj e.1 e.2}

def profilePlate {V : Type*} (χ : V → Axis) (s : V → ℝ)
    (q : V → Profile) (h : ℝ) (hh : 0 < h) (v : V) : Plate where
  normal := χ v
  support := s v
  halfThickness := h
  thickness_pos := hh
  profile := q v

/-- Concrete local data for compatible leaf-tip deletions. No global
nonintersection or clearance conclusion about the thick solids is a field. -/
structure ProtectedTrimming {V : Type*} {G : SimpleGraph V}
    {χ : V → Axis} {s : V → ℝ} (r : ZeroRepresentation G χ s) where
  limit : ℝ
  limit_pos : 0 < limit
  trimmed : (h : ℝ) → 0 < h → V → Profile
  simple : ∀ h hh, h < limit → ∀ v, IsSimpleProfile (trimmed h hh v)
  deletes : ∀ h hh, h < limit → ∀ v,
    (trimmed h hh v).carrier ⊆ (r.profile v).carrier
  inner : DirectedEdge G → Set Point
  outer : DirectedEdge G → Set Point
  inner_open : ∀ e, IsOpen (inner e)
  outer_open : ∀ e, IsOpen (outer e)
  inner_compact : ∀ e, IsCompact (closure (inner e))
  nested : ∀ e, closure (inner e) ⊆ outer e
  covers_contact : ∀ e,
    polygonSet (χ e.val.1) (s e.val.1) (r.profile e.val.1) ∩
      polygonSet (χ e.val.2) (s e.val.2) (r.profile e.val.2) ⊆ inner e
  axis : DirectedEdge G → Axis
  coordinate : DirectedEdge G → ℝ → ℝ
  local_flat : ∀ h hh, h < limit → ∀ e x, x ∈ outer e →
    x ∈ (profilePlate χ s (trimmed h hh) h hh e.val.1).solid →
    x ∈ (profilePlate χ s (trimmed h hh) h hh e.val.2).solid →
      x (axis e) = coordinate e h
  local_face : ∀ h hh, h < limit → ∀ e : DirectedEdge G,
    FaceContact (profilePlate χ s (trimmed h hh) h hh e.val.1)
      (profilePlate χ s (trimmed h hh) h hh e.val.2)

namespace ProtectedTrimming

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {χ : V → Axis} {s : V → ℝ} {r : ZeroRepresentation G χ s}

/-- One uniform choice of h yields the exact graph and genuine disjoint
topological interiors of the full Model solids. -/
theorem realize (T : ProtectedTrimming r) : Nonempty (ThickRepresentation G χ s) := by
  classical
  have hlimit_pos := T.limit_pos
  let P : V → Set Point := fun v => polygonSet (χ v) (s v) (r.profile v)
  have hP : ∀ v, IsCompact (P v) := fun v => polygonSet_compact _ _ _
  obtain ⟨η, hη, hloc⟩ := finite_guarded_thickening
    (fun e : DirectedEdge G => P e.val.1) T.inner T.outer
    (fun e : DirectedEdge G => P e.val.2)
    (fun e => hP e.val.1) (fun e => hP e.val.2)
    T.inner_open T.outer_open T.inner_compact T.nested T.covers_contact
  let N := {uv : V × V // uv.1 ≠ uv.2 ∧ ¬ G.Adj uv.1 uv.2}
  have hnon (e : N) : StrictlySeparated (P e.val.1) (P e.val.2) :=
    strictlySeparated_of_compact (hP _) (hP _) (r.nonedge _ _ e.property.1 e.property.2)
  choose d hd hgap using hnon
  obtain ⟨δ, hδ, hmin⟩ := BlockTwoNormalCycle.finite_positive_lower_bound d hd
  let h := min T.limit (min η (δ / 3)) / 2
  have hh : 0 < h := by dsimp [h]; positivity
  have hlimit : h < T.limit := by
    have hz : 0 < min T.limit (min η (δ / 3)) := by positivity
    have hm := min_le_left T.limit (min η (δ / 3))
    dsimp [h]
    linarith
  have hη' : h < η := by
    have hz : 0 < min T.limit (min η (δ / 3)) := by positivity
    have hm := (min_le_right T.limit (min η (δ / 3))).trans (min_le_left η (δ / 3))
    dsimp [h]
    linarith
  have hδ' : 2 * h < δ := by
    have hm := (min_le_right T.limit (min η (δ / 3))).trans (min_le_right η (δ / 3))
    dsimp [h]
    linarith
  let plates : V → Plate := profilePlate χ s (T.trimmed h hh) h hh
  have hnear : ∀ v, (plates v).solid ⊆ nearSet h (P v) := by
    intro v
    exact trimmed_plate_subset_near_polygon (plates v) (r.profile v)
      (T.deletes h hh hlimit v)
  have hsep : ∀ u v, u ≠ v → ¬ G.Adj u v →
      StrictlySeparated (plates u).solid (plates v).solid := by
    intro u v huv hne
    let e : N := ⟨(u, v), huv, hne⟩
    have hg : ∀ p ∈ P u, ∀ q ∈ P v, δ ≤ dist p q :=
      fun p hp q hq => (hmin e).trans (hgap e p hp q hq)
    obtain ⟨ε, hε, hg'⟩ := nearSet_separation hg hδ'
    exact ⟨ε, hε, fun x hx y hy => hg' x (hnear u hx) y (hnear v hy)⟩
  have hflat : ∀ u v, G.Adj u v →
      Disjoint (interior (plates u).solid) (interior (plates v).solid) := by
    intro u v huv
    let e : DirectedEdge G := ⟨(u, v), huv⟩
    apply interiors_disjoint_of_flat_intersection _ _ (T.axis e) (T.coordinate e h)
    intro x hx hy
    have hxV : x ∈ T.outer e := hloc h hh.le hη' e ⟨hnear u hx, hnear v hy⟩
    exact T.local_flat h hh hlimit e x hxV hx hy
  refine ⟨{
    plate := plates
    h := h
    positive := hh
    normal := fun _ => rfl
    support := fun _ => rfl
    common_thickness := fun _ => rfl
    simple := T.simple h hh hlimit
    interiors_disjoint := ?_
    contact_graph := ?_
    nonedge := hsep }⟩
  · intro u v huv
    by_cases he : G.Adj u v
    · exact hflat u v he
    · exact (hsep u v huv he).disjoint.mono interior_subset interior_subset
  · intro u v huv
    constructor
    · intro he
      exact T.local_face h hh hlimit ⟨(u, v), he⟩
    · intro hface
      by_contra he
      obtain ⟨x, hx, hy⟩ := Gadgets.faceContact_touching hface
      exact Set.disjoint_left.mp (hsep u v huv he).disjoint hx hy

end ProtectedTrimming

#print axioms ProtectedTrimming.realize

end Conj1.LetterA

end
