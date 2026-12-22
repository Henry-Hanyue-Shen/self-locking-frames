import Mathlib
import Conj1.Graph

/-!
# Block attachments from the actual block-vertex tree

This graph-only module breaks the Attach/LowerBound import cycle. It constructs
the attachment maps from an actual tree proof, without assuming any desired
attachment or counting conclusion. The connected-graph tree theorem is supplied
by Graph at the public adapter.
-/

namespace Conj1
namespace AttachCore

section Trees

variable {N : Type*} {T : SimpleGraph N}

def ReachAvoid (T : SimpleGraph N) (b x y : N) : Prop :=
  ∃ p : T.Walk x y, b ∉ p.support

theorem ReachAvoid.symm {b x y : N} (h : ReachAvoid T b x y) :
    ReachAvoid T b y x := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.reverse, ?_⟩
  simpa only [SimpleGraph.Walk.support_reverse, List.mem_reverse] using hp

theorem ReachAvoid.trans {b x y z : N}
    (hxy : ReachAvoid T b x y) (hyz : ReachAvoid T b y z) : ReachAvoid T b x z := by
  obtain ⟨p, hp⟩ := hxy
  obtain ⟨q, hq⟩ := hyz
  refine ⟨p.append q, ?_⟩
  intro hb
  rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp hb with hb | hb
  · exact hp hb
  · exact hq hb

theorem ReachAvoid.of_adj {b x y : N} (hxy : T.Adj x y)
    (hbx : b ≠ x) (hby : b ≠ y) : ReachAvoid T b x y := by
  refine ⟨SimpleGraph.Walk.cons hxy .nil, ?_⟩
  simpa [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] using And.intro hbx hby

/-- Distinct neighbors of a tree vertex lie in different components after
that vertex is deleted. The witness walk may initially have repetitions. -/
theorem neighbor_unique_of_avoid (hT : T.IsAcyclic)
    {b a c : N} (hba : T.Adj b a) (hbc : T.Adj b c)
    (h : ReachAvoid T b a c) : a = c := by
  classical
  obtain ⟨p, hbp⟩ := h
  let q : T.Walk a c := p.toPath
  have hq : q.IsPath := p.toPath.property
  have hbq : b ∉ q.support := by
    intro hb
    exact hbp (SimpleGraph.Walk.support_toPath_subset p hb)
  have hcons : (SimpleGraph.Walk.cons hba q).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hba q).mpr ⟨hq, hbq⟩
  have he := hT.eq_snd_of_adj_start hcons hbc
    (SimpleGraph.Walk.end_mem_support (SimpleGraph.Walk.cons hba q))
  simpa only [SimpleGraph.Walk.snd_cons] using he.symm

theorem exists_first_neighbor (hT : T.Connected) {b x : N} (hbx : b ≠ x) :
    ∃ a : N, T.Adj b a ∧ ReachAvoid T b a x := by
  obtain ⟨p, hp⟩ := (hT b x).exists_isPath
  obtain ⟨a, hba, q, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hbx p
  exact ⟨a, hba, ⟨q, ((SimpleGraph.Walk.cons_isPath_iff hba q).mp hp).2⟩⟩

/-- If a route from b starts through neighbor a, it avoids every other
neighbor c of b. This supplies the rooted-bag disjointness argument. -/
theorem avoid_other_neighbor (hT : T.IsAcyclic) {b a c x : N}
    (hba : T.Adj b a) (hbc : T.Adj b c) (hac : a ≠ c)
    (h : ReachAvoid T b a x) : ReachAvoid T c b x := by
  classical
  obtain ⟨p, hbp⟩ := h
  let q : T.Walk a x := p.toPath
  have hq : q.IsPath := p.toPath.property
  have hbq : b ∉ q.support := by
    intro hb
    exact hbp (SimpleGraph.Walk.support_toPath_subset p hb)
  have hcons : (SimpleGraph.Walk.cons hba q).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hba q).mpr ⟨hq, hbq⟩
  refine ⟨SimpleGraph.Walk.cons hba q, ?_⟩
  intro hc
  have he := hT.eq_snd_of_adj_start hcons hbc hc
  apply hac
  simpa only [SimpleGraph.Walk.snd_cons] using he.symm

end Trees

section Blocks

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Pure graph data, indexed by Graph's actual IsBlock subtype. -/
structure AttachmentData where
  attach : Conj1.BlockIndex G → V → V
  lands : ∀ B v, attach B v ∈ B.val
  fixes : ∀ B v, v ∈ B.val → attach B v = v
  cross : ∀ B x y, G.Adj x y → attach B x ≠ attach B y → x ∈ B.val ∧ y ∈ B.val
  unique : ∀ r B C v, v ∈ B.val → v ≠ attach B r →
    v ∈ C.val → v ≠ attach C r → B = C

private theorem exists_block_attachment (hT : (blockVertexGraph G).Connected)
    (B : Conj1.BlockIndex G) (v : V) :
    ∃ a : V, a ∈ B.val ∧
      ReachAvoid (blockVertexGraph G) (.inl B) (.inr a) (.inr v) := by
  obtain ⟨n, hn, hr⟩ := exists_first_neighbor hT
    (show (Sum.inl B : Conj1.BlockIndex G ⊕ V) ≠ Sum.inr v by intro h; cases h)
  cases n with
  | inl C => exact hn.elim
  | inr a => exact ⟨a, hn, hr⟩

noncomputable def attachmentDataOfTree (hT : (blockVertexGraph G).IsTree) :
    AttachmentData G := by
  classical
  choose att hland hreach using exists_block_attachment G hT.connected
  refine ⟨att, hland, ?_, ?_, ?_⟩
  · intro B v hv
    have h₁ : (blockVertexGraph G).Adj (.inl B) (.inr (att B v)) := hland B v
    have h₂ : (blockVertexGraph G).Adj (.inl B) (.inr v) := hv
    exact Sum.inr.inj (neighbor_unique_of_avoid hT.isAcyclic h₁ h₂ (hreach B v))
  · intro B x y hxy hne
    obtain ⟨E, ⟨hE, hxE, hyE⟩, _⟩ := existsUnique_block_of_adj G hxy
    let C : Conj1.BlockIndex G := ⟨E, hE⟩
    by_cases hCB : C = B
    · have hc : E = B.val := congrArg Subtype.val hCB
      exact ⟨hc ▸ hxE, hc ▸ hyE⟩
    · have hBC : (Sum.inl B : Conj1.BlockIndex G ⊕ V) ≠ Sum.inl C := by
        intro h
        exact hCB (Sum.inl.inj h).symm
      have hBx : (Sum.inl B : Conj1.BlockIndex G ⊕ V) ≠ Sum.inr x := by
        intro h; cases h
      have hBy : (Sum.inl B : Conj1.BlockIndex G ⊕ V) ≠ Sum.inr y := by
        intro h; cases h
      have hxC : (blockVertexGraph G).Adj (.inr x) (.inl C) := hxE
      have hCy : (blockVertexGraph G).Adj (.inl C) (.inr y) := hyE
      have hpath := (ReachAvoid.of_adj hxC hBx hBC).trans (ReachAvoid.of_adj hCy hBC hBy)
      have htotal := (hreach B x).trans (hpath.trans (hreach B y).symm)
      have h₁ : (blockVertexGraph G).Adj (.inl B) (.inr (att B x)) := hland B x
      have h₂ : (blockVertexGraph G).Adj (.inl B) (.inr (att B y)) := hland B y
      exact (hne (Sum.inr.inj (neighbor_unique_of_avoid hT.isAcyclic h₁ h₂ htotal))).elim
  · intro r B C v hvB hvBr hvC hvCr
    have hBa : (blockVertexGraph G).Adj (.inl B) (.inr (att B r)) := hland B r
    have hBv : (blockVertexGraph G).Adj (.inl B) (.inr v) := hvB
    have hCa : (blockVertexGraph G).Adj (.inl C) (.inr (att C r)) := hland C r
    have hCv : (blockVertexGraph G).Adj (.inl C) (.inr v) := hvC
    have hneB : (Sum.inr (att B r) : Conj1.BlockIndex G ⊕ V) ≠ Sum.inr v := by
      intro h
      exact hvBr (Sum.inr.inj h).symm
    have hneC : (Sum.inr (att C r) : Conj1.BlockIndex G ⊕ V) ≠ Sum.inr v := by
      intro h
      exact hvCr (Sum.inr.inj h).symm
    have hrB := avoid_other_neighbor hT.isAcyclic hBa hBv hneB (hreach B r)
    have hrC := avoid_other_neighbor hT.isAcyclic hCa hCv hneC (hreach C r)
    exact Sum.inl.inj (neighbor_unique_of_avoid hT.isAcyclic hBv.symm hCv.symm
      (hrB.trans hrC.symm))

end Blocks

end AttachCore
end Conj1
