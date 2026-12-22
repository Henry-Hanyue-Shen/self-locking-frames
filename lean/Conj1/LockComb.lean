import Mathlib

/-!
Abstract blocking masks and all-cut lock.  No geometry is assumed here.
Sources: KIMI_PROBLEM D4/D8; ARBITRARY_ROOT_WEDGE_MASKS §§1--4;
FINAL_THEOREM §§3,7; ORDINARY_BRIDGE_WEDGE_PLUGINS §2.

`TerminalStrong E N` permits walks through vertices outside N (in particular,
wedge keys). It does NOT assert connectivity of the induced graph on N.
The graph-theoretic existence of an st-order is an upstream obligation.
-/

namespace Conj1
namespace LockComb

universe u v

inductive Ray
  | px | nx | py | ny | pz | nz
  deriving DecidableEq, Fintype

def Ray.reverse : Ray → Ray
  | .px => .nx
  | .nx => .px
  | .py => .ny
  | .ny => .py
  | .pz => .nz
  | .nz => .pz

instance : Neg Ray := ⟨Ray.reverse⟩

@[simp] theorem Ray.neg_neg (d : Ray) : -(-d) = d := by cases d <;> rfl

@[simp] theorem Ray.neg_ne_self (d : Ray) : -d ≠ d := by cases d <;> decide

def negateMask (s : Finset Ray) : Finset Ray := s.image (fun d => -d)

@[simp] theorem mem_negateMask (d : Ray) (s : Finset Ray) :
    d ∈ negateMask s ↔ -d ∈ s := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    simpa using he
  · intro h
    exact Finset.mem_image.mpr ⟨-d, h, Ray.neg_neg d⟩

abbrev Masks (P : Type u) := P → P → Finset Ray
abbrev Digraph (P : Type u) := P → P → Prop

variable {P : Type u}

def AntisymmetricMasks (F : Masks P) : Prop :=
  ∀ a b, F b a = negateMask (F a b)

def Blocks (F : Masks P) (d : Ray) : Digraph P := fun a b => d ∉ F a b

theorem mem_reverse {F : Masks P} (hF : AntisymmetricMasks F) (a b : P) (d : Ray) :
    d ∈ F b a ↔ -d ∈ F a b := by
  rw [hF a b, mem_negateMask]

theorem blocks_neg {F : Masks P} (hF : AntisymmetricMasks F) (a b : P) (d : Ray) :
    Blocks F (-d) b a ↔ Blocks F d a b := by
  change (-d ∉ F b a) ↔ (d ∉ F a b)
  rw [mem_reverse hF a b (-d), Ray.neg_neg]

inductive Walk (E : Digraph P) : P → P → Prop
  | refl (a : P) : Walk E a a
  | single {a b : P} : E a b → Walk E a b
  | join {a b c : P} : Walk E a b → Walk E b c → Walk E a c

namespace Walk

theorem map {E D : Digraph P} (h : ∀ a b, E a b → D a b)
    {a b : P} (p : Walk E a b) : Walk D a b := by
  induction p with
  | refl a => exact .refl a
  | single hab => exact .single (h _ _ hab)
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂

theorem reverse_map {E D : Digraph P} (h : ∀ a b, E a b → D b a)
    {a b : P} (p : Walk E a b) : Walk D b a := by
  induction p with
  | refl a => exact .refl a
  | single hab => exact .single (h _ _ hab)
  | join _ _ ih₁ ih₂ => exact .join ih₂ ih₁

theorem preserves {E : Digraph P} (S : P → Prop)
    (hclosed : ∀ a b, S a → E a b → S b)
    {a b : P} (p : Walk E a b) : S a → S b := by
  induction p with
  | refl _ => exact fun h => h
  | single h => exact fun ha => hclosed _ _ ha h
  | join _ _ ih₁ ih₂ => exact fun ha => ih₂ (ih₁ ha)

theorem neg {F : Masks P} (hF : AntisymmetricMasks F) {d : Ray} {a b : P}
    (p : Walk (Blocks F d) a b) : Walk (Blocks F (-d)) b a :=
  p.reverse_map (fun x y h => (blocks_neg hF x y d).mpr h)

end Walk

def CutBlocked (E : Digraph P) (S : Set P) : Prop :=
  ∃ a b, a ∈ S ∧ b ∉ S ∧ E a b

def TerminalStrong (E : Digraph P) (N : Set P) : Prop :=
  ∀ a b, a ∈ N → b ∈ N → Walk E a b

theorem walk_blocks_cut {E : Digraph P} {S : Set P} {a b : P}
    (p : Walk E a b) (ha : a ∈ S) (hb : b ∉ S) : CutBlocked E S := by
  classical
  by_contra hn
  have hc : ∀ x y, x ∈ S → E x y → y ∈ S := by
    intro x y hx hxy
    by_contra hy
    exact hn ⟨x, y, hx, hy, hxy⟩
  exact hb (p.preserves (fun x => x ∈ S) hc ha)

def LocalLock (F : Masks P) (K : Set P) : Prop :=
  ∀ S : Set P, ¬ S ⊆ K → ¬ Sᶜ ⊆ K → ∀ d, CutBlocked (Blocks F d) S

/-- D8, with no constraint on the shore of any key. The key visibility and
unique-free-ray rules are separate geometric obligations, not needed here. -/
theorem localLock_of_terminalStrong {F : Masks P} {K : Set P}
    (h : ∀ d, TerminalStrong (Blocks F d) Kᶜ) : LocalLock F K := by
  classical
  intro S hs ht d
  have hl : ∃ a, a ∈ S ∧ a ∉ K := by
    by_contra hn
    apply hs
    intro a ha
    by_contra hk
    exact hn ⟨a, ha, hk⟩
  have hr : ∃ b, b ∉ S ∧ b ∉ K := by
    by_contra hn
    apply ht
    intro b hb
    by_contra hk
    exact hn ⟨b, hb, hk⟩
  obtain ⟨a, ha, hka⟩ := hl
  obtain ⟨b, hb, hkb⟩ := hr
  exact walk_blocks_cut (h d a b hka hkb) ha hb

theorem six_of_positive {F : Masks P} {N : Set P} (hF : AntisymmetricMasks F)
    (hx : TerminalStrong (Blocks F .px) N)
    (hy : TerminalStrong (Blocks F .py) N)
    (hz : TerminalStrong (Blocks F .pz) N) :
    ∀ d, TerminalStrong (Blocks F d) N := by
  intro d a b ha hb
  cases d with
  | px => exact hx a b ha hb
  | nx => exact (hx b a hb ha).neg hF
  | py => exact hy a b ha hb
  | ny => exact (hy b a hb ha).neg hF
  | pz => exact hz a b ha hb
  | nz => exact (hz b a hb ha).neg hF

theorem terminalStrong_of_hub {E : Digraph P} {N : Set P} (k : P)
    (toK : ∀ a, a ∈ N → Walk E a k)
    (fromK : ∀ b, b ∈ N → Walk E k b) : TerminalStrong E N := by
  intro a b ha hb
  exact .join (toK a ha) (fromK b hb)

/-- Exact data extracted from an st-order K first, H last. Edges are not
assumed between arbitrary ordered pairs. `rank` need not be injective: strict
rank along the chosen neighbor edges is all the argument uses. -/
structure STOrder (E : Digraph P) (N : Set P) (K H : P) where
  rank : P → ℕ
  bound : ℕ
  bounded : ∀ a, a ∈ N → rank a ≤ bound
  root_mem : K ∈ N
  host_mem : H ∈ N
  distinct : H ≠ K
  root_first : rank K = 0
  root_host : E K H
  symm : ∀ a b, E a b → E b a
  earlier : ∀ a, a ∈ N → a ≠ K → ∃ b, b ∈ N ∧ E b a ∧ rank b < rank a
  later : ∀ a, a ∈ N → a ≠ H → ∃ b, b ∈ N ∧ E a b ∧ rank a < rank b

def STOrder.Ordinary {E : Digraph P} {N : Set P} {K H : P}
    (o : STOrder E N K H) : Digraph P :=
  fun a b => a ∈ N ∧ b ∈ N ∧ a ≠ K ∧ b ≠ K ∧ E a b ∧ o.rank a < o.rank b

/-- Every non-root has an increasing ordinary path to the host. -/
theorem STOrder.to_host {E : Digraph P} {N : Set P} {K H : P}
    (o : STOrder E N K H) (a : P) (ha : a ∈ N) (hak : a ≠ K) :
    Walk o.Ordinary a H := by
  classical
  have aux : ∀ n a, o.bound - o.rank a = n → a ∈ N → a ≠ K →
      Walk o.Ordinary a H := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn ha hak
      by_cases hah : a = H
      · subst a
        exact .refl _
      · obtain ⟨b, hb, hab, hr⟩ := o.later a ha hah
        have hbk : b ≠ K := by
          intro hk
          subst b
          have hz := o.root_first
          omega
        have hm : o.bound - o.rank b < n := by
          have hbnd := o.bounded b hb
          omega
        exact .join (.single ⟨ha, hb, hak, hbk, hab, hr⟩)
          (ih _ hm b rfl hb hbk)
  exact aux _ a rfl ha hak

/-- Every non-root has an increasing ordinary path from a root neighbor. -/
theorem STOrder.from_root_neighbor {E : Digraph P} {N : Set P} {K H : P}
    (o : STOrder E N K H) (a : P) (ha : a ∈ N) (hak : a ≠ K) :
    ∃ s, s ∈ N ∧ s ≠ K ∧ E K s ∧ Walk o.Ordinary s a := by
  classical
  have aux : ∀ n a, o.rank a = n → a ∈ N → a ≠ K →
      ∃ s, s ∈ N ∧ s ≠ K ∧ E K s ∧ Walk o.Ordinary s a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn ha hak
      obtain ⟨b, hb, hba, hr⟩ := o.earlier a ha hak
      by_cases hbk : b = K
      · subst b
        exact ⟨a, ha, hak, hba, .refl a⟩
      · have hm : o.rank b < n := by omega
        obtain ⟨s, hs, hsk, hks, hp⟩ := ih _ hm b rfl hb hbk
        exact ⟨s, hs, hsk, hks, .join hp (.single ⟨hb, ha, hbk, hak, hba, hr⟩)⟩
  exact aux _ a rfl ha hak

inductive PanelAxis
  | X | Y | Z
  deriving DecidableEq

/-- The common ordinary rule, in the physical (not block-permuted) axes. -/
def ordinaryRay : PanelAxis → Ray
  | .X => .py
  | .Y => .nx
  | .Z => .nx

theorem blocks_of_singleton {F : Masks P} {a b : P} {r d : Ray}
    (hf : F a b = {r}) (hd : d ≠ r) : Blocks F d a b := by
  simpa only [Blocks, hf, Finset.mem_singleton] using hd

theorem blocks_reverse_singleton {F : Masks P} (hF : AntisymmetricMasks F)
    {a b : P} {r d : Ray} (hf : F a b = {r}) (hd : -d ≠ r) :
    Blocks F d b a := by
  change d ∉ F b a
  rw [mem_reverse hF a b d, hf, Finset.mem_singleton]
  exact hd

/-- All actual ordinary edges carry the four arcs used in the hand proof. -/
theorem ordinary_arcs {F : Masks P} (hF : AntisymmetricMasks F)
    {a b : P} (c : PanelAxis) (hf : F a b = {ordinaryRay c}) :
    Blocks F .px a b ∧ Blocks F .py b a ∧
      Blocks F .pz a b ∧ Blocks F .pz b a := by
  refine ⟨blocks_of_singleton hf ?_, blocks_reverse_singleton hF hf ?_,
    blocks_of_singleton hf ?_, blocks_reverse_singleton hF hf ?_⟩ <;>
    cases c <;> decide

/-- Standard root wedge: K -> W -> H in the root's free direction. -/
theorem wedge_return {F : Masks P} (hF : AntisymmetricMasks F)
    {K H W : P} {r q : Ray}
    (hWK : F W K = Finset.univ.erase (-r))
    (hWH : F W H = {q}) (hrq : r ≠ q) :
    Walk (Blocks F r) K H := by
  apply Walk.join (b := W)
  · apply Walk.single
    change r ∉ F K W
    rw [mem_reverse hF W K r, hWK]
    simp
  · exact .single (blocks_of_singleton hWH hrq)

/-- The root wedge has exactly q free against its two hosts. Other parts
must separately be shown nonblocking to obtain the whole-assembly key rule. -/
theorem wedge_hosts_unique_free {F : Masks P} {K H W : P} {r q : Ray}
    (hWK : F W K = Finset.univ.erase (-r))
    (hWH : F W H = {q}) (hq : q ≠ -r) (d : Ray) :
    (d ∈ F W K ∧ d ∈ F W H) ↔ d = q := by
  rw [hWK, hWH]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
  constructor
  · exact fun h => h.2
  · intro hd
    subst d
    exact ⟨hq, rfl⟩

/-- Type B of ARBITRARY_ROOT_WEDGE_MASKS: the st-order is K first, H last;
root direction is +y or +z; all ordinary edges use the common g rule.
The conclusions concern ALL original vertices N, including the root.
The wedge may be on either side of any eventual cut. -/
theorem typeB_six_strong {E : Digraph P} {N : Set P} {K H W : P}
    (o : STOrder E N K H) (F : Masks P) (hF : AntisymmetricMasks F)
    (color : P → PanelAxis) (r q : Ray)
    (hr : r = .py ∨ r = .pz) (hrq : r ≠ q)
    (hOrd : ∀ a b, o.Ordinary a b → F a b = {ordinaryRay (color a)})
    (hRoot : ∀ a, a ∈ N → a ≠ K → E K a → F K a = {r})
    (hWK : F W K = Finset.univ.erase (-r)) (hWH : F W H = {q}) :
    ∀ d, TerminalStrong (Blocks F d) N := by
  classical
  have ox : ∀ a b, o.Ordinary a b → Blocks F .px a b := by
    intro a b hab
    exact (ordinary_arcs hF (color a) (hOrd a b hab)).1
  have oy : ∀ a b, o.Ordinary a b → Blocks F .py b a := by
    intro a b hab
    exact (ordinary_arcs hF (color a) (hOrd a b hab)).2.1
  have oz : ∀ a b, o.Ordinary a b → Blocks F .pz a b := by
    intro a b hab
    exact (ordinary_arcs hF (color a) (hOrd a b hab)).2.2.1
  have ozr : ∀ a b, o.Ordinary a b → Blocks F .pz b a := by
    intro a b hab
    exact (ordinary_arcs hF (color a) (hOrd a b hab)).2.2.2
  have rx : ∀ a, a ∈ N → a ≠ K → E K a → Blocks F .px K a := by
    intro a ha hak hka
    apply blocks_of_singleton (hRoot a ha hak hka)
    rcases hr with rfl | rfl <;> decide
  have back : ∀ a, a ∈ N → a ≠ K → E K a →
      Blocks F .px a K ∧ Blocks F .py a K ∧ Blocks F .pz a K := by
    intro a ha hak hka
    have hf := hRoot a ha hak hka
    refine ⟨blocks_reverse_singleton hF hf ?_,
      blocks_reverse_singleton hF hf ?_, blocks_reverse_singleton hF hf ?_⟩ <;>
      rcases hr with rfl | rfl <;> decide
  have hH := back H o.host_mem o.distinct o.root_host
  have ret := wedge_return hF hWK hWH hrq
  have retY : Walk (Blocks F .py) K H := by
    rcases hr with hr | hr
    · simpa only [hr] using ret
    · exact .single (blocks_of_singleton
        (hRoot H o.host_mem o.distinct o.root_host) (by rw [hr]; decide))
  have retZ : Walk (Blocks F .pz) K H := by
    rcases hr with hr | hr
    · exact .single (blocks_of_singleton
        (hRoot H o.host_mem o.distinct o.root_host) (by rw [hr]; decide))
    · simpa only [hr] using ret
  have hx : TerminalStrong (Blocks F .px) N := by
    apply terminalStrong_of_hub K
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · exact .join ((o.to_host a ha hak).map ox) (.single hH.1)
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · obtain ⟨s, hs, hsk, hks, hp⟩ := o.from_root_neighbor a ha hak
        exact .join (.single (rx s hs hsk hks)) (hp.map ox)
  have hy : TerminalStrong (Blocks F .py) N := by
    apply terminalStrong_of_hub K
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · obtain ⟨s, hs, hsk, hks, hp⟩ := o.from_root_neighbor a ha hak
        exact .join (hp.reverse_map oy) (.single (back s hs hsk hks).2.1)
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · exact .join retY ((o.to_host a ha hak).reverse_map oy)
  have hz : TerminalStrong (Blocks F .pz) N := by
    apply terminalStrong_of_hub K
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · exact .join ((o.to_host a ha hak).map oz) (.single hH.2.2)
    · intro a ha
      by_cases hak : a = K
      · subst a; exact .refl _
      · exact .join retZ ((o.to_host a ha hak).reverse_map ozr)
  exact six_of_positive hF hx hy hz

/-- D8 for a type-B block, with the wedge as its only key. -/
theorem typeB_localLock {E : Digraph P} {W K H : P}
    (o : STOrder E ({W} : Set P)ᶜ K H) (F : Masks P)
    (hF : AntisymmetricMasks F) (color : P → PanelAxis) (r q : Ray)
    (hr : r = .py ∨ r = .pz) (hrq : r ≠ q)
    (hOrd : ∀ a b, o.Ordinary a b → F a b = {ordinaryRay (color a)})
    (hRoot : ∀ a, a ∈ ({W} : Set P)ᶜ → a ≠ K → E K a → F K a = {r})
    (hWK : F W K = Finset.univ.erase (-r)) (hWH : F W H = {q}) :
    LocalLock F {W} :=
  localLock_of_terminalStrong
    (typeB_six_strong o F hF color r q hr hrq hOrd hRoot hWK hWH)

/-- A singleton panel joint is repaired by ANY blocking walk in its one
free direction. In applications this is exactly A -> W -> B. -/
theorem repaired_singleton_six_strong {F : Masks P} (hF : AntisymmetricMasks F)
    {A B : P} {r : Ray} (hAB : F A B = {r})
    (repair : Walk (Blocks F r) A B) :
    ∀ d, TerminalStrong (Blocks F d) ({A, B} : Set P) := by
  classical
  have forward : ∀ d, Walk (Blocks F d) A B := by
    intro d
    by_cases hd : d = r
    · subst d; exact repair
    · exact .single (blocks_of_singleton hAB hd)
  have backward : ∀ d, Walk (Blocks F d) B A := by
    intro d
    simpa only [Ray.neg_neg] using (forward (-d)).neg hF
  intro d a b ha hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact .refl _
  · exact forward d
  · exact backward d
  · exact .refl _

/-- Includes standard-root bridges for any ray r, not just +y/+z. -/
theorem root_bridge_six_strong {F : Masks P} (hF : AntisymmetricMasks F)
    {K H W : P} {r q : Ray} (hKH : F K H = {r})
    (hWK : F W K = Finset.univ.erase (-r)) (hWH : F W H = {q})
    (hrq : r ≠ q) : ∀ d, TerminalStrong (Blocks F d) ({K, H} : Set P) :=
  repaired_singleton_six_strong hF hKH (wedge_return hF hWK hWH hrq)

/-- Ordinary XY: X early, +y free; W's singleton host is X. The weak
W--Y contact need only block +y; no unsupported exact mask is assumed. -/
theorem bridgeXY_six_strong {F : Masks P} (hF : AntisymmetricMasks F)
    {X Y W : P} (hXY : F X Y = {.py}) (hWX : F W X = {.px})
    (hWY : Blocks F .py W Y) :
    ∀ d, TerminalStrong (Blocks F d) ({X, Y} : Set P) := by
  apply repaired_singleton_six_strong hF hXY
  exact .join (.single (blocks_reverse_singleton hF hWX (by decide))) (.single hWY)

/-- Ordinary XZ: X early, +y free; W's singleton host is Z. -/
theorem bridgeXZ_six_strong {F : Masks P} (hF : AntisymmetricMasks F)
    {X Z W : P} (hXZ : F X Z = {.py}) (hXW : Blocks F .py X W)
    (hWZ : F W Z = {.px}) :
    ∀ d, TerminalStrong (Blocks F d) ({X, Z} : Set P) := by
  apply repaired_singleton_six_strong hF hXZ
  exact .join (.single hXW) (.single (blocks_of_singleton hWZ (by decide)))

/-- Ordinary YZ: Z early, -x free; W's singleton host is Y. -/
theorem bridgeYZ_six_strong {F : Masks P} (hF : AntisymmetricMasks F)
    {Z Y W : P} (hZY : F Z Y = {.nx}) (hZW : Blocks F .nx Z W)
    (hWY : F W Y = {.py}) :
    ∀ d, TerminalStrong (Blocks F d) ({Z, Y} : Set P) := by
  apply repaired_singleton_six_strong hF hZY
  exact .join (.single hZW) (.single (blocks_of_singleton hWY (by decide)))

/-- Convert a bridge's terminal connectivity into the exact all-shores
statement; W and all other parts are free to lie on either shore. -/
theorem bridge_cuts {F : Masks P} {A B : P}
    (h : ∀ d, TerminalStrong (Blocks F d) ({A, B} : Set P))
    (S : Set P) (hs : A ∈ S ∧ B ∉ S ∨ B ∈ S ∧ A ∉ S) :
    ∀ d, CutBlocked (Blocks F d) S := by
  intro d
  rcases hs with hs | hs
  · exact walk_blocks_cut (h d A B (by simp) (by simp)) hs.1 hs.2
  · exact walk_blocks_cut (h d B A (by simp) (by simp)) hs.1 hs.2

/-- One singleton host, plus actual freedom against the other host, gives
EXACTLY one common free direction. This covers all three ordinary plugins. -/
theorem singleton_host_unique_free {F : Masks P} {W A B : P} {q : Ray}
    (hWA : F W A = {q}) (hWB : q ∈ F W B) (d : Ray) :
    (d ∈ F W A ∧ d ∈ F W B) ↔ d = q := by
  rw [hWA, Finset.mem_singleton]
  constructor
  · exact fun h => h.1
  · intro h
    subst d
    exact ⟨rfl, hWB⟩

/-- Extend the two-host unique-free assertion to the whole assembly. The
last premise is supplied by geometry/noncontacts, not inferred from lock. -/
theorem two_hosts_unique_free_global {F : Masks P} {W A B : P} {q : Ray}
    (hAW : A ≠ W) (hBW : B ≠ W)
    (hhost : ∀ d, (d ∈ F W A ∧ d ∈ F W B) ↔ d = q)
    (hother : ∀ p, p ≠ W → p ≠ A → p ≠ B → q ∈ F W p) (d : Ray) :
    (∀ p, p ≠ W → d ∈ F W p) ↔ d = q := by
  classical
  constructor
  · intro h
    exact (hhost d).mp ⟨h A hAW, h B hBW⟩
  · intro hd p hp
    subst d
    by_cases hpa : p = A
    · subst p; exact ((hhost q).mpr rfl).1
    · by_cases hpb : p = B
      · subst p; exact ((hhost q).mpr rfl).2
      · exact hother p hp hpa hpb

namespace Walk

/-- Replace each graph edge by a finite blocking walk. -/
theorem bind {E D : Digraph P} (h : ∀ a b, E a b → Walk D a b)
    {a b : P} (p : Walk E a b) : Walk D a b := by
  induction p with
  | refl a => exact .refl a
  | single hab => exact h _ _ hab
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂

theorem map_vertices {Q : Type v} {E : Digraph P} {D : Digraph Q}
    (f : P → Q) (h : ∀ a b, E a b → D (f a) (f b))
    {a b : P} (p : Walk E a b) : Walk D (f a) (f b) := by
  induction p with
  | refl a => exact .refl (f a)
  | single hab => exact .single (h _ _ hab)
  | join _ _ ih₁ ih₂ => exact .join ih₁ ih₂

end Walk

/-- Increasing material can only shrink free masks. Preserve the actual
blocking arc; this lemma does not assert preservation of free directions. -/
theorem blocks_of_mask_subset {F F₀ : Masks P}
    (h : ∀ a b, F a b ⊆ F₀ a b) {d : Ray} {a b : P}
    (hb : Blocks F₀ d a b) : Blocks F d a b :=
  fun hf => hb (h a b hf)

theorem terminalStrong_of_mask_subset {F F₀ : Masks P} {N : Set P}
    (h : ∀ a b, F a b ⊆ F₀ a b) {d : Ray}
    (hs : TerminalStrong (Blocks F₀ d) N) : TerminalStrong (Blocks F d) N := by
  intro a b ha hb
  exact (hs a b ha hb).map (fun _ _ he => blocks_of_mask_subset h he)

/-- Abstract block-cut lifting. Connectivity and edge coverage are the only
consequences of the block-cut decomposition needed here. Every edge's two
endpoints can be joined in the blocking graph of its block. -/
theorem cross_block_six_strong {I : Type v} {E : Digraph P} {N : Set P}
    (F : Masks P) (B : I → Set P)
    (hconn : TerminalStrong E N)
    (hcover : ∀ a b, E a b → ∃ i, a ∈ B i ∧ b ∈ B i)
    (hblock : ∀ i d, TerminalStrong (Blocks F d) (B i)) :
    ∀ d, TerminalStrong (Blocks F d) N := by
  intro d a b ha hb
  apply (hconn a b ha hb).bind
  intro x y hxy
  obtain ⟨i, hxi, hyi⟩ := hcover x y hxy
  exact hblock i d x y hxi hyi

theorem cross_block_localLock {I : Type v} {E : Digraph P} {K : Set P}
    (F : Masks P) (B : I → Set P)
    (hconn : TerminalStrong E Kᶜ)
    (hcover : ∀ a b, E a b → ∃ i, a ∈ B i ∧ b ∈ B i)
    (hblock : ∀ i d, TerminalStrong (Blocks F d) (B i)) : LocalLock F K :=
  localLock_of_terminalStrong (cross_block_six_strong F B hconn hcover hblock)

/-- Literal cut version: a global cut either separates one block's
originals, or all its original vertices lie on the same shore. -/
theorem cut_splits_block_or_one_shore {I : Type v} {E : Digraph P} {N : Set P}
    (B : I → Set P) (hconn : TerminalStrong E N)
    (hcover : ∀ a b, E a b → ∃ i, a ∈ B i ∧ b ∈ B i) (S : Set P) :
    (∃ i a b, a ∈ B i ∧ b ∈ B i ∧ a ∈ S ∧ b ∉ S) ∨
      N ⊆ S ∨ N ⊆ Sᶜ := by
  classical
  by_cases hs : N ⊆ S
  · exact Or.inr (Or.inl hs)
  by_cases ht : N ⊆ Sᶜ
  · exact Or.inr (Or.inr ht)
  have hl : ∃ a, a ∈ N ∧ a ∈ S := by
    by_contra hn
    apply ht
    intro a ha hsa
    exact hn ⟨a, ha, hsa⟩
  have hr : ∃ b, b ∈ N ∧ b ∉ S := by
    by_contra hn
    apply hs
    intro b hb
    by_contra hsb
    exact hn ⟨b, hb, hsb⟩
  obtain ⟨a, ha, hsa⟩ := hl
  obtain ⟨b, hb, hsb⟩ := hr
  obtain ⟨x, y, hx, hy, hxy⟩ := walk_blocks_cut (hconn a b ha hb) hsa hsb
  obtain ⟨i, hxi, hyi⟩ := hcover x y hxy
  exact Or.inl ⟨i, x, y, hxi, hyi, hx, hy⟩

/-- General source-to-final lifting with only preservation of blocked rays.
The source masks can be extended by univ off their local part sets. -/
theorem cross_block_localLock_of_sources {I : Type v} {E : Digraph P} {K : Set P}
    (F : Masks P) (B : I → Set P) (source : I → Masks P)
    (hconn : TerminalStrong E Kᶜ)
    (hcover : ∀ a b, E a b → ∃ i, a ∈ B i ∧ b ∈ B i)
    (hsource : ∀ i d, TerminalStrong (Blocks (source i) d) (B i))
    (hretain : ∀ i a b, F a b ⊆ source i a b) : LocalLock F K := by
  apply cross_block_localLock F B hconn hcover
  intro i d
  exact terminalStrong_of_mask_subset (hretain i) (hsource i d)

/-- Mathlib undirected paths can feed the abstract walk interface directly. -/
theorem walk_of_simpleGraphWalk (G : SimpleGraph P) {a b : P}
    (p : G.Walk a b) : Walk G.Adj a b := by
  induction p with
  | nil => exact .refl _
  | cons h _ ih => exact .join (.single h) ih

theorem walk_of_reachable (G : SimpleGraph P) {a b : P}
    (h : G.Reachable a b) : Walk G.Adj a b := by
  obtain ⟨p⟩ := h
  exact walk_of_simpleGraphWalk G p

/-- A connected graph of originals, embedded among keys/other parts.
No injectivity hypothesis is needed for preservation of walks. -/
theorem connected_originals {V : Type v} (G : SimpleGraph V) (hG : G.Connected)
    (original : V → P) :
    TerminalStrong (fun x y => ∃ a b, G.Adj a b ∧ original a = x ∧ original b = y)
      (Set.range original) := by
  intro x y hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact (walk_of_reachable G (hG.preconnected a b)).map_vertices original
    (fun a b hab => ⟨a, b, hab, rfl, rfl⟩)

/-- Public assembly interface with Mathlib connectivity and an arbitrary
edge-covering block family. `hkeys` identifies exactly the non-key parts. -/
theorem global_localLock {V : Type v} {I : Type*}
    (G : SimpleGraph V) (hG : G.Connected) (original : V → P)
    (F : Masks P) (K : Set P) (B : I → Set V)
    (hkeys : Kᶜ = Set.range original)
    (hcover : ∀ a b, G.Adj a b → ∃ i, a ∈ B i ∧ b ∈ B i)
    (hblock : ∀ i d, TerminalStrong (Blocks F d) (original '' B i)) :
    LocalLock F K := by
  apply cross_block_localLock F (fun i => original '' B i)
      (E := fun x y => ∃ a b, G.Adj a b ∧ original a = x ∧ original b = y)
  · rw [hkeys]
    exact connected_originals G hG original
  · intro x y hxy
    obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
    obtain ⟨i, ha, hb⟩ := hcover a b hab
    exact ⟨i, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
  · exact hblock

#print axioms typeB_six_strong
#print axioms repaired_singleton_six_strong
#print axioms global_localLock

end LockComb
end Conj1
