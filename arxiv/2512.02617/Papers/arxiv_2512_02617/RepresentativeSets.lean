module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.LaminarTree
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Representative Sets, Uniqueness Characterization, and Thin Partitions

This module formalizes Sections 3.1 and 3.2 (combinatorial core) of
`arXiv:2512.02617` (`main.tex:342-476`): representative trees (`(RT1)`–`(RT3)`), representative
sets, thin sets (`(TS1)`–`(TS3)`), fully-branched / single-branched / missed nodes, and proves:

- `lem_disjointRepSets` (`\label{lem:disjointRepSets}`, `main.tex:374-383`): any thin set `S`
  admits representative sets `(A_s)_{s ∈ S}` with pairwise disjoint up-trees `H_{A_s}^↑`.
- `claim_prop_i_iv` (`\label{claim:prop(i)-(iv)}`, `main.tex:401-409`): every `(A_s, s)`
  satisfies conditions `(i)`–`(iv)`.
- `claim_forestProp` (`\label{claim:forestProp}`, `main.tex:412-420`): the union `F^↑` of the
  pairwise disjoint up-trees is an induced subgraph of `T` with components `H_{A_s}^↑`.
- `claim_subtreeOfUpwardsForest` (`\label{claim:subtreeOfUpwardsForest}`, `main.tex:423-440`):
  any `(B, s)` satisfying `(i)`–`(iv)` has `H_B^↑ ⊆ F^↑`.
- `lem_uniqueRepSets` (`\label{lem:uniqueRepSets}`, `main.tex:388-445`): `(B, s)` equals
  `(A_s, s)` (with `s ∈ S`) if and only if conditions `(i)`–`(v)` hold.
- `lem_partitionThinSets` (`\label{lem:partitionThinSets}`, `main.tex:449-465`): the inner nodes
  of a laminar tree can be partitioned into 16 (possibly empty) thin sets.

## Main definitions

- `RootedTree.IsSubtree`, `RootedTree.IsRepTree`, `RootedTree.IsRepSet`, `RootedTree.IsThin`.
- `RootedTree.IsFullyBranched`, `RootedTree.IsSingleBranched`, `RootedTree.IsMissed`.
- `RootedTree.RepCond14`, `RootedTree.RepCond5`, `RootedTree.upwardsForest`.
- `RootedTree.IsThinPartition`.

## Main results

- `lem_disjointRepSets`, `claim_prop_i_iv`, `claim_forestProp`,
  `claim_subtreeOfUpwardsForest`, `lem_uniqueRepSets`, `lem_partitionThinSets`.
-/

public section

namespace Papers.arxiv_2512_02617

universe u

namespace RootedTree

variable {V : Type u} [Fintype V] (T : RootedTree V)

/-! ### Representative Trees, Representative Sets, and Thin Sets -/

/-- `H` is a rooted subtree of `T` with root `s`: `s ∈ H`, every node of `H` is a descendant of
`s`, and `H` is closed upwards below `s`. -/
def IsSubtree (H : Set V) (s : V) : Prop :=
  s ∈ H ∧ (∀ v ∈ H, T.desc v s) ∧ (∀ u ∈ H, ∀ v, T.desc u v → T.desc v s → v ∈ H)

/-- A *representative tree* of `s` is a subtree `H` satisfying `(RT1)`–`(RT3)`
(`main.tex:346-351`). -/
def IsRepTree (s : V) (H : Set V) : Prop :=
  T.IsSubtree H s ∧
  (∀ t ∈ H, T.depth s % 2 = T.depth t % 2 → T.IsLeaf t ∨ ∃! c, T.IsChild c t ∧ c ∈ H) ∧
  (∀ t ∈ H, T.depth s % 2 ≠ T.depth t % 2 → T.IsLeaf t ∨ ∀ c, T.IsChild c t → c ∈ H)

/-- A *representative set* of `s` is a set `A` of leaves whose tip is `s` and whose up-tree
`H_A^↑` is a representative tree of `s` (`main.tex:353`). -/
def IsRepSet (s : V) (A : Set V) : Prop :=
  T.IsTip A s ∧ T.IsRepTree s (T.upTree A s)

/-- A set `S ⊆ V(T) \ L` of inner nodes is *thin* (`(TS1)`–`(TS3)`, `main.tex:355-360`). -/
def IsThin (S : Set V) : Prop :=
  (∀ s ∈ S, T.IsInner s) ∧
  ∃ i : Fin 4,
    (∀ s ∈ S, T.lvlParity s = i) ∧
    (∀ s ∈ S, s ≠ T.root → ∃ s', T.IsChild s' (T.parent s) ∧ s' ≠ s ∧ s' ∉ S) ∧
    (∀ s ∈ S, s ≠ T.root → T.parent s ≠ T.root →
      ∃ p', T.IsChild p' (T.parent (T.parent s)) ∧ p' ≠ T.parent s ∧
        ∀ c, T.IsChild c p' → c ∉ S)

/-- An inner node `s` is *fully-branched* by `B` if every child subtree of `s` contains a leaf
from `B` (`main.tex:386`). -/
def IsFullyBranched (B : Set V) (s : V) : Prop :=
  T.IsInner s ∧ ∀ c, T.IsChild c s → ∃ b ∈ B, T.desc b c

/-- An inner node `s` is *single-branched* by `B` if exactly one child subtree of `s` contains
a leaf from `B` (`main.tex:386`). -/
def IsSingleBranched (B : Set V) (s : V) : Prop :=
  T.IsInner s ∧ ∃! c, T.IsChild c s ∧ ∃ b ∈ B, T.desc b c

/-- An inner node `s` is *missed* by `B` if its subtree contains no leaf from `B`
(`main.tex:386`). -/
def IsMissed (B : Set V) (s : V) : Prop :=
  T.IsInner s ∧ ∀ b ∈ B, ¬ T.desc b s

/-- Conditions `(i)`–`(iv)` of `lem:uniqueRepSets` (`main.tex:391-395`). -/
def RepCond14 (A B : Set V) (s : V) : Prop :=
  B ⊆ A ∧
  T.IsTip B s ∧
  (∀ t, T.desc t s → T.IsFullyBranched B t →
    ∀ c, T.IsChild c t → T.IsSingleBranched B c ∨ (T.IsLeaf c ∧ c ∈ B)) ∧
  (∀ t, T.desc t s → T.IsSingleBranched B t →
    ∃ c, T.IsChild c t ∧ (T.IsFullyBranched B c ∨ (T.IsLeaf c ∧ c ∈ B)) ∧
      ∀ c', T.IsChild c' t → c' ≠ c → T.IsMissed B c' ∨ (T.IsLeaf c' ∧ c' ∉ B))

/-- Condition `(v)` of `lem:uniqueRepSets` (`main.tex:396, 442, 499`): no proper superset `B'` of
`B` satisfies `(i)`–`(iv)` together with any node `s'`. -/
def RepCond5 (A B : Set V) : Prop :=
  ¬ ∃ B' s', B ⊂ B' ∧ T.RepCond14 A B' s'

/-- The upwards forest `F^↑ = ⋃_{s ∈ S} H_{A_s}^↑` (`main.tex:411`). -/
def upwardsForest (S : Set V) (A : V → Set V) : Set V :=
  ⋃ s ∈ S, T.upTree (A s) s

/-- A *thin partition* of the inner nodes of `T` into 16 (possibly empty) pairwise disjoint
thin sets (`main.tex:449-451, 474`). -/
def IsThinPartition (P : Fin 16 → Set V) : Prop :=
  (∀ i : Fin 16, T.IsThin (P i)) ∧
  (∀ i j : Fin 16, i ≠ j → Disjoint (P i) (P j)) ∧
  (∀ v : V, T.IsInner v ↔ ∃ i : Fin 16, v ∈ P i)

theorem isSubtree_iff {H : Set V} {s : V} :
    T.IsSubtree H s ↔ s ∈ H ∧ (∀ v ∈ H, T.desc v s) ∧
      (∀ u ∈ H, ∀ v, T.desc u v → T.desc v s → v ∈ H) := Iff.rfl

theorem isRepTree_iff {s : V} {H : Set V} :
    T.IsRepTree s H ↔ T.IsSubtree H s ∧
      (∀ t ∈ H, T.depth s % 2 = T.depth t % 2 → T.IsLeaf t ∨ ∃! c, T.IsChild c t ∧ c ∈ H) ∧
      (∀ t ∈ H, T.depth s % 2 ≠ T.depth t % 2 → T.IsLeaf t ∨ ∀ c, T.IsChild c t → c ∈ H) := Iff.rfl

theorem isRepSet_iff {s : V} {A : Set V} :
    T.IsRepSet s A ↔ T.IsTip A s ∧ T.IsRepTree s (T.upTree A s) := Iff.rfl

theorem isThin_iff {S : Set V} :
    T.IsThin S ↔ (∀ s ∈ S, T.IsInner s) ∧ ∃ i : Fin 4,
      (∀ s ∈ S, T.lvlParity s = i) ∧
      (∀ s ∈ S, s ≠ T.root → ∃ s', T.IsChild s' (T.parent s) ∧ s' ≠ s ∧ s' ∉ S) ∧
      (∀ s ∈ S, s ≠ T.root → T.parent s ≠ T.root →
        ∃ p', T.IsChild p' (T.parent (T.parent s)) ∧ p' ≠ T.parent s ∧
          ∀ c, T.IsChild c p' → c ∉ S) := Iff.rfl

theorem isFullyBranched_iff {B : Set V} {s : V} :
    T.IsFullyBranched B s ↔ T.IsInner s ∧ ∀ c, T.IsChild c s → ∃ b ∈ B, T.desc b c := Iff.rfl

theorem isSingleBranched_iff {B : Set V} {s : V} :
    T.IsSingleBranched B s ↔ T.IsInner s ∧ ∃! c, T.IsChild c s ∧ ∃ b ∈ B, T.desc b c := Iff.rfl

theorem isMissed_iff {B : Set V} {s : V} :
    T.IsMissed B s ↔ T.IsInner s ∧ ∀ b ∈ B, ¬ T.desc b s := Iff.rfl

theorem repCond14_iff {A B : Set V} {s : V} :
    T.RepCond14 A B s ↔
      B ⊆ A ∧ T.IsTip B s ∧
      (∀ t, T.desc t s → T.IsFullyBranched B t →
        ∀ c, T.IsChild c t → T.IsSingleBranched B c ∨ (T.IsLeaf c ∧ c ∈ B)) ∧
      (∀ t, T.desc t s → T.IsSingleBranched B t →
        ∃ c, T.IsChild c t ∧ (T.IsFullyBranched B c ∨ (T.IsLeaf c ∧ c ∈ B)) ∧
          ∀ c', T.IsChild c' t → c' ≠ c → T.IsMissed B c' ∨ (T.IsLeaf c' ∧ c' ∉ B)) := Iff.rfl

theorem repCond5_iff {A B : Set V} :
    T.RepCond5 A B ↔ ¬ ∃ B' s', B ⊂ B' ∧ T.RepCond14 A B' s' := Iff.rfl

theorem isThinPartition_iff {P : Fin 16 → Set V} :
    T.IsThinPartition P ↔ (∀ i : Fin 16, T.IsThin (P i)) ∧
      (∀ i j : Fin 16, i ≠ j → Disjoint (P i) (P j)) ∧
      (∀ v : V, T.IsInner v ↔ ∃ i : Fin 16, v ∈ P i) := Iff.rfl

/-! ### Helper Lemmas for Branching Trees -/

/-- In a tree where every inner node has at least two children, any child has a distinct sibling. -/
theorem exists_sibling_of_two_children
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card)
    {c p : V} (hc : T.IsChild c p) :
    ∃ c' : V, T.IsChild c' p ∧ c' ≠ c := by
  have hp : T.IsInner p := T.isInner_of_isChild hc
  have hcard : 1 < (T.children p).card := lt_of_lt_of_le (by decide) (h2 p hp)
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
  rw [T.mem_children] at ha hb
  by_cases hac : a = c
  · exact ⟨b, hb, hac ▸ hab.symm⟩
  · exact ⟨a, ha, hac⟩

/-- In a tree where every inner node has at least two children, no node is both fully-branched
and single-branched by the same set `B`. -/
theorem not_fully_and_single_of_two_children
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card)
    {B : Set V} {t : V} (hfull : T.IsFullyBranched B t) (hsing : T.IsSingleBranched B t) :
    False := by
  rcases hsing.2 with ⟨c, ⟨hc, _⟩, hcuniq⟩
  obtain ⟨c', hc', hne⟩ := T.exists_sibling_of_two_children h2 hc
  exact hne (hcuniq c' ⟨hc', hfull.2 c' hc'⟩)

/-- Every node in a representative tree `H` has a descendant leaf that belongs to `H`. -/
theorem exists_leaf_mem_of_isRepTree {s : V} {H : Set V} (hH : T.IsRepTree s H) :
    ∀ t ∈ H, ∃ l : V, T.IsLeaf l ∧ l ∈ H ∧ T.desc l t := by
  refine T.induction_children (P := fun t ↦ t ∈ H → ∃ l, T.IsLeaf l ∧ l ∈ H ∧ T.desc l t) ?_
  intro t ih ht
  by_cases hleaf : T.IsLeaf t
  · exact ⟨t, hleaf, ht, T.desc_refl t⟩
  · have hinner : T.IsInner t := T.isInner_iff.2 hleaf
    by_cases hpar : T.depth s % 2 = T.depth t % 2
    · rcases hH.2.1 t ht hpar with h | ⟨c, ⟨hc, hcH⟩, _⟩
      · exact (hleaf h).elim
      · obtain ⟨l, hl, hlH, hlc⟩ := ih c hc hcH
        exact ⟨l, hl, hlH, T.desc_trans hlc hc.desc⟩
    · rcases hH.2.2 t ht hpar with h | hall
      · exact (hleaf h).elim
      · obtain ⟨c, hc⟩ := T.isInner_iff_exists_child.1 hinner
        obtain ⟨l, hl, hlH, hlc⟩ := ih c hc (hall c hc)
        exact ⟨l, hl, hlH, T.desc_trans hlc hc.desc⟩

/-- If `s` is an inner node, `H` is a representative tree of `s` in a tree where every inner node
has at least two children, and `A = {l | T.IsLeaf l ∧ l ∈ H}`, then `s` is the tip of `A` and
`T.upTree A s = H`. -/
theorem isRepSet_leaves_of_isRepTree
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card)
    {s : V} (hs : T.IsInner s) {H : Set V} (hH : T.IsRepTree s H) :
    let A : Set V := {l : V | T.IsLeaf l ∧ l ∈ H}
    T.IsTip A s ∧ T.upTree A s = H := by
  intro A
  have hrt2 := hH.2.1 s hH.1.1 rfl
  rcases hrt2 with hleaf | ⟨t, ⟨htchild, htH⟩, htuniq⟩
  · exact (hs.not_isLeaf hleaf).elim
  have hA_sub : ∀ b ∈ A, T.desc b t := by
    intro b ⟨hbLeaf, hbH⟩
    have hbs : T.desc b s := hH.1.2.1 b hbH
    have hbne : b ≠ s := fun heq ↦ hs.not_isLeaf (heq ▸ hbLeaf)
    rcases T.exists_unique_child_of_properDesc (T.properDesc_iff.2 ⟨hbs, hbne⟩) with
      ⟨c, ⟨hc, hbc⟩, _⟩
    have hcH : c ∈ H := hH.1.2.2 b hbH c hbc hc.desc
    have hct : c = t := htuniq c ⟨hc, hcH⟩
    rwa [← hct]
  obtain ⟨l₀, hl₀leaf, hl₀H, _⟩ := T.exists_leaf_mem_of_isRepTree hH t htH
  have hAne : A.Nonempty := ⟨l₀, hl₀leaf, hl₀H⟩
  have hlca : T.lca A hAne = t := by
    apply T.lca_eq_of_spec hAne hA_sub
    intro y hy
    by_cases htleaf : T.IsLeaf t
    · exact hy t ⟨htleaf, htH⟩
    · have htinner : T.IsInner t := T.isInner_iff.2 htleaf
      have hpar : T.depth s % 2 ≠ T.depth t % 2 := by
        have hd := T.depth_of_isChild htchild
        omega
      rcases hH.2.2 t htH hpar with h | hall
      · exact (htleaf h).elim
      · have hcard : 1 < (T.children t).card := lt_of_lt_of_le (by decide) (h2 t htinner)
        obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.1 hcard
        rw [T.mem_children] at hc₁ hc₂
        obtain ⟨l₁, hl₁leaf, hl₁H, hl₁c₁⟩ := T.exists_leaf_mem_of_isRepTree hH c₁ (hall c₁ hc₁)
        obtain ⟨l₂, hl₂leaf, hl₂H, hl₂c₂⟩ := T.exists_leaf_mem_of_isRepTree hH c₂ (hall c₂ hc₂)
        have hl₁y : T.desc l₁ y := hy l₁ ⟨hl₁leaf, hl₁H⟩
        have hl₂y : T.desc l₂ y := hy l₂ ⟨hl₂leaf, hl₂H⟩
        rcases T.anc_total hl₁y (T.desc_trans hl₁c₁ hc₁.desc) with hyt | hty
        · by_cases hyeq : y = t
          · rw [hyeq]; exact T.desc_refl t
          · exfalso
            rcases T.exists_unique_child_of_properDesc (T.properDesc_iff.2 ⟨hyt, hyeq⟩) with
              ⟨c, ⟨hc, hyc⟩, _⟩
            have hc1eq : c = c₁ := by
              by_contra hne'
              exact T.not_desc_of_isChild_ne hc hc₁ hne' (T.desc_trans hl₁y hyc) hl₁c₁
            have hc2eq : c = c₂ := by
              by_contra hne'
              exact T.not_desc_of_isChild_ne hc hc₂ hne' (T.desc_trans hl₂y hyc) hl₂c₂
            exact hne (hc1eq.symm.trans hc2eq)
        · exact hty
  have htip : T.IsTip A s := T.isTip_iff.2 ⟨fun _ hb ↦ hb.1, hAne, hlca.symm ▸ htchild⟩
  refine ⟨htip, ?_⟩
  ext v
  rw [T.mem_upTree_iff]
  constructor
  · rintro ⟨hvs, b, ⟨_, hbH⟩, hbv⟩
    exact hH.1.2.2 b hbH v hbv hvs
  · intro hvH
    obtain ⟨l, hlLeaf, hlH, hlv⟩ := T.exists_leaf_mem_of_isRepTree hH v hvH
    exact ⟨hH.1.2.1 v hvH, l, ⟨hlLeaf, hlH⟩, hlv⟩

/-! ### Lemma `lem:disjointRepSets` (`main.tex:374-383`) -/

section DisjointRepSets

/-- Inductive construction of a representative tree `H_s` avoiding a forbidden set of parents
`P` using a child-selector `chooseChild` (`main.tex:380`). -/
private inductive BuiltRepTree (chooseChild : V → V) (s : V) : V → Prop
  | root : BuiltRepTree chooseChild s s
  | step_even {t : V} :
      BuiltRepTree chooseChild s t → T.IsInner t → T.depth s % 2 = T.depth t % 2 →
      BuiltRepTree chooseChild s (chooseChild t)
  | step_odd {t c : V} :
      BuiltRepTree chooseChild s t → T.IsInner t → T.depth s % 2 ≠ T.depth t % 2 →
      T.IsChild c t → BuiltRepTree chooseChild s c

private theorem builtRepTree_desc {chooseChild : V → V}
    (hchoose : ∀ t, T.IsInner t → T.IsChild (chooseChild t) t)
    {s v : V} (hv : T.BuiltRepTree chooseChild s v) : T.desc v s := by
  induction hv with
  | root => exact T.desc_refl s
  | step_even _ ht _ ih => exact T.desc_trans (hchoose _ ht).desc ih
  | step_odd _ _ _ hc ih => exact T.desc_trans hc.desc ih

private theorem builtRepTree_closed_upwards {chooseChild : V → V}
    (hchoose : ∀ t, T.IsInner t → T.IsChild (chooseChild t) t)
    {s u : V} (hu : T.BuiltRepTree chooseChild s u) :
    ∀ v, T.desc u v → T.desc v s → T.BuiltRepTree chooseChild s v := by
  induction hu with
  | root =>
    intro v hsv hvs
    rw [T.desc_antisymm hvs hsv]
    exact BuiltRepTree.root
  | @step_even t ht hinner hpar ih =>
    intro v hcv hvs
    have hchild : T.IsChild (chooseChild t) t := hchoose t hinner
    rcases T.anc_total hchild.desc hcv with htv | hvt
    · exact ih v htv hvs
    · rcases hchild.between hcv hvt with rfl | rfl
      · exact BuiltRepTree.step_even ht hinner hpar
      · exact ht
  | @step_odd t c ht hinner hpar hc ih =>
    intro v hcv hvs
    rcases T.anc_total hc.desc hcv with htv | hvt
    · exact ih v htv hvs
    · rcases hc.between hcv hvt with rfl | rfl
      · exact BuiltRepTree.step_odd ht hinner hpar hc
      · exact ht

private theorem builtRepTree_isRepTree {chooseChild : V → V}
    (hchoose : ∀ t, T.IsInner t → T.IsChild (chooseChild t) t) (s : V) :
    T.IsRepTree s {v | T.BuiltRepTree chooseChild s v} := by
  refine ⟨⟨BuiltRepTree.root, fun v hv ↦ T.builtRepTree_desc hchoose hv,
      fun u hu v huv hvs ↦ T.builtRepTree_closed_upwards hchoose hu v huv hvs⟩, ?_, ?_⟩
  · intro t ht hpar
    by_cases hleaf : T.IsLeaf t
    · exact Or.inl hleaf
    · have hinner : T.IsInner t := T.isInner_iff.2 hleaf
      right
      refine ⟨chooseChild t, ⟨hchoose t hinner, BuiltRepTree.step_even ht hinner hpar⟩, ?_⟩
      rintro c ⟨hc, hcH⟩
      cases hcH with
      | root =>
        exfalso
        have hts : T.desc t s := T.builtRepTree_desc hchoose ht
        exact hc.ne (T.desc_antisymm hc.desc hts)
      | @step_even t' ht' hinner' hpar' =>
        have hteq : t' = t := T.isChild_unique_parent (hchoose t' hinner') hc
        subst hteq
        rfl
      | @step_odd t' _ ht' hinner' hpar' hc' =>
        have hteq : t' = t := T.isChild_unique_parent hc' hc
        subst hteq
        exact (hpar' hpar).elim
  · intro t ht hpar
    by_cases hleaf : T.IsLeaf t
    · exact Or.inl hleaf
    · have hinner : T.IsInner t := T.isInner_iff.2 hleaf
      right
      intro c hc
      exact BuiltRepTree.step_odd ht hinner hpar hc

/-- **Lemma** (`\label{lem:disjointRepSets}`, `main.tex:374-383`):
for any thin set `S ⊆ V(T) \ L` (in a tree where every inner node has at least two children),
there exist representative sets `(A_s)_{s ∈ S}` whose up-trees `H_{A_s}^↑` are pairwise disjoint. -/
theorem lem_disjointRepSets_of_two_children
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card)
    {S : Set V} (hS : T.IsThin S) :
    ∃ A : V → Set V,
      (∀ s ∈ S, T.IsRepSet s (A s)) ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint (T.upTree (A s₁) s₁) (T.upTree (A s₂) s₂)) := by
  classical
  rcases hS with ⟨hSinner, i, hSmod, _, hTS3⟩
  let P : Set V := {p : V | ∃ s' ∈ S, s' ≠ T.root ∧ p = T.parent s'}
  have hPmod : ∀ p ∈ P, (T.depth p + 1) % 4 = i.1 := by
    rintro p ⟨s', hs'S, hs'r, rfl⟩
    have hdp : T.depth s' = T.depth (T.parent s') + 1 := T.depth_of_isChild (T.isChild_parent hs'r)
    have hmod : T.depth s' % 4 = i.1 := by
      rw [← T.lvlParity_val]
      exact congrArg Fin.val (hSmod s' hs'S)
    omega
  let chooseChild : V → V := fun t ↦
    if h : ∃ c, T.IsChild c t ∧ c ∉ P then h.choose
    else if h' : ∃ c, T.IsChild c t then h'.choose
    else t
  have hchoose_child : ∀ t, T.IsInner t → T.IsChild (chooseChild t) t := by
    intro t ht
    simp only [chooseChild]
    split_ifs with h1 h2'
    · exact h1.choose_spec.1
    · exact h2'.choose_spec
    · exact (h2' (T.isInner_iff_exists_child.1 ht)).elim
  have hchoose_notP : ∀ t, (∃ c, T.IsChild c t ∧ c ∉ P) → chooseChild t ∉ P := by
    intro t h
    simp only [chooseChild, h, ↓reduceDIte]
    exact h.choose_spec.2
  have havoid : ∀ s ∈ S, ∀ v, T.BuiltRepTree chooseChild s v → v ∉ P := by
    intro s hs v hv
    have hsmod : T.depth s % 4 = i.1 := by
      rw [← T.lvlParity_val]
      exact congrArg Fin.val (hSmod s hs)
    induction hv with
    | root =>
      intro hsP
      have := hPmod s hsP
      omega
    | @step_even t ht hinner hpar _ =>
      have hdt_mod : T.depth t % 4 = i.1 ∨ T.depth t % 4 = (i.1 + 2) % 4 := by
        have := i.2
        omega
      rcases hdt_mod with hcase0 | hcase2
      · intro hcP
        have hdc : T.depth (chooseChild t) = T.depth t + 1 :=
          T.depth_of_isChild (hchoose_child t hinner)
        have := hPmod _ hcP
        have := i.2
        omega
      · apply hchoose_notP
        obtain ⟨c₀, hc₀⟩ := T.isInner_iff_exists_child.1 hinner
        by_cases hc₀P : c₀ ∈ P
        · rcases hc₀P with ⟨s', hs'S, hs'r, hc₀eq⟩
          have hc₀par : T.parent s' = c₀ := hc₀eq.symm
          have hpc₀ : T.parent c₀ = t := T.parent_eq_of_isChild hc₀
          have hc₀nr : c₀ ≠ T.root := by
            intro hroot
            have hdc₀ := T.depth_of_isChild hc₀
            rw [hroot, T.depth_root] at hdc₀
            omega
          have hps'nr : T.parent s' ≠ T.root := hc₀par.symm ▸ hc₀nr
          obtain ⟨p', hp'child, _, hp'noS⟩ := hTS3 s' hs'S hs'r hps'nr
          rw [hc₀par, hpc₀] at hp'child
          refine ⟨p', hp'child, ?_⟩
          rintro ⟨s'', hs''S, hs''r, hp'eq⟩
          exact hp'noS s'' (hp'eq ▸ T.isChild_parent hs''r) hs''S
        · exact ⟨c₀, hc₀, hc₀P⟩
    | @step_odd t c ht hinner hpar hc _ =>
      intro hcP
      have hdc : T.depth c = T.depth t + 1 := T.depth_of_isChild hc
      have hdt_mod : T.depth t % 4 = (i.1 + 1) % 4 ∨ T.depth t % 4 = (i.1 + 3) % 4 := by
        have := i.2
        omega
      have hcmod := hPmod c hcP
      have := i.2
      omega
  let A : V → Set V := fun s ↦ {l : V | T.IsLeaf l ∧ T.BuiltRepTree chooseChild s l}
  have hrep_eq : ∀ s ∈ S,
      T.IsTip (A s) s ∧ T.upTree (A s) s = {v | T.BuiltRepTree chooseChild s v} := by
    intro s hs
    exact T.isRepSet_leaves_of_isRepTree h2 (hSinner s hs)
      (T.builtRepTree_isRepTree hchoose_child s)
  refine ⟨A, ?_, ?_⟩
  · intro s hs
    rcases hrep_eq s hs with ⟨htip, hup⟩
    exact ⟨htip, hup.symm ▸ T.builtRepTree_isRepTree hchoose_child s⟩
  · intro s₁ hs₁ s₂ hs₂ hne
    rw [(hrep_eq s₁ hs₁).2, (hrep_eq s₂ hs₂).2, Set.disjoint_left]
    intro v hv₁ hv₂
    have h1 : T.desc v s₁ := T.builtRepTree_desc hchoose_child hv₁
    have h2' : T.desc v s₂ := T.builtRepTree_desc hchoose_child hv₂
    rcases T.anc_total h1 h2' with h12 | h21
    · have hs₁r : s₁ ≠ T.root := by
        intro hroot
        subst hroot
        exact hne (T.desc_antisymm h12 (T.desc_root s₂))
      have hp₁child : T.IsChild s₁ (T.parent s₁) := T.isChild_parent hs₁r
      have hp₁desc : T.desc (T.parent s₁) s₂ := by
        rcases T.anc_total hp₁child.desc h12 with hps | hsp
        · exact hps
        · rcases hp₁child.between h12 hsp with rfl | h
          · exact (hne rfl).elim
          · exact h ▸ T.desc_refl _
      have hp₁H₂ : T.BuiltRepTree chooseChild s₂ (T.parent s₁) :=
        T.builtRepTree_closed_upwards hchoose_child hv₂ (T.parent s₁)
          (T.desc_trans h1 hp₁child.desc) hp₁desc
      exact havoid s₂ hs₂ (T.parent s₁) hp₁H₂ ⟨s₁, hs₁, hs₁r, rfl⟩
    · have hs₂r : s₂ ≠ T.root := by
        intro hroot
        subst hroot
        exact hne (T.desc_antisymm (T.desc_root s₁) h21)
      have hp₂child : T.IsChild s₂ (T.parent s₂) := T.isChild_parent hs₂r
      have hp₂desc : T.desc (T.parent s₂) s₁ := by
        rcases T.anc_total hp₂child.desc h21 with hps | hsp
        · exact hps
        · rcases hp₂child.between h21 hsp with rfl | h
          · exact (hne rfl).elim
          · exact h ▸ T.desc_refl _
      have hp₂H₁ : T.BuiltRepTree chooseChild s₁ (T.parent s₂) :=
        T.builtRepTree_closed_upwards hchoose_child hv₁ (T.parent s₂)
          (T.desc_trans h2' hp₂child.desc) hp₂desc
      exact havoid s₁ hs₁ (T.parent s₂) hp₂H₁ ⟨s₂, hs₂, hs₂r, rfl⟩

end DisjointRepSets

/-! ### Claims 1–3 and Lemma `lem:uniqueRepSets` (`main.tex:388-445`) -/

/-- **Claim 1** (`\label{claim:prop(i)-(iv)}`, `main.tex:401-409`):
for every `s ∈ S`, the representative set `A_s` and node `s` satisfy conditions `(i)`–`(iv)`. -/
theorem claim_prop_i_iv
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card)
    {S : Set V} {A : V → Set V}
    (hrep : ∀ s ∈ S, T.IsRepSet s (A s)) {s : V} (hs : s ∈ S) :
    T.RepCond14 (⋃ s' ∈ S, A s') (A s) s := by
  have hAs := hrep s hs
  have hsub : A s ⊆ ⋃ s' ∈ S, A s' := Set.subset_biUnion_of_mem hs
  have hmem_up_iff : ∀ t, T.desc t s → (t ∈ T.upTree (A s) s ↔ ∃ b ∈ A s, T.desc b t) := by
    intro t hts
    rw [T.mem_upTree_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hts, h⟩⟩
  have hsingle_of_even : ∀ t ∈ T.upTree (A s) s, T.IsInner t →
      T.depth s % 2 = T.depth t % 2 → T.IsSingleBranched (A s) t := by
    intro t ht hinner hpar
    rcases hAs.2.2.1 t ht hpar with hleaf | ⟨c, ⟨hc, hcH⟩, hcuniq⟩
    · exact (hinner.not_isLeaf hleaf).elim
    · refine ⟨hinner, c, ⟨hc, ?_⟩, ?_⟩
      · exact (hmem_up_iff c (T.desc_trans hc.desc (hAs.2.1.2.1 t ht))).1 hcH
      · rintro c' ⟨hc', hb⟩
        have hc'H : c' ∈ T.upTree (A s) s :=
          (hmem_up_iff c' (T.desc_trans hc'.desc (hAs.2.1.2.1 t ht))).2 hb
        exact hcuniq c' ⟨hc', hc'H⟩
  have hfully_of_odd : ∀ t ∈ T.upTree (A s) s, T.IsInner t →
      T.depth s % 2 ≠ T.depth t % 2 → T.IsFullyBranched (A s) t := by
    intro t ht hinner hpar
    rcases hAs.2.2.2 t ht hpar with hleaf | hall
    · exact (hinner.not_isLeaf hleaf).elim
    · refine ⟨hinner, fun c hc ↦ ?_⟩
      exact (hmem_up_iff c (T.desc_trans hc.desc (hAs.2.1.2.1 t ht))).1 (hall c hc)
  refine ⟨hsub, hAs.1, ?_, ?_⟩
  · intro t hts hfull c hc
    have htH : t ∈ T.upTree (A s) s := by
      obtain ⟨c₀, hc₀⟩ := T.isInner_iff_exists_child.1 hfull.1
      obtain ⟨b, hb, hbc₀⟩ := hfull.2 c₀ hc₀
      exact T.mem_upTree_iff.2 ⟨hts, b, hb, T.desc_trans hbc₀ hc₀.desc⟩
    have hcH : c ∈ T.upTree (A s) s :=
      (hmem_up_iff c (T.desc_trans hc.desc hts)).2 (hfull.2 c hc)
    by_cases hcleaf : T.IsLeaf c
    · exact Or.inr ⟨hcleaf, T.mem_of_isLeaf_mem_upTree hcleaf hcH⟩
    · have hcinner : T.IsInner c := T.isInner_iff.2 hcleaf
      left
      have hpar_t : T.depth s % 2 ≠ T.depth t % 2 := by
        intro heq
        exact T.not_fully_and_single_of_two_children h2 hfull
          (hsingle_of_even t htH hfull.1 heq)
      have hpar_c : T.depth s % 2 = T.depth c % 2 := by
        have hdc := T.depth_of_isChild hc
        omega
      exact hsingle_of_even c hcH hcinner hpar_c
  · intro t hts hsing
    rcases hsing.2 with ⟨c, ⟨hc, hbc⟩, hcuniq⟩
    have htH : t ∈ T.upTree (A s) s := by
      rcases hbc with ⟨b, hb, hbc'⟩
      exact T.mem_upTree_iff.2 ⟨hts, b, hb, T.desc_trans hbc' hc.desc⟩
    have hcH : c ∈ T.upTree (A s) s :=
      (hmem_up_iff c (T.desc_trans hc.desc hts)).2 hbc
    have hpar_t : T.depth s % 2 = T.depth t % 2 := by
      by_contra hne
      exact T.not_fully_and_single_of_two_children h2
        (hfully_of_odd t htH hsing.1 hne) hsing
    have hpar_c : T.depth s % 2 ≠ T.depth c % 2 := by
      have hdc := T.depth_of_isChild hc
      omega
    refine ⟨c, hc, ?_, ?_⟩
    · by_cases hcleaf : T.IsLeaf c
      · exact Or.inr ⟨hcleaf, T.mem_of_isLeaf_mem_upTree hcleaf hcH⟩
      · exact Or.inl (hfully_of_odd c hcH (T.isInner_iff.2 hcleaf) hpar_c)
    · intro c' hc' hne
      have hno : ∀ b ∈ A s, ¬ T.desc b c' := by
        intro b hb hbc'
        exact hne (hcuniq c' ⟨hc', b, hb, hbc'⟩)
      by_cases hc'leaf : T.IsLeaf c'
      · exact Or.inr ⟨hc'leaf, fun hc'A ↦ hno c' hc'A (T.desc_refl c')⟩
      · exact Or.inl ⟨T.isInner_iff.2 hc'leaf, hno⟩

/-- **Claim 2** (`\label{claim:forestProp}`, `main.tex:412-420`):
the upwards forest `F^↑ = ⋃_{s ∈ S} H_{A_s}^↑` is an induced subgraph of `T` with connected
components `H_{A_s}^↑` (`s ∈ S`): no tree edge `(v, u)` (`IsChild v u`) joins nodes from
distinct components `H_{A_s}^↑`, `H_{A_{u'}}^↑`. -/
theorem claim_forestProp {S : Set V} {A : V → Set V}
    (hS : T.IsThin S)
    (hrep : ∀ s ∈ S, T.IsRepSet s (A s))
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      Disjoint (T.upTree (A s₁) s₁) (T.upTree (A s₂) s₂)) :
    ∀ {u v : V}, T.IsChild v u →
      ∀ s₁ ∈ S, u ∈ T.upTree (A s₁) s₁ →
      ∀ s₂ ∈ S, v ∈ T.upTree (A s₂) s₂ → s₁ = s₂ := by
  rcases hS with ⟨_, i, hSmod, _, _⟩
  intro u v hvu s₁ hs₁ hu s₂ hs₂ hv
  by_contra hne
  have hv_eq_s₂ : v = s₂ := by
    have hvs₂ : T.desc v s₂ := T.desc_of_mem_upTree hv
    by_contra hvne
    have hu_desc_s₂ : T.desc u s₂ := by
      rcases T.anc_total hvu.desc hvs₂ with hus | hsu
      · exact hus
      · rcases hvu.between hvs₂ hsu with h | h
        · exact (hvne h.symm).elim
        · exact h ▸ T.desc_refl u
    have huH₂ : u ∈ T.upTree (A s₂) s₂ :=
      T.upTree_closed_upwards hv hvu.desc hu_desc_s₂
    exact Set.disjoint_left.1 (hdisj s₁ hs₁ s₂ hs₂ hne) hu huH₂
  subst hv_eq_s₂
  have hmod₁ : T.depth s₁ % 4 = i.1 := by
    rw [← T.lvlParity_val]; exact congrArg Fin.val (hSmod s₁ hs₁)
  have hmod₂ : T.depth v % 4 = i.1 := by
    rw [← T.lvlParity_val]; exact congrArg Fin.val (hSmod v hs₂)
  have hdv : T.depth v = T.depth u + 1 := T.depth_of_isChild hvu
  have hpar : T.depth s₁ % 2 ≠ T.depth u % 2 := by omega
  rcases (hrep s₁ hs₁).2.2.2 u hu hpar with huleaf | hall
  · exact (T.isInner_of_isChild hvu).not_isLeaf huleaf
  · exact Set.disjoint_left.1 (hdisj s₁ hs₁ v hs₂ hne) (hall v hvu) hv

/-- Corollary of Claim 2: the parent of any non-root `s ∈ S` does not lie in `F^↑`. -/
theorem parent_notMem_upwardsForest {S : Set V} {A : V → Set V}
    (hS : T.IsThin S)
    (hrep : ∀ s ∈ S, T.IsRepSet s (A s))
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      Disjoint (T.upTree (A s₁) s₁) (T.upTree (A s₂) s₂))
    {s : V} (hs : s ∈ S) (hsr : s ≠ T.root) :
    T.parent s ∉ T.upwardsForest S A := by
  intro hpF
  rcases Set.mem_iUnion₂.1 hpF with ⟨s₁, hs₁, hpH₁⟩
  have hchild : T.IsChild s (T.parent s) := T.isChild_parent hsr
  have hsH : s ∈ T.upTree (A s) s := T.root_mem_upTree (hrep s hs).1
  have heq : s₁ = s := T.claim_forestProp hS hrep hdisj hchild s₁ hs₁ hpH₁ s hs hsH
  rw [heq] at hpH₁
  have hpdesc : T.desc (T.parent s) s := T.desc_of_mem_upTree hpH₁
  exact hchild.ne (T.desc_antisymm hchild.desc hpdesc)

/-- Corollary of Claim 2: any nonempty rooted subtree `K` contained in `F^↑` lies entirely inside
a single component `H_{A_s}^↑` (`s ∈ S`). -/
theorem subtree_subset_component_of_subset_upwardsForest {S : Set V} {A : V → Set V}
    (hS : T.IsThin S)
    (hrep : ∀ s ∈ S, T.IsRepSet s (A s))
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      Disjoint (T.upTree (A s₁) s₁) (T.upTree (A s₂) s₂))
    {K : Set V} {r : V} (hK : T.IsSubtree K r) (hKF : K ⊆ T.upwardsForest S A) :
    ∃ s ∈ S, K ⊆ T.upTree (A s) s := by
  rcases Set.mem_iUnion₂.1 (hKF hK.1) with ⟨s, hs, hrH⟩
  refine ⟨s, hs, ?_⟩
  have hstep : ∀ d : ℕ, ∀ v ∈ K, T.depth v - T.depth r = d → v ∈ T.upTree (A s) s := by
    intro d
    induction d with
    | zero =>
      intro v hv hd
      have hvr : T.desc v r := hK.2.1 v hv
      by_cases hveq : v = r
      · rwa [hveq]
      · exfalso
        have hlt : T.depth r < T.depth v :=
          T.depth_lt_of_properDesc (T.properDesc_iff.2 ⟨hvr, hveq⟩)
        omega
    | succ d ih =>
      intro v hv hd
      have hvr : T.desc v r := hK.2.1 v hv
      have hvne : v ≠ r := by
        intro h; rw [h] at hd; omega
      have hvnr : v ≠ T.root := by
        intro h
        subst h
        exact hvne (T.desc_antisymm (T.desc_root r) hvr).symm
      have hc : T.IsChild v (T.parent v) := T.isChild_parent hvnr
      have hpr : T.desc (T.parent v) r := by
        rcases T.anc_total hc.desc hvr with h | h
        · exact h
        · rcases hc.between hvr h with h' | h'
          · exact (hvne h'.symm).elim
          · exact h' ▸ T.desc_refl (T.parent v)
      have hpK : T.parent v ∈ K := hK.2.2 v hv (T.parent v) hc.desc hpr
      have hdv : T.depth v = T.depth (T.parent v) + 1 := T.depth_of_isChild hc
      have hle : T.depth r ≤ T.depth (T.parent v) := T.depth_le_of_desc hpr
      have hpH : T.parent v ∈ T.upTree (A s) s := ih (T.parent v) hpK (by omega)
      rcases Set.mem_iUnion₂.1 (hKF hv) with ⟨s', hs', hvH'⟩
      have heq : s = s' := T.claim_forestProp hS hrep hdisj hc s hs hpH s' hs' hvH'
      rwa [heq]
  intro v hv
  exact hstep (T.depth v - T.depth r) v hv rfl

/-- Auxiliary parity lemma along the path from tip `s` down to any inner node `t ∈ H_B^↑`
under conditions `(i)`–`(iv)`. -/
private theorem branching_parity_of_repCond14
    {A B : Set V} {s : V} (hcond : T.RepCond14 A B s) :
    ∀ t ∈ T.upTree B s, T.IsInner t →
      (T.depth t - T.depth s) % 2 = 0 ∧ T.IsSingleBranched B t ∨
      (T.depth t - T.depth s) % 2 = 1 ∧ T.IsFullyBranched B t := by
  have htip := hcond.2.1
  have hBne : B.Nonempty := htip.nonempty
  have hlcaChild : T.IsChild (T.lca B hBne) s := htip.isChild_lca
  have hs_single : T.IsSingleBranched B s := by
    refine ⟨T.isInner_of_isChild hlcaChild, T.lca B hBne, ⟨hlcaChild, ?_⟩, ?_⟩
    · have ⟨b, hb⟩ := hBne
      exact ⟨b, hb, T.desc_lca hBne hb⟩
    · rintro c' ⟨hc', b, hb, hbc'⟩
      by_contra hne
      exact T.not_desc_of_isChild_ne hc' hlcaChild hne hbc' (T.desc_lca hBne hb)
  have hmain : ∀ d : ℕ, ∀ t ∈ T.upTree B s, T.IsInner t → T.depth t - T.depth s = d →
      (d % 2 = 0 ∧ T.IsSingleBranched B t) ∨ (d % 2 = 1 ∧ T.IsFullyBranched B t) := by
    intro d
    induction d with
    | zero =>
      intro t ht hinner hd
      have hts : T.desc t s := T.desc_of_mem_upTree ht
      have hteq : t = s := by
        by_contra hne
        have hlt := T.depth_lt_of_properDesc (T.properDesc_iff.2 ⟨hts, hne⟩)
        omega
      subst hteq
      exact Or.inl ⟨rfl, hs_single⟩
    | succ d ih =>
      intro t ht hinner hd
      have hts : T.desc t s := T.desc_of_mem_upTree ht
      have htne : t ≠ s := by
        intro h; rw [h] at hd; omega
      have htnr : t ≠ T.root := by
        intro h
        subst h
        exact htne (T.desc_antisymm (T.desc_root s) hts).symm
      have hc : T.IsChild t (T.parent t) := T.isChild_parent htnr
      have hps : T.desc (T.parent t) s := by
        rcases T.anc_total hc.desc hts with h | h
        · exact h
        · rcases hc.between hts h with h' | h'
          · exact (htne h'.symm).elim
          · exact h' ▸ T.desc_refl (T.parent t)
      have hpH : T.parent t ∈ T.upTree B s := T.upTree_closed_upwards ht hc.desc hps
      have hpInner : T.IsInner (T.parent t) := T.isInner_of_isChild hc
      have hdt : T.depth t = T.depth (T.parent t) + 1 := T.depth_of_isChild hc
      have hle : T.depth s ≤ T.depth (T.parent t) := T.depth_le_of_desc hps
      rcases ih (T.parent t) hpH hpInner (by omega) with ⟨hd0, hpsing⟩ | ⟨hd1, hpfull⟩
      · right
        refine ⟨by omega, ?_⟩
        rcases hcond.2.2.2 (T.parent t) hps hpsing with ⟨c, hcchild, hcfull_or_leaf, hothers⟩
        have hteqc : t = c := by
          by_contra hne
          rcases hothers t hc hne with hmiss | ⟨htleaf, _⟩
          · rcases T.exists_mem_of_mem_upTree ht with ⟨b, hb, hbt⟩
            exact hmiss.2 b hb hbt
          · exact hinner.not_isLeaf htleaf
        subst hteqc
        rcases hcfull_or_leaf with hfull | ⟨htleaf, _⟩
        · exact hfull
        · exact (hinner.not_isLeaf htleaf).elim
      · left
        refine ⟨by omega, ?_⟩
        rcases hcond.2.2.1 (T.parent t) hps hpfull t hc with hsing | ⟨htleaf, _⟩
        · exact hsing
        · exact (hinner.not_isLeaf htleaf).elim
  intro t ht hinner
  exact hmain (T.depth t - T.depth s) t ht hinner rfl

/-- **Claim 3** (`\label{claim:subtreeOfUpwardsForest}`, `main.tex:423-440`):
for any set `B` and its tip `s` satisfying `(i)`–`(iv)`, the up-tree `H_B^↑` is contained in
`F^↑ = ⋃_{w ∈ S} H_{A_w}^↑`. -/
theorem claim_subtreeOfUpwardsForest
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card)
    {S : Set V} {A : V → Set V}
    (hS : T.IsThin S)
    (hrep : ∀ s ∈ S, T.IsRepSet s (A s))
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      Disjoint (T.upTree (A s₁) s₁) (T.upTree (A s₂) s₂))
    {B : Set V} {s : V} (hcond : T.RepCond14 (⋃ w ∈ S, A w) B s) :
    T.upTree B s ⊆ T.upwardsForest S A := by
  classical
  by_contra hnot
  rw [Set.not_subset] at hnot
  let Bad : Finset V := Finset.univ.filter fun v ↦ v ∈ T.upTree B s ∧ v ∉ T.upwardsForest S A
  have hBad : Bad.Nonempty := by
    rcases hnot with ⟨v, hvH, hvF⟩
    exact ⟨v, by simp [Bad, hvH, hvF]⟩
  obtain ⟨t, htBad, htmax⟩ := Bad.exists_max_image T.depth hBad
  have htH : t ∈ T.upTree B s := (by simpa [Bad] using htBad : _ ∧ _).1
  have htF : t ∉ T.upwardsForest S A := (by simpa [Bad] using htBad : _ ∧ _).2
  have htInner : T.IsInner t := by
    rw [T.isInner_iff]
    intro htleaf
    have htB : t ∈ B := T.mem_of_isLeaf_mem_upTree htleaf htH
    rcases Set.mem_iUnion₂.1 (hcond.1 htB) with ⟨w, hwS, htw⟩
    exact htF (Set.mem_iUnion₂.2 ⟨w, hwS, T.subset_upTree (hrep w hwS).1 htw⟩)
  have hstar : ∀ u ∈ B, T.desc u t →
      ∃ t', T.IsChild t' t ∧ T.desc u t' ∧ t' ∈ S ∧ u ∈ A t' := by
    intro u huB hut
    rcases Set.mem_iUnion₂.1 (hcond.1 huB) with ⟨w, hwS, huw⟩
    have huwDesc : T.desc u w := T.desc_of_mem_upTree (T.subset_upTree (hrep w hwS).1 huw)
    have hw_pdesc_t : T.ProperDesc w t := by
      rcases T.anc_total hut huwDesc with htw | hwt
      · exfalso
        have htHw : t ∈ T.upTree (A w) w :=
          T.upTree_closed_upwards (T.subset_upTree (hrep w hwS).1 huw) hut htw
        exact htF (Set.mem_iUnion₂.2 ⟨w, hwS, htHw⟩)
      · refine T.properDesc_iff.2 ⟨hwt, ?_⟩
        intro hweq
        subst hweq
        exact htF (Set.mem_iUnion₂.2 ⟨w, hwS, T.root_mem_upTree (hrep w hwS).1⟩)
    have hwnr : w ≠ T.root := by
      intro h
      rw [h] at hw_pdesc_t
      exact hw_pdesc_t.ne (T.desc_antisymm hw_pdesc_t.desc (T.desc_root t))
    have hwchild : T.IsChild w (T.parent w) := T.isChild_parent hwnr
    have hpdesc_t : T.desc (T.parent w) t := by
      rcases T.anc_total hwchild.desc hw_pdesc_t.desc with h | h
      · exact h
      · rcases hwchild.between hw_pdesc_t.desc h with h' | h'
        · exact (hw_pdesc_t.ne h'.symm).elim
        · exact h' ▸ T.desc_refl (T.parent w)
    have hpH : T.parent w ∈ T.upTree B s :=
      T.mem_upTree_iff.2 ⟨T.desc_trans hpdesc_t (T.desc_of_mem_upTree htH),
        u, huB, T.desc_trans huwDesc hwchild.desc⟩
    have hpF : T.parent w ∉ T.upwardsForest S A :=
      T.parent_notMem_upwardsForest hS hrep hdisj hwS hwnr
    have hpBad : T.parent w ∈ Bad := by simp [Bad, hpH, hpF]
    have hpeqt : T.parent w = t := by
      by_contra hne
      have hlt : T.depth t < T.depth (T.parent w) :=
        T.depth_lt_of_properDesc (T.properDesc_iff.2 ⟨hpdesc_t, hne⟩)
      exact not_lt_of_ge (htmax (T.parent w) hpBad) hlt
    exact ⟨w, hpeqt ▸ hwchild, huwDesc, hwS, huw⟩
  rcases T.branching_parity_of_repCond14 hcond t htH htInner with
    ⟨_, htsing⟩ | ⟨_, htfull⟩
  · rcases hcond.2.2.2 t (T.desc_of_mem_upTree htH) htsing with
      ⟨t', ht'child, ht'full_or_leaf, _⟩
    have ht'_has_b : ∃ u ∈ B, T.desc u t' := by
      rcases ht'full_or_leaf with ht'full | ⟨_, ht'B⟩
      · obtain ⟨c₀, hc₀⟩ := T.isInner_iff_exists_child.1 ht'full.1
        obtain ⟨u, huB, huc₀⟩ := ht'full.2 c₀ hc₀
        exact ⟨u, huB, T.desc_trans huc₀ hc₀.desc⟩
      · exact ⟨t', ht'B, T.desc_refl t'⟩
    obtain ⟨u₀, hu₀B, hu₀t'⟩ := ht'_has_b
    obtain ⟨w, hwchild, hu₀w, hwS, _⟩ := hstar u₀ hu₀B (T.desc_trans hu₀t' ht'child.desc)
    have ht'eqw : t' = w := by
      by_contra hne
      exact T.not_desc_of_isChild_ne ht'child hwchild hne hu₀t' hu₀w
    subst ht'eqw
    have ht'inner : T.IsInner t' := hS.1 t' hwS
    have ht'full : T.IsFullyBranched B t' := by
      rcases ht'full_or_leaf with h | ⟨hleaf, _⟩
      · exact h
      · exact (ht'inner.not_isLeaf hleaf).elim
    have hrt2 := (hrep t' hwS).2.2.1 t' (T.root_mem_upTree (hrep t' hwS).1) rfl
    rcases hrt2 with hleaf | ⟨c₀, ⟨hc₀, _⟩, hc₀uniq⟩
    · exact ht'inner.not_isLeaf hleaf
    · obtain ⟨t'', ht''child, ht''ne⟩ := T.exists_sibling_of_two_children h2 hc₀
      obtain ⟨u, huB, hut''⟩ := ht'full.2 t'' ht''child
      obtain ⟨w', hw'child, huw', _, huAw'⟩ :=
        hstar u huB (T.desc_trans (T.desc_trans hut'' ht''child.desc) ht'child.desc)
      have hw'eq : w' = t' := by
        by_contra hne
        exact T.not_desc_of_isChild_ne hw'child ht'child hne huw'
          (T.desc_trans hut'' ht''child.desc)
      rw [hw'eq] at huAw'
      have ht''H : t'' ∈ T.upTree (A t') t' :=
        T.mem_upTree_iff.2 ⟨ht''child.desc, u, huAw', hut''⟩
      exact ht''ne (hc₀uniq t'' ⟨ht''child, ht''H⟩)
  · have hallS : ∀ c, T.IsChild c t → c ∈ S := by
      intro c hc
      obtain ⟨u, huB, huc⟩ := htfull.2 c hc
      obtain ⟨w, hwchild, huw, hwS, _⟩ := hstar u huB (T.desc_trans huc hc.desc)
      have hceqw : c = w := by
        by_contra hne
        exact T.not_desc_of_isChild_ne hc hwchild hne huc huw
      exact hceqw ▸ hwS
    obtain ⟨c₀, hc₀⟩ := T.isInner_iff_exists_child.1 htInner
    have hc₀S : c₀ ∈ S := hallS c₀ hc₀
    have hc₀nr : c₀ ≠ T.root := by
      intro h
      have hd := T.depth_of_isChild hc₀
      rw [h, T.depth_root] at hd
      omega
    rcases hS.2 with ⟨_, _, hTS2, _⟩
    obtain ⟨c', hc'child, _, hc'notS⟩ := hTS2 c₀ hc₀S hc₀nr
    rw [T.parent_eq_of_isChild hc₀] at hc'child
    exact hc'notS (hallS c' hc'child)

/-- **Lemma** (`\label{lem:uniqueRepSets}`, `main.tex:388-445`):
let `S` be a thin set, `(A_s)_{s ∈ S}` representative sets with pairwise disjoint up-trees, and
`A = ⋃_{s ∈ S} A_s`. Then for any `B ⊆ L` and any node `s` of `T`,
`s ∈ S ∧ B = A_s` holds if and only if `(B, s)` satisfies conditions `(i)`–`(v)`. -/
theorem lem_uniqueRepSets_of_two_children
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card)
    {S : Set V} {A : V → Set V}
    (hS : T.IsThin S)
    (hrep : ∀ s ∈ S, T.IsRepSet s (A s))
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      Disjoint (T.upTree (A s₁) s₁) (T.upTree (A s₂) s₂))
    (B : Set V) (s : V) :
    (s ∈ S ∧ B = A s) ↔
      T.RepCond14 (⋃ w ∈ S, A w) B s ∧ T.RepCond5 (⋃ w ∈ S, A w) B := by
  constructor
  · rintro ⟨hsS, rfl⟩
    refine ⟨T.claim_prop_i_iv h2 hrep hsS, ?_⟩
    rintro ⟨B', s', hssub, hcond'⟩
    have hsubF : T.upTree B' s' ⊆ T.upwardsForest S A :=
      T.claim_subtreeOfUpwardsForest h2 hS hrep hdisj hcond'
    have hKsub : T.IsSubtree (T.upTree B' s') s' :=
      ⟨T.root_mem_upTree hcond'.2.1, fun _ hv ↦ T.desc_of_mem_upTree hv,
        fun _ hu v huv hvs ↦ T.upTree_closed_upwards hu huv hvs⟩
    obtain ⟨w, hwS, hsubw⟩ :=
      T.subtree_subset_component_of_subset_upwardsForest hS hrep hdisj hKsub hsubF
    have hweqs : w = s := by
      obtain ⟨b, hb⟩ := (hrep s hsS).1.nonempty
      have hbB' : b ∈ B' := hssub.1 hb
      have hbHw : b ∈ T.upTree (A w) w := hsubw (T.subset_upTree hcond'.2.1 hbB')
      have hbHs : b ∈ T.upTree (A s) s := T.subset_upTree (hrep s hsS).1 hb
      by_contra hne
      exact Set.disjoint_left.1 (hdisj w hwS s hsS hne) hbHw hbHs
    subst hweqs
    have hB'sub : B' ⊆ A w := by
      intro b hb
      have hbLeaf : T.IsLeaf b := hcond'.2.1.isLeaf hb
      exact T.mem_of_isLeaf_mem_upTree hbLeaf (hsubw (T.subset_upTree hcond'.2.1 hb))
    exact hssub.2 hB'sub
  · rintro ⟨hcond, hmax⟩
    have hsubF : T.upTree B s ⊆ T.upwardsForest S A :=
      T.claim_subtreeOfUpwardsForest h2 hS hrep hdisj hcond
    have hKsub : T.IsSubtree (T.upTree B s) s :=
      ⟨T.root_mem_upTree hcond.2.1, fun _ hv ↦ T.desc_of_mem_upTree hv,
        fun _ hu v huv hvs ↦ T.upTree_closed_upwards hu huv hvs⟩
    obtain ⟨s', hs'S, hsub'⟩ :=
      T.subtree_subset_component_of_subset_upwardsForest hS hrep hdisj hKsub hsubF
    have hBsub : B ⊆ A s' := by
      intro b hb
      exact T.mem_of_isLeaf_mem_upTree (hcond.2.1.isLeaf hb)
        (hsub' (T.subset_upTree hcond.2.1 hb))
    have hBeq : B = A s' := by
      by_contra hne
      have hssub : B ⊂ A s' := Set.ssubset_iff_subset_ne.2 ⟨hBsub, hne⟩
      exact hmax ⟨A s', s', hssub, T.claim_prop_i_iv h2 hrep hs'S⟩
    have hseqs' : s = s' := T.isTip_unique hcond.2.1 (hBeq ▸ (hrep s' hs'S).1)
    exact ⟨hseqs' ▸ hs'S, hseqs' ▸ hBeq⟩

/-! ### Lemma `lem:partitionThinSets` (`main.tex:449-465`) -/

/-- Partition the inner nodes of `T` at a single level parity `i : Fin 4` into 4 (possibly empty)
thin sets (`main.tex:453-465`). -/
private theorem exists_four_thin_partition_level
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card) (i : Fin 4) :
    ∃ Q : Fin 4 → Set V,
      (∀ a : Fin 4, T.IsThin (Q a)) ∧
      (∀ a b : Fin 4, a ≠ b → Disjoint (Q a) (Q b)) ∧
      (∀ v : V, (T.IsInner v ∧ T.lvlParity v = i) ↔ ∃ a : Fin 4, v ∈ Q a) := by
  classical
  let Vi : Set V := {v : V | T.IsInner v ∧ T.lvlParity v = i}
  let firstChild : V → Option V := fun p ↦
    if h : ∃ c, T.IsChild c p ∧ c ∈ Vi then some h.choose else none
  let hasViChild (p : V) : Prop := ∃ c, T.IsChild c p ∧ c ∈ Vi
  let firstParent : V → Option V := fun q ↦
    if h : ∃ p, T.IsChild p q ∧ hasViChild p then some h.choose else none
  let inP1 (v : V) : Prop :=
    v = T.root ∨ firstChild (T.parent v) = some v
  let inFirstGroup (v : V) : Prop :=
    v = T.root ∨ T.parent v = T.root ∨ firstParent (T.parent (T.parent v)) = some (T.parent v)
  let Q : Fin 4 → Set V := fun a ↦
    match a with
    | ⟨0, _⟩ => {v | v ∈ Vi ∧ inP1 v ∧ inFirstGroup v}
    | ⟨1, _⟩ => {v | v ∈ Vi ∧ ¬ inP1 v ∧ inFirstGroup v}
    | ⟨2, _⟩ => {v | v ∈ Vi ∧ inP1 v ∧ ¬ inFirstGroup v}
    | ⟨3, _⟩ => {v | v ∈ Vi ∧ ¬ inP1 v ∧ ¬ inFirstGroup v}
  have hQ_sub_Vi : ∀ a v, v ∈ Q a → v ∈ Vi := by
    intro a v hv
    fin_cases a <;> exact hv.1
  have hTS2_P1 : ∀ v ∈ Vi, v ≠ T.root → inP1 v →
      ∃ s', T.IsChild s' (T.parent v) ∧ s' ≠ v ∧ ¬ (s' ∈ Vi ∧ inP1 s') := by
    intro v hv hvr hv1
    have hchild : T.IsChild v (T.parent v) := T.isChild_parent hvr
    obtain ⟨s', hs'child, hs'ne⟩ := T.exists_sibling_of_two_children h2 hchild
    refine ⟨s', hs'child, hs'ne, ?_⟩
    rintro ⟨_, hs'1⟩
    have hs'nr : s' ≠ T.root := by
      intro h; have hd := T.depth_of_isChild hs'child; rw [h, T.depth_root] at hd; omega
    have hpar_eq : T.parent s' = T.parent v := T.parent_eq_of_isChild hs'child
    rcases hv1 with h | hv1'
    · exact hvr h
    · rcases hs'1 with h | hs'1'
      · exact hs'nr h
      · rw [hpar_eq, hv1'] at hs'1'
        exact hs'ne (Option.some.inj hs'1').symm
  have hTS2_P2 : ∀ v ∈ Vi, v ≠ T.root → ¬ inP1 v →
      ∃ s', T.IsChild s' (T.parent v) ∧ s' ≠ v ∧ (s' ∈ Vi ∧ inP1 s') := by
    intro v hv hvr hv2
    have hchild : T.IsChild v (T.parent v) := T.isChild_parent hvr
    have hex : ∃ c, T.IsChild c (T.parent v) ∧ c ∈ Vi := ⟨v, hchild, hv⟩
    let s' := hex.choose
    have hs'child : T.IsChild s' (T.parent v) := hex.choose_spec.1
    have hs'Vi : s' ∈ Vi := hex.choose_spec.2
    have hfc : firstChild (T.parent v) = some s' := by
      simp only [firstChild, hex, ↓reduceDIte]
      rfl
    have hs'ne : s' ≠ v := by
      intro heq
      rw [heq] at hfc
      exact hv2 (Or.inr hfc)
    have hpar_eq : T.parent s' = T.parent v := T.parent_eq_of_isChild hs'child
    exact ⟨s', hs'child, hs'ne, hs'Vi, Or.inr (hpar_eq.symm ▸ hfc)⟩
  have hTS3_G1 : ∀ v ∈ Vi, v ≠ T.root → T.parent v ≠ T.root → inFirstGroup v →
      ∃ p', T.IsChild p' (T.parent (T.parent v)) ∧ p' ≠ T.parent v ∧
        ∀ c, T.IsChild c p' → ¬ (c ∈ Vi ∧ inFirstGroup c) := by
    intro v hv hvr hpr hvG1
    have hpchild : T.IsChild (T.parent v) (T.parent (T.parent v)) := T.isChild_parent hpr
    obtain ⟨p', hp'child, hp'ne⟩ := T.exists_sibling_of_two_children h2 hpchild
    refine ⟨p', hp'child, hp'ne, ?_⟩
    intro c hc ⟨_, hcG1⟩
    have hcnr : c ≠ T.root := by
      intro h; have hd := T.depth_of_isChild hc; rw [h, T.depth_root] at hd; omega
    have hpc : T.parent c = p' := T.parent_eq_of_isChild hc
    have hp'nr : p' ≠ T.root := by
      intro h; have hd := T.depth_of_isChild hp'child; rw [h, T.depth_root] at hd; omega
    have hpp' : T.parent p' = T.parent (T.parent v) := T.parent_eq_of_isChild hp'child
    rcases hvG1 with h | h | hvG1'
    · exact hvr h
    · exact hpr h
    · rcases hcG1 with h | h | hcG1'
      · exact hcnr h
      · exact hp'nr (hpc ▸ h)
      · rw [hpc, hpp', hvG1'] at hcG1'
        exact hp'ne (Option.some.inj hcG1').symm
  have hTS3_G2 : ∀ v ∈ Vi, v ≠ T.root → T.parent v ≠ T.root → ¬ inFirstGroup v →
      ∃ p', T.IsChild p' (T.parent (T.parent v)) ∧ p' ≠ T.parent v ∧
        ∀ c, T.IsChild c p' → inFirstGroup c := by
    intro v hv hvr hpr hvG2
    have hchild : T.IsChild v (T.parent v) := T.isChild_parent hvr
    have hpchild : T.IsChild (T.parent v) (T.parent (T.parent v)) := T.isChild_parent hpr
    have hex : ∃ p, T.IsChild p (T.parent (T.parent v)) ∧ hasViChild p :=
      ⟨T.parent v, hpchild, v, hchild, hv⟩
    let p' := hex.choose
    have hp'child : T.IsChild p' (T.parent (T.parent v)) := hex.choose_spec.1
    have hfp : firstParent (T.parent (T.parent v)) = some p' := by
      simp only [firstParent, hex, ↓reduceDIte]
      rfl
    have hp'ne : p' ≠ T.parent v := by
      intro heq
      exact hvG2 (Or.inr (Or.inr (heq ▸ hfp)))
    have hpp' : T.parent p' = T.parent (T.parent v) := T.parent_eq_of_isChild hp'child
    refine ⟨p', hp'child, hp'ne, fun c hc ↦ ?_⟩
    have hpc : T.parent c = p' := T.parent_eq_of_isChild hc
    exact Or.inr (Or.inr (by rw [hpc, hpp', hfp]))
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro a
    refine ⟨fun v hv ↦ (hQ_sub_Vi a v hv).1, i, fun v hv ↦ (hQ_sub_Vi a v hv).2, ?_, ?_⟩
    · intro v hv hvr
      fin_cases a
      · obtain ⟨s', hs'c, hs'ne, hnot⟩ := hTS2_P1 v hv.1 hvr hv.2.1
        exact ⟨s', hs'c, hs'ne, fun h ↦ hnot ⟨h.1, h.2.1⟩⟩
      · obtain ⟨s', hs'c, hs'ne, _, hs'1⟩ := hTS2_P2 v hv.1 hvr hv.2.1
        exact ⟨s', hs'c, hs'ne, fun h ↦ h.2.1 hs'1⟩
      · obtain ⟨s', hs'c, hs'ne, hnot⟩ := hTS2_P1 v hv.1 hvr hv.2.1
        exact ⟨s', hs'c, hs'ne, fun h ↦ hnot ⟨h.1, h.2.1⟩⟩
      · obtain ⟨s', hs'c, hs'ne, _, hs'1⟩ := hTS2_P2 v hv.1 hvr hv.2.1
        exact ⟨s', hs'c, hs'ne, fun h ↦ h.2.1 hs'1⟩
    · intro v hv hvr hpr
      fin_cases a
      · obtain ⟨p', hp'c, hp'ne, hnot⟩ := hTS3_G1 v hv.1 hvr hpr hv.2.2
        exact ⟨p', hp'c, hp'ne, fun c hc h ↦ hnot c hc ⟨h.1, h.2.2⟩⟩
      · obtain ⟨p', hp'c, hp'ne, hnot⟩ := hTS3_G1 v hv.1 hvr hpr hv.2.2
        exact ⟨p', hp'c, hp'ne, fun c hc h ↦ hnot c hc ⟨h.1, h.2.2⟩⟩
      · obtain ⟨p', hp'c, hp'ne, hall⟩ := hTS3_G2 v hv.1 hvr hpr hv.2.2
        exact ⟨p', hp'c, hp'ne, fun c hc h ↦ h.2.2 (hall c hc)⟩
      · obtain ⟨p', hp'c, hp'ne, hall⟩ := hTS3_G2 v hv.1 hvr hpr hv.2.2
        exact ⟨p', hp'c, hp'ne, fun c hc h ↦ h.2.2 (hall c hc)⟩
  · intro a b hab
    rw [Set.disjoint_left]
    intro v hva hvb
    fin_cases a <;> fin_cases b <;>
      first
      | exact hab rfl
      | exact hva.2.1 hvb.2.1
      | exact hvb.2.1 hva.2.1
      | exact hva.2.2 hvb.2.2
      | exact hvb.2.2 hva.2.2
  · intro v
    constructor
    · intro hv
      by_cases h1 : inP1 v <;> by_cases h2' : inFirstGroup v
      · exact ⟨⟨0, by decide⟩, hv, h1, h2'⟩
      · exact ⟨⟨2, by decide⟩, hv, h1, h2'⟩
      · exact ⟨⟨1, by decide⟩, hv, h1, h2'⟩
      · exact ⟨⟨3, by decide⟩, hv, h1, h2'⟩
    · rintro ⟨a, ha⟩
      exact hQ_sub_Vi a v ha

/-- **Lemma** (`\label{lem:partitionThinSets}`, `main.tex:449-465`):
the inner nodes of any finite rooted tree whose inner nodes have at least two children can be
partitioned into 16 (possibly empty) thin sets. -/
theorem lem_partitionThinSets_of_two_children
    (h2 : ∀ x : V, T.IsInner x → 2 ≤ (T.children x).card) :
    ∃ P : Fin 16 → Set V, T.IsThinPartition P := by
  have hall : ∀ i : Fin 4, ∃ Q : Fin 4 → Set V,
      (∀ a : Fin 4, T.IsThin (Q a)) ∧
      (∀ a b : Fin 4, a ≠ b → Disjoint (Q a) (Q b)) ∧
      (∀ v : V, (T.IsInner v ∧ T.lvlParity v = i) ↔ ∃ a : Fin 4, v ∈ Q a) :=
    fun i ↦ T.exists_four_thin_partition_level h2 i
  choose Q hQthin hQdisj hQcov using hall
  let P : Fin 16 → Set V := fun k ↦
    Q ⟨k.1 / 4, by omega⟩ ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨P, ?_, ?_, ?_⟩
  · intro k
    exact hQthin ⟨k.1 / 4, by omega⟩ ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩
  · intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    have hm₁ : T.IsInner v ∧ T.lvlParity v = ⟨k₁.1 / 4, by omega⟩ :=
      (hQcov ⟨k₁.1 / 4, by omega⟩ v).2 ⟨⟨k₁.1 % 4, Nat.mod_lt _ (by decide)⟩, hv₁⟩
    have hm₂ : T.IsInner v ∧ T.lvlParity v = ⟨k₂.1 / 4, by omega⟩ :=
      (hQcov ⟨k₂.1 / 4, by omega⟩ v).2 ⟨⟨k₂.1 % 4, Nat.mod_lt _ (by decide)⟩, hv₂⟩
    have hq : k₁.1 / 4 = k₂.1 / 4 := congrArg Fin.val (hm₁.2.symm.trans hm₂.2)
    have hr : k₁.1 % 4 ≠ k₂.1 % 4 := by
      intro hreq
      apply hne
      ext
      omega
    have hidx : (⟨k₁.1 / 4, by omega⟩ : Fin 4) = ⟨k₂.1 / 4, by omega⟩ := by ext; exact hq
    have hdisj' := hQdisj ⟨k₂.1 / 4, by omega⟩
      ⟨k₁.1 % 4, Nat.mod_lt _ (by decide)⟩ ⟨k₂.1 % 4, Nat.mod_lt _ (by decide)⟩
      (fun h ↦ hr (congrArg Fin.val h))
    rw [Set.disjoint_left] at hdisj'
    exact hdisj' (hidx ▸ hv₁) hv₂
  · intro v
    constructor
    · intro hv
      let i := T.lvlParity v
      rcases (hQcov i v).1 ⟨hv, rfl⟩ with ⟨a, ha⟩
      let k : Fin 16 := ⟨4 * i.1 + a.1, by have := i.2; have := a.2; omega⟩
      refine ⟨k, ?_⟩
      have hdiv : (⟨k.1 / 4, by omega⟩ : Fin 4) = i := by
        ext; change (4 * i.1 + a.1) / 4 = i.1; have := a.2; omega
      have hmod : (⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = a := by
        ext; change (4 * i.1 + a.1) % 4 = a.1; have := a.2; omega
      change v ∈ Q ⟨k.1 / 4, by omega⟩ ⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩
      rw [hdiv, hmod]
      exact ha
    · rintro ⟨k, hk⟩
      exact ((hQcov ⟨k.1 / 4, by omega⟩ v).2
        ⟨⟨k.1 % 4, Nat.mod_lt _ (by decide)⟩, hk⟩).1

end RootedTree

/-- **Lemma** (`\label{lem:disjointRepSets}`, `main.tex:374-376`) specialized to laminar trees. -/
theorem lem_disjointRepSets {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) {S : Set L.Node} (hS : L.laminarTree.IsThin S) :
    ∃ A : L.Node → Set L.Node,
      (∀ s ∈ S, L.laminarTree.IsRepSet s (A s)) ∧
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
        Disjoint (L.laminarTree.upTree (A s₁) s₁) (L.laminarTree.upTree (A s₂) s₂)) :=
  L.laminarTree.lem_disjointRepSets_of_two_children (fun _ h ↦ L.obs_atLeastTwoChildren h) hS

/-- **Lemma** (`\label{lem:uniqueRepSets}`, `main.tex:388-398`) specialized to laminar trees. -/
theorem lem_uniqueRepSets {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) {S : Set L.Node} {A : L.Node → Set L.Node}
    (hS : L.laminarTree.IsThin S)
    (hrep : ∀ s ∈ S, L.laminarTree.IsRepSet s (A s))
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      Disjoint (L.laminarTree.upTree (A s₁) s₁) (L.laminarTree.upTree (A s₂) s₂))
    (B : Set L.Node) (s : L.Node) :
    (s ∈ S ∧ B = A s) ↔
      L.laminarTree.RepCond14 (⋃ w ∈ S, A w) B s ∧
      L.laminarTree.RepCond5 (⋃ w ∈ S, A w) B :=
  L.laminarTree.lem_uniqueRepSets_of_two_children
    (fun _ h ↦ L.obs_atLeastTwoChildren h) hS hrep hdisj B s

/-- **Lemma** (`\label{lem:partitionThinSets}`, `main.tex:449-451`) specialized to laminar trees. -/
theorem lem_partitionThinSets {U : Type u} [Fintype U] [DecidableEq U] (L : LaminarSystem U) :
    ∃ P : Fin 16 → Set L.Node, L.laminarTree.IsThinPartition P :=
  L.laminarTree.lem_partitionThinSets_of_two_children (fun _ h ↦ L.obs_atLeastTwoChildren h)

end Papers.arxiv_2512_02617
end
