module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03465.TreeDefs
public import Papers.arxiv_2507_03465.TreeSparseness

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unranked Trees, Non-Regularity, and Random Binary Search Trees

This module formalizes the applications and contrast results from the second half of Section 3 of
Eickmeyer and Schindling, *Deciding Sparseness of Regular Languages of Finite Trees and Infinite
Words* (`arXiv:2507.03465`):

* **Theorem 3.10** (`main.tex:918-922`): sparseness characterization of regular languages of
  ordered unranked trees via forbidden unranked subtrees and Knuth's first-child next-sibling
  encoding.
* **Corollary 3.11** (`cor:non-regular`, `main.tex:949-954`) and **Example 3.12**
  (`main.tex:956-971`): non-regularity criterion for sparse tree languages without forbidden
  subtrees, applied to the language `L_sym` of symmetric binary trees.
* **Lemma 3.13** (`lem:bst`, `main.tex:1000-1004`) and **Example 3.14** (`ex:bst`,
  `main.tex:1019-1034`): asymptotic probability `0` of `L T` (and `T L`) under the random binary
  search tree model, showing that the forbidden-subtree/sink characterization fails for this
  non-uniform distribution.
-/

public section

namespace Papers.arxiv_2507_03465

open Filter Finset Set
open scoped Topology

/-! ### Ordered Unranked Trees and Knuth's Encoding -/

/-- A rooted, ordered, unranked `α`-labelled finite tree. -/
inductive UnrankedTree (α : Type*) : Type _
  | node (label : α) (children : List (UnrankedTree α)) : UnrankedTree α

namespace UnrankedTree

variable {α : Type*}

mutual
/-- Number of nodes in an unranked tree. -/
def size : UnrankedTree α → ℕ
  | .node _ cs => 1 + forestSize cs

/-- Total number of nodes in an ordered forest of unranked trees. -/
def forestSize : List (UnrankedTree α) → ℕ
  | [] => 0
  | t :: ts => size t + forestSize ts
end

@[simp]
theorem size_node (a : α) (cs : List (UnrankedTree α)) :
    (UnrankedTree.node a cs).size = 1 + forestSize cs := by
  rw [size]

@[simp]
theorem forestSize_nil : forestSize ([] : List (UnrankedTree α)) = 0 := by
  rw [forestSize]

@[simp]
theorem forestSize_cons (t : UnrankedTree α) (ts : List (UnrankedTree α)) :
    forestSize (t :: ts) = t.size + forestSize ts := by
  rw [forestSize]

theorem size_pos (t : UnrankedTree α) : 0 < t.size := by
  cases t with
  | node a cs => simp

/-- The subtree relation on unranked trees: `S` is a subtree of `T`. -/
inductive IsSubtree : UnrankedTree α → UnrankedTree α → Prop
  | refl (t : UnrankedTree α) : IsSubtree t t
  | child {s c : UnrankedTree α} {a : α} {cs : List (UnrankedTree α)} :
      c ∈ cs → IsSubtree s c → IsSubtree s (.node a cs)

/-- Knuth's first-child next-sibling encoding of an ordered forest as a binary tree. -/
def forestToBinary : List (UnrankedTree α) → BinaryTree α
  | [] => .nil
  | .node a cs :: rest => .node a (forestToBinary cs) (forestToBinary rest)

/-- Knuth's encoding `T^♭` of a single unranked tree `T` as a binary tree with empty right
subtree (`T^♭_r = ∅`, Section 3). -/
def toBinary (t : UnrankedTree α) : BinaryTree α :=
  forestToBinary [t]

@[simp]
theorem forestToBinary_nil : forestToBinary ([] : List (UnrankedTree α)) = .nil := by
  rw [forestToBinary]

@[simp]
theorem forestToBinary_cons (a : α) (cs rest : List (UnrankedTree α)) :
    forestToBinary (.node a cs :: rest) =
      .node a (forestToBinary cs) (forestToBinary rest) := by
  rw [forestToBinary]

@[simp]
theorem toBinary_node (a : α) (cs : List (UnrankedTree α)) :
    (UnrankedTree.node a cs).toBinary = .node a (forestToBinary cs) .nil := by
  simp [toBinary]

/-- Inverse of Knuth's encoding: decode a binary tree into an ordered forest of unranked trees. -/
def binaryToForest : BinaryTree α → List (UnrankedTree α)
  | .nil => []
  | .node a l r => .node a (binaryToForest l) :: binaryToForest r

@[simp]
theorem binaryToForest_nil : binaryToForest (.nil : BinaryTree α) = [] := by
  rw [binaryToForest]

@[simp]
theorem binaryToForest_node (a : α) (l r : BinaryTree α) :
    binaryToForest (.node a l r) = .node a (binaryToForest l) :: binaryToForest r := by
  rw [binaryToForest]

theorem forestToBinary_binaryToForest (b : BinaryTree α) :
    forestToBinary (binaryToForest b) = b := by
  induction b with
  | nil => simp
  | node a l r ihl ihr => simp [ihl, ihr]

private theorem binaryToForest_forestToBinary_aux :
    (∀ t : UnrankedTree α, ∀ rest : List (UnrankedTree α),
      binaryToForest (forestToBinary (t :: rest)) = t :: binaryToForest (forestToBinary rest)) ∧
    (∀ f : List (UnrankedTree α), binaryToForest (forestToBinary f) = f) := by
  have h : ∀ n : ℕ, ∀ f : List (UnrankedTree α), forestSize f ≤ n →
      binaryToForest (forestToBinary f) = f := by
    intro n
    induction n with
    | zero =>
      intro f hf
      cases f with
      | nil => simp
      | cons t ts =>
        have hpos := t.size_pos
        simp at hf
        omega
    | succ n ih =>
      intro f hf
      cases f with
      | nil => simp
      | cons t ts =>
        cases t with
        | node a cs =>
          simp only [forestSize_cons, size_node] at hf
          simp only [forestToBinary_cons, binaryToForest_node]
          rw [ih cs (by omega), ih ts (by omega)]
  refine ⟨fun t rest => ?_, fun f => h (forestSize f) f le_rfl⟩
  cases t with
  | node a cs =>
    simp only [forestToBinary_cons, binaryToForest_node]
    rw [h (forestSize cs) cs le_rfl]

theorem binaryToForest_forestToBinary (f : List (UnrankedTree α)) :
    binaryToForest (forestToBinary f) = f :=
  binaryToForest_forestToBinary_aux.2 f

theorem toBinary_injective : Function.Injective (toBinary (α := α)) := by
  intro t₁ t₂ h
  have := congrArg binaryToForest h
  simp only [toBinary, binaryToForest_forestToBinary, List.cons.injEq, and_true] at this
  exact this

theorem range_toBinary :
    Set.range (toBinary (α := α)) = { b : BinaryTree α | b ≠ .nil ∧ b.right = .nil } := by
  ext b
  constructor
  · rintro ⟨t, rfl⟩
    cases t with
    | node a cs => simp
  · rintro ⟨hne, hr⟩
    cases b with
    | nil => exact absurd rfl hne
    | node a l r =>
      simp only [BinaryTree.right] at hr
      subst hr
      exact ⟨.node a (binaryToForest l), by simp [forestToBinary_binaryToForest]⟩

theorem numNodes_forestToBinary (f : List (UnrankedTree α)) :
    (forestToBinary f).numNodes = forestSize f := by
  have h : ∀ n : ℕ, ∀ f : List (UnrankedTree α), forestSize f ≤ n →
      (forestToBinary f).numNodes = forestSize f := by
    intro n
    induction n with
    | zero =>
      intro f hf
      cases f with
      | nil => simp
      | cons t ts =>
        have := t.size_pos
        simp at hf
        omega
    | succ n ih =>
      intro f hf
      cases f with
      | nil => simp
      | cons t ts =>
        cases t with
        | node a cs =>
          simp only [forestSize_cons, size_node] at hf ⊢
          simp only [forestToBinary_cons, BinaryTree.numNodes]
          rw [ih cs (by omega), ih ts (by omega)]
          omega
  exact h (forestSize f) f le_rfl

theorem numNodes_toBinary (t : UnrankedTree α) : t.toBinary.numNodes = t.size := by
  rw [toBinary, numNodes_forestToBinary]
  simp

/-- Equivalence between `S` occurring as an unranked subtree in a forest `f` and
`S.toBinary = node a (forestToBinary cs) nil` occurring as an `a`-left subtree of
`forestToBinary f` (`main.tex:924-930`). -/
private theorem exists_mem_isSubtree_iff_left_subtree :
    ∀ (b : BinaryTree α) (a : α) (cs : List (UnrankedTree α)),
      (∃ t ∈ binaryToForest b, IsSubtree (.node a cs) t) ↔
        ∃ r : BinaryTree α,
          Papers.arxiv_2507_03465.IsSubtree (.node a (forestToBinary cs) r) b := by
  intro b
  induction b with
  | nil =>
    intro a cs
    simp [isSubtree_nil_iff]
  | node b₀ l r ihl ihr =>
    intro a cs
    simp only [binaryToForest_node, List.mem_cons, isSubtree_node_iff, BinaryTree.node.injEq]
    constructor
    · rintro ⟨t, rfl | ht_r, hsub⟩
      · cases hsub with
        | refl =>
          exact ⟨r, Or.inl ⟨rfl, forestToBinary_binaryToForest l, rfl⟩⟩
        | child hc hsub' =>
          obtain ⟨r', hr'⟩ := (ihl a cs).mp ⟨_, hc, hsub'⟩
          exact ⟨r', Or.inr (Or.inl hr')⟩
      · obtain ⟨r', hr'⟩ := (ihr a cs).mp ⟨t, ht_r, hsub⟩
        exact ⟨r', Or.inr (Or.inr hr')⟩
    · rintro ⟨r', ⟨rfl, hcs, rfl⟩ | hl | hr⟩
      · refine ⟨.node a (binaryToForest l), Or.inl rfl, ?_⟩
        have hcs' : cs = binaryToForest l := by
          have := congrArg binaryToForest hcs
          rwa [binaryToForest_forestToBinary] at this
        rw [hcs']
        exact IsSubtree.refl _
      · obtain ⟨c, hc, hsub⟩ := (ihl a cs).mpr ⟨r', hl⟩
        exact ⟨.node b₀ (binaryToForest l), Or.inl rfl, IsSubtree.child hc hsub⟩
      · obtain ⟨t, ht, hsub⟩ := (ihr a cs).mpr ⟨r', hr⟩
        exact ⟨t, Or.inr ht, hsub⟩

/-- Characterization of unranked subtrees in Knuth's encoding (`main.tex:924-930`):
`S = node a cs` is an unranked subtree of `T` iff `T^♭` contains a node labelled `a` whose left
subtree is `forestToBinary cs`. -/
theorem isSubtree_iff_exists_right_subtree (a : α) (cs : List (UnrankedTree α))
    (T : UnrankedTree α) :
    IsSubtree (.node a cs) T ↔
      ∃ r : BinaryTree α,
        Papers.arxiv_2507_03465.IsSubtree (.node a (forestToBinary cs) r) T.toBinary := by
  have h := exists_mem_isSubtree_iff_left_subtree T.toBinary a cs
  simp only [toBinary, binaryToForest_forestToBinary, List.mem_singleton, exists_eq_left] at h
  exact h

theorem isSubtree_of_toBinary_isSubtree {S T : UnrankedTree α}
    (h : Papers.arxiv_2507_03465.IsSubtree S.toBinary T.toBinary) : IsSubtree S T := by
  cases S with
  | node a cs =>
    rw [isSubtree_iff_exists_right_subtree]
    exact ⟨.nil, by simpa using h⟩

theorem binary_isSubtree_of_unranked_isSubtree {B : BinaryTree α} {a : α} {T : UnrankedTree α}
    (h : IsSubtree (.node a (binaryToForest B)) T) :
    Papers.arxiv_2507_03465.IsSubtree B T.toBinary := by
  rw [isSubtree_iff_exists_right_subtree, forestToBinary_binaryToForest] at h
  obtain ⟨r, hr⟩ := h
  exact isSubtree_trans (Papers.arxiv_2507_03465.IsSubtree.left
    (Papers.arxiv_2507_03465.IsSubtree.refl B)) hr

end UnrankedTree

/-- A language `L` of unranked trees is *regular* iff its Knuth encoding `L^♭` is a regular binary
tree language (`main.tex:908-913`). -/
def IsRegularUnrankedTreeLang {α : Type*} (L : Set (UnrankedTree α)) : Prop :=
  IsRegularTreeLang (UnrankedTree.toBinary '' L)

theorem isRegularUnrankedTreeLang_iff {α : Type*} {L : Set (UnrankedTree α)} :
    IsRegularUnrankedTreeLang L ↔ IsRegularTreeLang (UnrankedTree.toBinary '' L) := Iff.rfl

/-- The finite set of all `n`-node `α`-labelled unranked trees (for `n ≥ 1`, cardinality
`C_{n - 1} · |α|^n`). -/
noncomputable def unrankedTreesOfSize (α : Type*) [Fintype α] (n : ℕ) :
    Finset (UnrankedTree α) :=
  let _ := Classical.decEq α
  let _ := Classical.propDecidable
  ((labelledTreesOfSize α n).filter fun b => b ≠ .nil ∧ b.right = .nil).attach.image fun b =>
    match h : b.1 with
    | .nil => False.elim ((Finset.mem_filter.mp b.2).2.1 h)
    | .node a l _ => UnrankedTree.node a (UnrankedTree.binaryToForest l)

/-- Uniform probability `ℙ_n(L)` on `n`-node unranked trees (`n ≥ 1`), equal to
`|L^♭ ∩ ℬ_n^Σ| / (C_{n - 1} · |Σ|^n)`. -/
noncomputable def probUnrankedTree {α : Type*} [Fintype α] (n : ℕ)
    (L : Set (UnrankedTree α)) : ℝ :=
  let _ := Classical.propDecidable
  (((labelledTreesOfSize α n).filter (· ∈ UnrankedTree.toBinary '' L)).card : ℝ) /
    ((catalan (n - 1) : ℝ) * (Fintype.card α : ℝ) ^ n)

theorem probUnrankedTree_eq {α : Type*} [Fintype α] (n : ℕ) (L : Set (UnrankedTree α))
    [DecidablePred (· ∈ UnrankedTree.toBinary '' L)] :
    probUnrankedTree n L =
      (((labelledTreesOfSize α n).filter (· ∈ UnrankedTree.toBinary '' L)).card : ℝ) /
        ((catalan (n - 1) : ℝ) * (Fintype.card α : ℝ) ^ n) := by
  unfold probUnrankedTree
  dsimp only
  congr 3
  apply Finset.filter_congr_decidable

/-- A language `L` of unranked trees is *sparse* if `ℙ_n(L) → 0` as `n → ∞`. -/
def IsSparseUnrankedTreeLang {α : Type*} [Fintype α] (L : Set (UnrankedTree α)) : Prop :=
  Tendsto (fun n => probUnrankedTree n L) atTop (nhds 0)

theorem isSparseUnrankedTreeLang_iff_toBinary {α : Type*} [Fintype α] [Nonempty α]
    (L : Set (UnrankedTree α)) :
    IsSparseUnrankedTreeLang L ↔ IsSparseTreeLang (UnrankedTree.toBinary '' L) := by
  rw [IsSparseUnrankedTreeLang, isSparseTreeLang_iff, hasAsymptoticDensity_iff]
  have hrel : ∀ n : ℕ,
      probTree n (UnrankedTree.toBinary '' L) =
        probUnrankedTree n L * ((catalan (n - 1) : ℝ) / (catalan n : ℝ)) := by
    intro n
    classical
    rw [probTree_eq_card_div, probUnrankedTree_eq]
    have hc1 : (catalan (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos (n - 1)).ne'
    have hcn : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos n).ne'
    have hσ : (Fintype.card α : ℝ) ^ n ≠ 0 := by
      have := Fintype.card_pos (α := α)
      positivity
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hratio : Tendsto (fun n : ℕ => (catalan (n - 1) : ℝ) / (catalan n : ℝ))
      atTop (nhds (1 / 4 : ℝ)) := by
    simpa using tendsto_catalan_sub_div 1
  constructor
  · intro h
    have hmul := h.mul hratio
    simp only [zero_mul] at hmul
    exact hmul.congr fun n => (hrel n).symm
  · intro h
    have hinv := hratio.inv₀ (by norm_num : (1 / 4 : ℝ) ≠ 0)
    have hmul := h.mul hinv
    simp only [zero_mul] at hmul
    refine hmul.congr fun n => ?_
    rw [hrel n]
    have hc1 : (catalan (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos (n - 1)).ne'
    have hcn : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos n).ne'
    field_simp [hc1, hcn]

/-- **Theorem 3.10** (`main.tex:918-922`): a regular language `L` of unranked trees is sparse if
and only if some unranked tree `S` does not appear as a subtree of any tree `T ∈ L`. -/
theorem thm_unranked_trees {α : Type*} [Fintype α] [Nonempty α]
    {L : Set (UnrankedTree α)} (hreg : IsRegularUnrankedTreeLang L) :
    IsSparseUnrankedTreeLang L ↔
      ∃ S : UnrankedTree α, ∀ T ∈ L, ¬ UnrankedTree.IsSubtree S T := by
  rw [isSparseUnrankedTreeLang_iff_toBinary]
  constructor
  · intro hsparse
    obtain ⟨B, hB⟩ := thm_koga_trees hreg hsparse
    obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨.node a₀ (UnrankedTree.binaryToForest B), fun T hTL hsub => ?_⟩
    have hBsub : IsSubtree B T.toBinary := UnrankedTree.binary_isSubtree_of_unranked_isSubtree hsub
    have hmem : T.toBinary ∈ { t | IsSubtree B t } ∩ (UnrankedTree.toBinary '' L) :=
      ⟨hBsub, T, hTL, rfl⟩
    rw [hB] at hmem
    exact hmem
  · rintro ⟨S, hS⟩
    have hS_ne : S.toBinary ≠ .nil := by
      cases S with
      | node a cs => simp
    have hsub_compl : UnrankedTree.toBinary '' L ⊆ { t | IsSubtree S.toBinary t }ᶜ := by
      rintro _ ⟨T, hTL, rfl⟩ hsub
      exact hS T hTL (UnrankedTree.isSubtree_of_toBinary_isSubtree hsub)
    have hmonkey : IsSparseTreeLang { t | IsSubtree S.toBinary t }ᶜ :=
      (hasAsymptoticDensity_one_iff_compl_sparse _).mp (thm_monkey_trees hS_ne)
    rw [← probLimSup_eq_zero_iff_isSparse]
    refine le_antisymm ?_ (probLimSup_nonneg _)
    calc
      probLimSup (UnrankedTree.toBinary '' L)
        ≤ probLimSup { t | IsSubtree S.toBinary t }ᶜ := probLimSup_mono hsub_compl
      _ = 0 := (probLimSup_eq_zero_iff_isSparse _).mpr hmonkey

/-! ### Corollary 3.11 (`cor:non-regular`) and Example 3.12 (Symmetric Trees) -/

/-- **Corollary 3.11** (`cor:non-regular`, `main.tex:949-954`): if `L ⊆ ℬ^Σ` satisfies
`ℙ_lim(L) = 0` and has no forbidden subtree, then `L` is not regular. -/
theorem cor_non_regular {α : Type*} [Fintype α] [Nonempty α]
    {L : Set (BinaryTree α)} (hsparse : IsSparseTreeLang L)
    (hnoforb : ∀ S : BinaryTree α, ∃ T ∈ L, IsSubtree S T) :
    ¬ IsRegularTreeLang L := by
  intro hreg
  obtain ⟨S, hS⟩ := thm_koga_trees hreg hsparse
  obtain ⟨T, hTL, hsub⟩ := hnoforb S
  have hmem : T ∈ { T | IsSubtree S T } ∩ L := ⟨hsub, hTL⟩
  rw [hS] at hmem
  exact hmem

/-- The language `L_sym` of symmetric nonempty binary trees (`conc_a(S, S)`, Example 3.12,
`main.tex:956-971`). -/
def symmetricTrees {α : Type*} : Set (BinaryTree α) :=
  { T | ∃ (a : α) (S : BinaryTree α), T = conc a S S }

theorem symmetricTrees_no_forbidden {α : Type*} [Nonempty α] (S : BinaryTree α) :
    ∃ T ∈ (symmetricTrees (α := α)), IsSubtree S T := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact ⟨conc a₀ S S, ⟨a₀, S, rfl⟩, IsSubtree.left (IsSubtree.refl S)⟩

private theorem catalan_mono {m n : ℕ} (h : m ≤ n) : catalan m ≤ catalan n := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    have hstep : catalan k ≤ catalan (k + 1) := by
      rw [catalan_succ]
      have h0 : catalan 0 * catalan (k - 0) ≤
          ∑ i : Fin k.succ, catalan i * catalan (k - i) :=
        Finset.single_le_sum (f := fun i : Fin k.succ => catalan i * catalan (k - i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, Nat.succ_pos k⟩)
      simpa using h0
    exact ih.trans hstep

theorem isSparseTreeLang_symmetricTrees {α : Type*} [Fintype α] (hα : 1 < Fintype.card α) :
    IsSparseTreeLang (symmetricTrees (α := α)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  rw [isSparseTreeLang_iff, hasAsymptoticDensity_iff]
  have hle : ∀ n : ℕ, probTree n (symmetricTrees (α := α)) ≤
      (1 / (Fintype.card α : ℝ)) ^ (n / 2) := by
    intro n
    classical
    rw [probTree_eq_card_div]
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have h0 : ((labelledTreesOfSize α (2 * m)).filter
          (· ∈ symmetricTrees (α := α))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht hsym
        rcases hsym with ⟨a, S, rfl⟩
        have hsz := mem_labelledTreesOfSize.mp ht
        simp only [conc_eq_node, BinaryTree.numNodes] at hsz
        omega
      simp only [h0, Nat.cast_zero, zero_div]
      positivity
    · have hcard : ((labelledTreesOfSize α (2 * m + 1)).filter
          (· ∈ symmetricTrees (α := α))).card =
          Fintype.card α * (labelledTreesOfSize α m).card := by
        let f : α × BinaryTree α ↪ BinaryTree α :=
          ⟨fun x => conc x.1 x.2 x.2, fun x y h => by
            cases x; cases y
            simp only [conc_eq_node, BinaryTree.node.injEq] at h
            exact Prod.ext h.1 h.2.1⟩
        have hf : ∀ a S, f (a, S) = conc a S S := fun _ _ => rfl
        have hEq : (labelledTreesOfSize α (2 * m + 1)).filter (· ∈ symmetricTrees (α := α)) =
            ((Finset.univ : Finset α) ×ˢ labelledTreesOfSize α m).map f := by
          apply Finset.ext
          intro t
          rw [Finset.mem_filter, mem_labelledTreesOfSize, Finset.mem_map]
          constructor
          · rintro ⟨hsz, a, S, rfl⟩
            simp only [conc_eq_node, BinaryTree.numNodes] at hsz
            have hSsz : S.numNodes = m := by omega
            exact ⟨(a, S), Finset.mem_product.mpr ⟨Finset.mem_univ a,
              mem_labelledTreesOfSize.mpr hSsz⟩, rfl⟩
          · rintro ⟨⟨a, S⟩, hmem, rfl⟩
            have hSsz : S.numNodes = m :=
              mem_labelledTreesOfSize.mp (Finset.mem_product.mp hmem).2
            rw [hf]
            exact ⟨by simp [conc_eq_node, BinaryTree.numNodes, hSsz]; omega, ⟨a, S, rfl⟩⟩
        rw [hEq, Finset.card_map, Finset.card_product, Finset.card_univ]
      rw [hcard, card_labelledTreesOfSize]
      push_cast
      have hdiv : (2 * m + 1) / 2 = m := by omega
      rw [hdiv]
      have hσ_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hcat_le : (catalan m : ℝ) ≤ (catalan (2 * m + 1) : ℝ) := by
        exact_mod_cast catalan_mono (by omega : m ≤ 2 * m + 1)
      have hcat_pos : (0 : ℝ) < (catalan (2 * m + 1) : ℝ) := Nat.cast_pos.mpr (catalan_pos _)
      have hpow : (Fintype.card α : ℝ) ^ (2 * m + 1) =
          (Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ m * (Fintype.card α : ℝ) ^ m := by
        rw [pow_succ, two_mul, pow_add]
        ring
      rw [hpow, one_div, inv_pow, div_le_iff₀ (by positivity)]
      calc
        (Fintype.card α : ℝ) * ((catalan m : ℝ) * (Fintype.card α : ℝ) ^ m)
          ≤ (Fintype.card α : ℝ) * ((catalan (2 * m + 1) : ℝ) * (Fintype.card α : ℝ) ^ m) := by
            gcongr
        _ = ((Fintype.card α : ℝ) ^ m)⁻¹ *
              ((catalan (2 * m + 1) : ℝ) *
                ((Fintype.card α : ℝ) * (Fintype.card α : ℝ) ^ m * (Fintype.card α : ℝ) ^ m)) := by
            have hσm : (Fintype.card α : ℝ) ^ m ≠ 0 := by positivity
            field_simp [hσm]
  have hq_lt : (1 : ℝ) / (Fintype.card α : ℝ) < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hα
  have htend : Tendsto (fun n : ℕ => ((1 : ℝ) / (Fintype.card α : ℝ)) ^ (n / 2))
      atTop (nhds 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt
    have hdiv : Tendsto (fun n : ℕ => n / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨2 * b, fun n hn => by omega⟩
    exact hpow.comp hdiv
  exact squeeze_zero (fun n => probTree_nonneg n _) hle htend

/-- **Example 3.12** (`main.tex:956-971`): for `|Σ| > 1`, the language `L_sym` of symmetric binary
trees is not regular. -/
theorem not_isRegularTreeLang_symmetricTrees {α : Type*} [Fintype α] (hα : 1 < Fintype.card α) :
    ¬ IsRegularTreeLang (symmetricTrees (α := α)) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact cor_non_regular (isSparseTreeLang_symmetricTrees hα) symmetricTrees_no_forbidden

/-! ### Random Binary Search Trees: Lemma 3.13 (`lem:bst`) and Example 3.14 (`ex:bst`) -/

/-- The random binary search tree probability mass `ℙ^bst_|T|(T)` of a `Σ`-labelled binary tree
(`main.tex:981-987`), with `ℙ^bst_0(nil) = 1` and
`ℙ^bst_n(conc_a(T_l, T_r)) = (1 / (n · |Σ|)) · ℙ^bst_{|T_l|}(T_l) · ℙ^bst_{|T_r|}(T_r)`. -/
noncomputable def probBSTTree {α : Type*} [Fintype α] : BinaryTree α → ℝ
  | .nil => 1
  | .node _ l r =>
      (1 / (((l.numNodes + r.numNodes + 1 : ℕ) : ℝ) * (Fintype.card α : ℝ))) *
        probBSTTree l * probBSTTree r

@[simp]
theorem probBSTTree_nil {α : Type*} [Fintype α] : probBSTTree (.nil : BinaryTree α) = 1 := by
  rw [probBSTTree]

theorem probBSTTree_node {α : Type*} [Fintype α] (a : α) (l r : BinaryTree α) :
    probBSTTree (.node a l r) =
      (1 / (((l.numNodes + r.numNodes + 1 : ℕ) : ℝ) * (Fintype.card α : ℝ))) *
        probBSTTree l * probBSTTree r := by
  rw [probBSTTree]

theorem probBSTTree_nonneg {α : Type*} [Fintype α] (T : BinaryTree α) :
    0 ≤ probBSTTree T := by
  induction T with
  | nil => simp
  | node a l r ihl ihr =>
    rw [probBSTTree_node]
    positivity

/-- The random binary search tree distribution sums to `1` over all `n`-node trees `ℬ_n^Σ`. -/
theorem sum_probBSTTree_eq_one {α : Type*} [Fintype α] [Nonempty α] (n : ℕ) :
    ∑ T ∈ labelledTreesOfSize α n, probBSTTree T = 1 := by
  let _ : DecidableEq α := Classical.decEq α
  induction n using Nat.case_strong_induction_on with
  | zero => simp
  | succ n ih =>
    rw [labelledTreesOfSize_succ, Finset.sum_biUnion]
    · calc
        ∑ ij ∈ Finset.antidiagonal n,
            ∑ T ∈ labelledNodeFinset (labelledTreesOfSize α ij.1) (labelledTreesOfSize α ij.2),
              probBSTTree T
          = ∑ ij ∈ Finset.antidiagonal n, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun ij hij => ?_
            have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
            have h1 := ih ij.1 (by omega)
            have h2 := ih ij.2 (by omega)
            rw [sum_labelledNodeFinset]
            have hinner : ∀ a : α, ∀ l ∈ labelledTreesOfSize α ij.1,
                ∀ r ∈ labelledTreesOfSize α ij.2,
                probBSTTree (BinaryTree.node a l r) =
                  (1 / (((n + 1 : ℕ) : ℝ) * (Fintype.card α : ℝ))) *
                    probBSTTree l * probBSTTree r := by
              intro a l hl r hr
              rw [probBSTTree_node, mem_labelledTreesOfSize.mp hl, mem_labelledTreesOfSize.mp hr,
                hsum]
            have hrewrite :
                ∑ a : α, ∑ l ∈ labelledTreesOfSize α ij.1, ∑ r ∈ labelledTreesOfSize α ij.2,
                  probBSTTree (BinaryTree.node a l r) =
                ∑ _a : α, ∑ l ∈ labelledTreesOfSize α ij.1, ∑ r ∈ labelledTreesOfSize α ij.2,
                  (1 / (((n + 1 : ℕ) : ℝ) * (Fintype.card α : ℝ))) *
                    probBSTTree l * probBSTTree r := by
              refine Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun l hl =>
                  Finset.sum_congr rfl fun r hr => hinner a l hl r hr
            rw [hrewrite]
            simp_rw [← Finset.mul_sum, h2, mul_one, ← Finset.mul_sum, h1]
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hσ : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
            have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hσ, hn]
        _ = ((Finset.antidiagonal n).card : ℝ) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [Nat.card_antidiagonal]
            have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hn]
    · intro ij₁ _ ij₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [mem_labelledNodeFinset] at ht₁ ht₂
      rcases ht₁ with ⟨a₁, l₁, r₁, hl₁, hr₁, rfl⟩
      rcases ht₂ with ⟨a₂, l₂, r₂, hl₂, hr₂, hEq⟩
      simp only [BinaryTree.node.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      rw [mem_labelledTreesOfSize] at hl₁ hr₁ hl₂ hr₂
      exact hne (Prod.ext (hl₁.symm.trans hl₂) (hr₁.symm.trans hr₂))

theorem probBSTTree_le_one {α : Type*} [Fintype α] [Nonempty α] (T : BinaryTree α) :
    probBSTTree T ≤ 1 := by
  have h := Finset.single_le_sum (f := probBSTTree) (fun t _ => probBSTTree_nonneg t)
    (mem_labelledTreesOfSize.mpr (rfl : T.numNodes = T.numNodes))
  rwa [sum_probBSTTree_eq_one] at h

/-- Random binary search tree probability `ℙ^bst_n(L ∩ ℬ_n^Σ)`. -/
noncomputable def probBSTLang {α : Type*} [Fintype α] (n : ℕ) (L : Set (BinaryTree α)) : ℝ :=
  let _ := Classical.propDecidable
  ∑ T ∈ (labelledTreesOfSize α n).filter (· ∈ L), probBSTTree T

theorem probBSTLang_eq {α : Type*} [Fintype α] (n : ℕ) (L : Set (BinaryTree α))
    [DecidablePred (· ∈ L)] :
    probBSTLang n L = ∑ T ∈ (labelledTreesOfSize α n).filter (· ∈ L), probBSTTree T := by
  unfold probBSTLang
  dsimp only
  congr 1
  apply Finset.filter_congr_decidable

theorem probBSTLang_nonneg {α : Type*} [Fintype α] (n : ℕ) (L : Set (BinaryTree α)) :
    0 ≤ probBSTLang n L := by
  classical
  rw [probBSTLang_eq]
  exact Finset.sum_nonneg fun t _ => probBSTTree_nonneg t

theorem probBSTLang_le_one {α : Type*} [Fintype α] [Nonempty α] (n : ℕ)
    (L : Set (BinaryTree α)) :
    probBSTLang n L ≤ 1 := by
  classical
  rw [probBSTLang_eq]
  calc
    ∑ T ∈ (labelledTreesOfSize α n).filter (· ∈ L), probBSTTree T
      ≤ ∑ T ∈ labelledTreesOfSize α n, probBSTTree T :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun t _ _ => probBSTTree_nonneg t
    _ = 1 := sum_probBSTTree_eq_one n

/-- Asymptotic probability `ℙ_lim^bst(L) = p` under the random binary search tree model. -/
def HasBSTAsymptoticProb {α : Type*} [Fintype α] (L : Set (BinaryTree α)) (p : ℝ) : Prop :=
  Tendsto (fun n => probBSTLang n L) atTop (nhds p)

/-- **Lemma 3.13** (`lem:bst`, `main.tex:1000-1004`): for any tree language `L ⊆ ℬ^Σ` and any
tree `T ∈ ℬ^Σ`, `ℙ_lim^bst(L T) = 0`. -/
theorem lem_bst {α : Type*} [Fintype α] [Nonempty α]
    (L : Set (BinaryTree α)) (T : BinaryTree α) :
    HasBSTAsymptoticProb (rightMul L T) 0 := by
  unfold HasBSTAsymptoticProb
  have hle : ∀ᶠ n : ℕ in atTop, probBSTLang n (rightMul L T) ≤ 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (T.numNodes + 1)] with n hn
    classical
    set m : ℕ := n - 1 - T.numNodes
    have hnm : m + T.numNodes + 1 = n := by omega
    rw [probBSTLang_eq]
    let f : α × BinaryTree α ↪ BinaryTree α :=
      ⟨fun x => BinaryTree.node x.1 x.2 T, fun x y h => by
        cases x; cases y
        simp only [BinaryTree.node.injEq] at h
        exact Prod.ext h.1 h.2.1⟩
    have hf : ∀ a S, f (a, S) = BinaryTree.node a S T := fun _ _ => rfl
    have hEq : (labelledTreesOfSize α n).filter (· ∈ rightMul L T) =
        ((Finset.univ : Finset α) ×ˢ ((labelledTreesOfSize α m).filter (· ∈ L))).map f := by
      apply Finset.ext
      intro t
      rw [Finset.mem_filter, mem_labelledTreesOfSize, mem_rightMul, Finset.mem_map]
      constructor
      · rintro ⟨hsz, a, S, hSL, rfl⟩
        simp only [conc_eq_node, BinaryTree.numNodes] at hsz
        have hSsz : S.numNodes = m := by omega
        exact ⟨(a, S), Finset.mem_product.mpr ⟨Finset.mem_univ a,
          Finset.mem_filter.mpr ⟨mem_labelledTreesOfSize.mpr hSsz, hSL⟩⟩, rfl⟩
      · rintro ⟨⟨a, S⟩, hmem, rfl⟩
        have hS := Finset.mem_filter.mp (Finset.mem_product.mp hmem).2
        have hSsz : S.numNodes = m := mem_labelledTreesOfSize.mp hS.1
        rw [hf]
        exact ⟨by simp [BinaryTree.numNodes, hSsz, hnm], ⟨a, S, hS.2, rfl⟩⟩
    have hsum_eq :
        ∑ t ∈ (labelledTreesOfSize α n).filter (· ∈ rightMul L T), probBSTTree t =
          (1 / (n : ℝ)) * probBSTTree T * probBSTLang m L := by
      rw [hEq, Finset.sum_map, Finset.sum_product]
      have hterm : ∀ a : α, ∀ S ∈ (labelledTreesOfSize α m).filter (· ∈ L),
          probBSTTree (f (a, S)) =
            (1 / ((n : ℝ) * (Fintype.card α : ℝ))) * probBSTTree T * probBSTTree S := by
        intro a S hS
        have hSsz : S.numNodes = m := mem_labelledTreesOfSize.mp (Finset.mem_filter.mp hS).1
        rw [hf, probBSTTree_node, hSsz, hnm]
        ring
      have hrew :
          ∑ a : α, ∑ S ∈ (labelledTreesOfSize α m).filter (· ∈ L), probBSTTree (f (a, S)) =
            ∑ _a : α, ∑ S ∈ (labelledTreesOfSize α m).filter (· ∈ L),
              (1 / ((n : ℝ) * (Fintype.card α : ℝ))) * probBSTTree T * probBSTTree S :=
        Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun S hS => hterm a S hS
      rw [hrew]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, probBSTLang_eq]
      have hσ : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hσ, hn0]
    rw [hsum_eq]
    have hTle : probBSTTree T ≤ 1 := probBSTTree_le_one T
    have hLle : probBSTLang m L ≤ 1 := probBSTLang_le_one m L
    have hLnn : 0 ≤ probBSTLang m L := probBSTLang_nonneg m L
    have hTnn : 0 ≤ probBSTTree T := probBSTTree_nonneg T
    have h1n : 0 ≤ (1 / (n : ℝ)) := by positivity
    calc
      (1 / (n : ℝ)) * probBSTTree T * probBSTLang m L
        ≤ (1 / (n : ℝ)) * 1 * 1 := by
          have hmul1 : (1 / (n : ℝ)) * probBSTTree T ≤ (1 / (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hTle h1n
          exact mul_le_mul hmul1 hLle hLnn (by linarith)
      _ = 1 / (n : ℝ) := by ring
  exact squeeze_zero' (Eventually.of_forall fun n => probBSTLang_nonneg n _) hle
    tendsto_one_div_atTop_nhds_zero_nat

/-- Left-symmetric version of Lemma 3.13: `ℙ_lim^bst(T L) = 0`. -/
theorem lem_bst_left {α : Type*} [Fintype α] [Nonempty α]
    (T : BinaryTree α) (L : Set (BinaryTree α)) :
    HasBSTAsymptoticProb (leftMul T L) 0 := by
  unfold HasBSTAsymptoticProb
  have hle : ∀ᶠ n : ℕ in atTop, probBSTLang n (leftMul T L) ≤ 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop (T.numNodes + 1)] with n hn
    classical
    set m : ℕ := n - 1 - T.numNodes
    have hnm : T.numNodes + m + 1 = n := by omega
    rw [probBSTLang_eq]
    let f : α × BinaryTree α ↪ BinaryTree α :=
      ⟨fun x => BinaryTree.node x.1 T x.2, fun x y h => by
        cases x; cases y
        simp only [BinaryTree.node.injEq] at h
        exact Prod.ext h.1 h.2.2⟩
    have hf : ∀ a S, f (a, S) = BinaryTree.node a T S := fun _ _ => rfl
    have hEq : (labelledTreesOfSize α n).filter (· ∈ leftMul T L) =
        ((Finset.univ : Finset α) ×ˢ ((labelledTreesOfSize α m).filter (· ∈ L))).map f := by
      apply Finset.ext
      intro t
      rw [Finset.mem_filter, mem_labelledTreesOfSize, mem_leftMul, Finset.mem_map]
      constructor
      · rintro ⟨hsz, a, S, hSL, rfl⟩
        simp only [conc_eq_node, BinaryTree.numNodes] at hsz
        have hSsz : S.numNodes = m := by omega
        exact ⟨(a, S), Finset.mem_product.mpr ⟨Finset.mem_univ a,
          Finset.mem_filter.mpr ⟨mem_labelledTreesOfSize.mpr hSsz, hSL⟩⟩, rfl⟩
      · rintro ⟨⟨a, S⟩, hmem, rfl⟩
        have hS := Finset.mem_filter.mp (Finset.mem_product.mp hmem).2
        have hSsz : S.numNodes = m := mem_labelledTreesOfSize.mp hS.1
        rw [hf]
        exact ⟨by simp [BinaryTree.numNodes, hSsz, hnm], ⟨a, S, hS.2, rfl⟩⟩
    have hsum_eq :
        ∑ t ∈ (labelledTreesOfSize α n).filter (· ∈ leftMul T L), probBSTTree t =
          (1 / (n : ℝ)) * probBSTTree T * probBSTLang m L := by
      rw [hEq, Finset.sum_map, Finset.sum_product]
      have hterm : ∀ a : α, ∀ S ∈ (labelledTreesOfSize α m).filter (· ∈ L),
          probBSTTree (f (a, S)) =
            (1 / ((n : ℝ) * (Fintype.card α : ℝ))) * probBSTTree T * probBSTTree S := by
        intro a S hS
        have hSsz : S.numNodes = m := mem_labelledTreesOfSize.mp (Finset.mem_filter.mp hS).1
        rw [hf, probBSTTree_node, hSsz, hnm]
      have hrew :
          ∑ a : α, ∑ S ∈ (labelledTreesOfSize α m).filter (· ∈ L), probBSTTree (f (a, S)) =
            ∑ _a : α, ∑ S ∈ (labelledTreesOfSize α m).filter (· ∈ L),
              (1 / ((n : ℝ) * (Fintype.card α : ℝ))) * probBSTTree T * probBSTTree S :=
        Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun S hS => hterm a S hS
      rw [hrew]
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, probBSTLang_eq]
      have hσ : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hσ, hn0]
    rw [hsum_eq]
    have hTle : probBSTTree T ≤ 1 := probBSTTree_le_one T
    have hLle : probBSTLang m L ≤ 1 := probBSTLang_le_one m L
    have hLnn : 0 ≤ probBSTLang m L := probBSTLang_nonneg m L
    have hTnn : 0 ≤ probBSTTree T := probBSTTree_nonneg T
    have h1n : 0 ≤ (1 / (n : ℝ)) := by positivity
    calc
      (1 / (n : ℝ)) * probBSTTree T * probBSTLang m L
        ≤ (1 / (n : ℝ)) * 1 * 1 := by
          have hmul1 : (1 / (n : ℝ)) * probBSTTree T ≤ (1 / (n : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hTle h1n
          exact mul_le_mul hmul1 hLle hLnn (by linarith)
      _ = 1 / (n : ℝ) := by ring
  exact squeeze_zero' (Eventually.of_forall fun n => probBSTLang_nonneg n _) hle
    tendsto_one_div_atTop_nhds_zero_nat

/-- The language `R = ∅ · ℬ^Σ` of nonempty binary trees with empty left subtree
(Example 3.14, `ex:bst`, `main.tex:1019-1034`). -/
def emptyLeftTrees {α : Type*} : Set (BinaryTree α) :=
  leftMul .nil Set.univ

/-- Minimal 2-state reduced complete deterministic tree automaton recognizing `emptyLeftTrees`. -/
def emptyLeftAutomaton (α : Type*) : DetTreeAutomaton α Bool where
  delta ql _ _ := ql.isNone
  accept := {true}

/-- **Example 3.14** (`ex:bst`, `main.tex:1019-1034`): the regular language `R` of nonempty trees
with empty left subtree has `ℙ_lim^bst(R) = 0`, yet admits no forbidden subtree and its minimal
reduced deterministic tree automaton has no nonempty rejecting sink. -/
theorem example_bst {α : Type*} [Fintype α] [Nonempty α] :
    (emptyLeftAutomaton α).IsReduced ∧
    (emptyLeftAutomaton α).language = emptyLeftTrees ∧
    IsRegularTreeLang (emptyLeftTrees (α := α)) ∧
    HasBSTAsymptoticProb (emptyLeftTrees (α := α)) 0 ∧
    (∀ S : BinaryTree α, ∃ T ∈ emptyLeftTrees, IsSubtree S T) ∧
    ¬ ∃ V : Set Bool, V.Nonempty ∧ (emptyLeftAutomaton α).IsSink V ∧
        Disjoint V (emptyLeftAutomaton α).accept := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hred : (emptyLeftAutomaton α).IsReduced := by
    rw [DetTreeAutomaton.isReduced_iff]
    intro q
    cases q with
    | true => exact ⟨.node a₀ .nil .nil, by simp [emptyLeftAutomaton]⟩
    | false => exact ⟨.node a₀ (.node a₀ .nil .nil) .nil, by simp [emptyLeftAutomaton]⟩
  have hlang : (emptyLeftAutomaton α).language = emptyLeftTrees := by
    ext t
    rw [DetTreeAutomaton.mem_language_iff, emptyLeftTrees, mem_leftMul]
    cases t with
    | nil =>
      simp [conc_eq_node]
    | node a l r =>
      simp only [DetTreeAutomaton.eval_node, Option.some.injEq, emptyLeftAutomaton,
        Set.mem_singleton_iff, exists_eq_left, conc_eq_node, BinaryTree.node.injEq, Set.mem_univ,
        true_and]
      cases l with
      | nil => simp
      | node _ _ _ => simp
  have hreg : IsRegularTreeLang (emptyLeftTrees (α := α)) :=
    isRegularTreeLang_iff_exists_reduced_det.mpr
      ⟨Bool, inferInstance, emptyLeftAutomaton α, hred, hlang⟩
  have hbst : HasBSTAsymptoticProb (emptyLeftTrees (α := α)) 0 :=
    lem_bst_left .nil Set.univ
  have hnoforb : ∀ S : BinaryTree α, ∃ T ∈ emptyLeftTrees, IsSubtree S T := fun S =>
    ⟨conc a₀ .nil S, by rw [emptyLeftTrees, mem_leftMul]; exact ⟨a₀, S, Set.mem_univ S, rfl⟩,
      IsSubtree.right (IsSubtree.refl S)⟩
  have hnosink : ¬ ∃ V : Set Bool, V.Nonempty ∧ (emptyLeftAutomaton α).IsSink V ∧
      Disjoint V (emptyLeftAutomaton α).accept := by
    rintro ⟨V, ⟨q, hqV⟩, hVsink, hdisj⟩
    have htrue : true ∈ V := by
      have h := ((emptyLeftAutomaton α).isSink_iff V).mp hVsink q hqV none a₀
      simpa [emptyLeftAutomaton] using h.1
    exact Set.disjoint_left.mp hdisj htrue (Set.mem_singleton true)
  exact ⟨hred, hlang, hreg, hbst, hnoforb, hnosink⟩

end Papers.arxiv_2507_03465
