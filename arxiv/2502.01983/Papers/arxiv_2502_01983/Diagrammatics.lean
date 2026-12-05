module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mee Seong Im, Clement Kam, Caden Pici,
   "Diagrammatics of information", arXiv:2502.01983 (v1), https://arxiv.org/abs/2502.01983v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2502_01983.Cathelineau
public import Papers.arxiv_2502_01983.Entropy

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagrammatics of Shannon Entropy, Boundary Wall, and Conditional Entropy

Formalization of the diagrammatic calculus of Sections 5, 6, 7, and 8 of `arXiv:2502.01983v1`.

## Main declarations

- `MergeTree`, `listPotential`, `MergeTree.evalJ_eq_listPotential`, `MergeTree.evalReal_eq`,
  `MergeTree.evalReal_eq_shannonEntropy`: planar binary merge trees, independence of tree
  parenthesization in `CathelineauJ k`, and coboundary evaluation to Shannon entropy.
- `prop_strands_merging_entropy`, `prop_entropy_4_strands`, `prop_entropy_general_case_n`:
  Section 5 propositions for $3$-strand (`fig8_001`), $4$-strand (`fig_1005`), and $n$-strand
  (`fig_1006`) merging diagrams.
- `entropy_special_case_n2`, `fig8_008_bracket_eq_center`, `fig8_008_bracket_center_eq_right`,
  `fig8_008_real_identities`: local symmetry and orientation-reversal defect identities.
- `boundaryWallAbsorb`, `boundaryWallAbsorb_eq_betaEquivJ_symm_evalJ`, `fig5_017_left`,
  `fig5_017_right`, `fig5_016_absorb`, `fig5_016_four_term_relation`, `fig5_102_absorb`:
  Section 6 blue boundary wall absorption into `CathelineauBeta k`.
- `Orient`, `CoOrient`, `Strand`, `Diagram`, `jmath`, `boundaryPotential`,
  `jmath_eq_boundaryPotential_sub`, `jmath_eq_of_same_boundary`, `jmath_self_eq_zero`: Section 7
  monoidal category of additive and multiplicative networks and the Im--Khovanov boundary
  invariance proposition.
- `fig8_003_diagram`, `fig7_005_diagram`, `fig7_001_middle`, `fig7_001_bottom`,
  `fig7_002_diagram`: Section 8 joint and conditional entropy diagrams.

## Source correspondence

Formalizes Section 5 (`section:Shannon_entropy`, `prop:strands_merging_entropy`,
`proposition:entropy_4_strands`, `prop_entropy_general_case_n`, Eq. `entropy_special_case_n2`,
Figures `fig_1001`, `fig_1007`, `fig_1002`, `fig8_001`, `fig_1005`, `fig_1006`, `fig7_003`,
`fig7_004`, `fig8_004`, `fig8_008`), Section 6 (`section_blue_line`, Figures `fig5_017`,
`fig5_016`, `fig5_102`), Section 7 (`section:diagrammatics_vector_space_Jk`, Proposition
(Im--Khovanov)), and Section 8 (conditional entropy diagrams, Figures `fig8_003`, `fig7_005`,
`fig7_001`, `fig7_002`) of `arXiv:2502.01983v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_01983

open scoped BigOperators

private lemma sum_map_mul_left {k : Type*} [Semiring k] (c : k) (xs : List k) :
    (xs.map (c * ·)).sum = c * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

/-! ### Section 5: Planar binary merge trees and diagrammatic Shannon entropy -/

section MergeTrees

/-- Planar binary merge tree whose leaves carry additive strand weights in `k`. -/
inductive MergeTree (k : Type*) : Type _
  | leaf (a : k)
  | merge (left right : MergeTree k)

/-- Total additive weight emerging at the root of a planar binary merge tree. -/
@[expose] def MergeTree.totalWeight {k : Type*} [Add k] : MergeTree k → k
  | .leaf a => a
  | .merge l r => l.totalWeight + r.totalWeight

/-- List of leaf weights of a planar binary merge tree, read left to right. -/
@[expose] def MergeTree.leaves {k : Type*} : MergeTree k → List k
  | .leaf a => [a]
  | .merge l r => l.leaves ++ r.leaves

/-- Total weight of a single leaf. -/
@[simp] theorem MergeTree.totalWeight_leaf {k : Type*} [Add k] (a : k) :
    (MergeTree.leaf a).totalWeight = a := by rfl

/-- Total weight of a merged tree. -/
@[simp] theorem MergeTree.totalWeight_merge {k : Type*} [Add k] (l r : MergeTree k) :
    (MergeTree.merge l r).totalWeight = l.totalWeight + r.totalWeight := by rfl

/-- Leaves of a single leaf. -/
@[simp] theorem MergeTree.leaves_leaf {k : Type*} (a : k) :
    (MergeTree.leaf a).leaves = [a] := by rfl

/-- Leaves of a merged tree. -/
@[simp] theorem MergeTree.leaves_merge {k : Type*} (l r : MergeTree k) :
    (MergeTree.merge l r).leaves = l.leaves ++ r.leaves := by rfl

/-- The total weight at the root of a merge tree equals the sum of its leaf weights. -/
theorem MergeTree.totalWeight_eq_leaves_sum {k : Type*} [AddMonoid k] (T : MergeTree k) :
    T.totalWeight = T.leaves.sum := by
  induction T with
  | leaf a => simp
  | merge l r ihl ihr => simp [ihl, ihr]

/-- Evaluation of a planar binary merge tree in Cathelineau's space $J(\mathbf{k})$, obtained
by summing $\langle w_l, w_r \rangle$ over all internal merge vertices. -/
def MergeTree.evalJ {k : Type*} [Field k] : MergeTree k → CathelineauJ k
  | .leaf _ => 0
  | .merge l r => l.evalJ + r.evalJ + bracket l.totalWeight r.totalWeight

/-- Evaluation of a single leaf in $J(\mathbf{k})$ vanishes. -/
@[simp] theorem MergeTree.evalJ_leaf {k : Type*} [Field k] (a : k) :
    (MergeTree.leaf a).evalJ = 0 := by rfl

/-- Evaluation of a merged tree in $J(\mathbf{k})$. -/
@[simp] theorem MergeTree.evalJ_merge {k : Type*} [Field k] (l r : MergeTree k) :
    (MergeTree.merge l r).evalJ = l.evalJ + r.evalJ + bracket l.totalWeight r.totalWeight := by
  rfl

/-- Real diagrammatic entropy evaluation of a planar binary merge tree. -/
def MergeTree.evalReal (T : MergeTree ℝ) : ℝ :=
  evalRealJ T.evalJ

/-- Real evaluation of a single leaf vanishes. -/
@[simp] theorem MergeTree.evalReal_leaf (a : ℝ) : (MergeTree.leaf a).evalReal = 0 := by
  simp [MergeTree.evalReal]

/-- Real evaluation of a merged tree adds the two subtrees and the root `entropyBracket`. -/
@[simp] theorem MergeTree.evalReal_merge (l r : MergeTree ℝ) :
    (MergeTree.merge l r).evalReal =
      l.evalReal + r.evalReal + entropyBracket l.totalWeight r.totalWeight := by
  simp [MergeTree.evalReal]

/-- Canonical boundary potential of a list of weights in $J(\mathbf{k})$: maps `[]` and `[a]`
to `0`, and `a :: bs` to $\langle a, \sum bs \rangle + \mathrm{listPotential}(bs)$. -/
def listPotential {k : Type*} [Field k] : List k → CathelineauJ k
  | [] => 0
  | a :: bs => bracket a bs.sum + listPotential bs

/-- Boundary potential of the empty list vanishes. -/
@[simp] theorem listPotential_nil {k : Type*} [Field k] :
    listPotential ([] : List k) = 0 := by rfl

/-- Boundary potential of a singleton list vanishes. -/
@[simp] theorem listPotential_singleton {k : Type*} [Field k] (a : k) :
    listPotential [a] = 0 := by simp [listPotential]

/-- Cons recursion for `listPotential`. -/
theorem listPotential_cons {k : Type*} [Field k] (a : k) (bs : List k) :
    listPotential (a :: bs) = bracket a bs.sum + listPotential bs := by rfl

/-- Boundary potential of a two-element list `[a, b]` is $\langle a, b \rangle$. -/
@[simp] theorem listPotential_pair {k : Type*} [Field k] (a b : k) :
    listPotential [a, b] = bracket a b := by simp [listPotential]

/-- Concatenation formula for `listPotential`, proved via the $2$-cocycle relation. -/
theorem listPotential_append {k : Type*} [Field k] (xs ys : List k) :
    listPotential (xs ++ ys) =
      listPotential xs + listPotential ys + bracket xs.sum ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append, listPotential_cons, List.sum_append, List.sum_cons, ih]
    have hcoc := bracket_cocycle a xs.sum ys.sum
    calc
      bracket a (xs.sum + ys.sum) +
          (listPotential xs + listPotential ys + bracket xs.sum ys.sum)
          = (bracket a (xs.sum + ys.sum) + bracket xs.sum ys.sum) +
              (listPotential xs + listPotential ys) := by abel
      _ = (bracket (a + xs.sum) ys.sum + bracket a xs.sum) +
              (listPotential xs + listPotential ys) := by rw [hcoc]
      _ = bracket a xs.sum + listPotential xs + listPotential ys +
              bracket (a + xs.sum) ys.sum := by abel

/-- Scaling formula for `listPotential`, using $\langle c a, c b \rangle = c \langle a, b \rangle$.
-/
theorem listPotential_map_mul {k : Type*} [Field k] (c : k) (xs : List k) :
    listPotential (xs.map (c * ·)) = c • listPotential xs := by
  induction xs with
  | nil => simp
  | cons a bs ih =>
    rw [List.map_cons, listPotential_cons, listPotential_cons, sum_map_mul_left, bracket_smul,
      ih, smul_add]

/-- Real evaluation of `listPotential` telescopes to
$\sum \mathrm{negMulLog}(x_i) - \mathrm{negMulLog}(\sum x_i)$. -/
theorem evalRealJ_listPotential (xs : List ℝ) :
    evalRealJ (listPotential xs) = (xs.map Real.negMulLog).sum - Real.negMulLog xs.sum := by
  induction xs with
  | nil => simp
  | cons a bs ih =>
    rw [listPotential_cons, map_add, evalRealJ_bracket, ih, entropyBracket_eq_negMulLog,
      List.map_cons, List.sum_cons, List.sum_cons]
    ring

/-- Every planar binary merge tree evaluates in $J(\mathbf{k})$ to `listPotential T.leaves`,
independently of the binary tree shape. -/
theorem MergeTree.evalJ_eq_listPotential {k : Type*} [Field k] (T : MergeTree k) :
    T.evalJ = listPotential T.leaves := by
  induction T with
  | leaf a => simp
  | merge l r ihl ihr =>
    rw [evalJ_merge, leaves_merge, listPotential_append, ihl, ihr,
      l.totalWeight_eq_leaves_sum, r.totalWeight_eq_leaves_sum]

/-- Any two planar binary merge trees with the same leaf list agree in $J(\mathbf{k})$. -/
theorem MergeTree.evalJ_eq_of_leaves_eq {k : Type*} [Field k] {T₁ T₂ : MergeTree k}
    (h : T₁.leaves = T₂.leaves) : T₁.evalJ = T₂.evalJ := by
  rw [evalJ_eq_listPotential, evalJ_eq_listPotential, h]

/-- Coboundary formula for real evaluation of any planar binary merge tree:
`T.evalReal = (T.leaves.map Real.negMulLog).sum - Real.negMulLog T.totalWeight`. -/
theorem MergeTree.evalReal_eq (T : MergeTree ℝ) :
    T.evalReal = (T.leaves.map Real.negMulLog).sum - Real.negMulLog T.totalWeight := by
  rw [MergeTree.evalReal, MergeTree.evalJ_eq_listPotential, evalRealJ_listPotential,
    T.totalWeight_eq_leaves_sum]

/-- Every planar binary merge tree whose leaf weights sum to `1` evaluates to the Shannon
entropy of its leaves. -/
theorem MergeTree.evalReal_eq_shannonEntropy (T : MergeTree ℝ) (hsum : T.totalWeight = 1) :
    T.evalReal = (T.leaves.map Real.negMulLog).sum := by
  rw [T.evalReal_eq, hsum, Real.negMulLog_one, sub_zero]

/-! #### Propositions for $3$, $4$, and $n$ strands (`fig8_001`, `fig_1005`, `fig_1006`) -/

/-- Left-hand $3$-strand merging tree in Figure `fig8_001`: $((p_1, p_2), p_3)$. -/
@[expose] def fig8_001_lhs {k : Type*} (p₁ p₂ p₃ : k) : MergeTree k :=
  .merge (.merge (.leaf p₁) (.leaf p₂)) (.leaf p₃)

/-- Right-hand $3$-strand merging tree in Figure `fig8_001`: $(p_1, (p_2, p_3))$. -/
@[expose] def fig8_001_rhs {k : Type*} (p₁ p₂ p₃ : k) : MergeTree k :=
  .merge (.leaf p₁) (.merge (.leaf p₂) (.leaf p₃))

/-- Both sides of Figure `fig8_001` agree in $J(\mathbf{k})$ (`main.tex:1255-1267`). -/
theorem fig8_001_evalJ_eq {k : Type*} [Field k] (p₁ p₂ p₃ : k) :
    (fig8_001_lhs p₁ p₂ p₃).evalJ = (fig8_001_rhs p₁ p₂ p₃).evalJ :=
  MergeTree.evalJ_eq_of_leaves_eq rfl

/-- Explicit vertex sums for the left and right diagrams of Figure `fig8_001`. -/
theorem fig8_001_evalJ_explicit {k : Type*} [Field k] (p₁ p₂ p₃ : k) :
    (fig8_001_lhs p₁ p₂ p₃).evalJ = bracket p₁ p₂ + bracket (p₁ + p₂) p₃ ∧
      (fig8_001_rhs p₁ p₂ p₃).evalJ = bracket p₂ p₃ + bracket p₁ (p₂ + p₃) := by
  simp [fig8_001_lhs, fig8_001_rhs]

/-- Proposition `prop:strands_merging_entropy` (`main.tex:1249-1252`, Figure `fig8_001`): when
$p_1 + p_2 + p_3 = 1$, both sides of Figure `fig8_001` evaluate to Shannon entropy. -/
theorem prop_strands_merging_entropy (p₁ p₂ p₃ : ℝ) (hsum : p₁ + p₂ + p₃ = 1) :
    (fig8_001_lhs p₁ p₂ p₃).evalReal =
        Real.negMulLog p₁ + Real.negMulLog p₂ + Real.negMulLog p₃ ∧
      (fig8_001_rhs p₁ p₂ p₃).evalReal =
        Real.negMulLog p₁ + Real.negMulLog p₂ + Real.negMulLog p₃ := by
  have heval : ∀ T : MergeTree ℝ, T.leaves = [p₁, p₂, p₃] →
      T.evalReal = Real.negMulLog p₁ + Real.negMulLog p₂ + Real.negMulLog p₃ := by
    intro T hleaves
    have htw : T.totalWeight = 1 := by
      rw [T.totalWeight_eq_leaves_sum, hleaves]; simpa [add_assoc] using hsum
    rw [T.evalReal_eq_shannonEntropy htw, hleaves]
    simp [add_assoc]
  exact ⟨heval _ rfl, heval _ rfl⟩

/-- Left $4$-strand tree in Figure `fig_1005`: $(((p_1, p_2), p_3), p_4)$. -/
@[expose] def fig_1005_left {k : Type*} (p₁ p₂ p₃ p₄ : k) : MergeTree k :=
  .merge (.merge (.merge (.leaf p₁) (.leaf p₂)) (.leaf p₃)) (.leaf p₄)

/-- Middle $4$-strand tree in Figure `fig_1005`: $((p_1, p_2), (p_3, p_4))$. -/
@[expose] def fig_1005_mid {k : Type*} (p₁ p₂ p₃ p₄ : k) : MergeTree k :=
  .merge (.merge (.leaf p₁) (.leaf p₂)) (.merge (.leaf p₃) (.leaf p₄))

/-- Right $4$-strand tree in Figure `fig_1005`: $(p_1, (p_2, (p_3, p_4)))$. -/
@[expose] def fig_1005_right {k : Type*} (p₁ p₂ p₃ p₄ : k) : MergeTree k :=
  .merge (.leaf p₁) (.merge (.leaf p₂) (.merge (.leaf p₃) (.leaf p₄)))

/-- Fourth $4$-strand planar binary tree: $((p_1, (p_2, p_3)), p_4)$. -/
@[expose] def mergeTree4_leftRight {k : Type*} (p₁ p₂ p₃ p₄ : k) : MergeTree k :=
  .merge (.merge (.leaf p₁) (.merge (.leaf p₂) (.leaf p₃))) (.leaf p₄)

/-- Fifth $4$-strand planar binary tree: $(p_1, ((p_2, p_3), p_4))$. -/
@[expose] def mergeTree4_rightLeft {k : Type*} (p₁ p₂ p₃ p₄ : k) : MergeTree k :=
  .merge (.leaf p₁) (.merge (.merge (.leaf p₂) (.leaf p₃)) (.leaf p₄))

/-- All five $4$-leaf planar binary merge trees agree in $J(\mathbf{k})$. -/
theorem mergeTree4_all_evalJ_eq {k : Type*} [Field k] (p₁ p₂ p₃ p₄ : k) :
    (fig_1005_left p₁ p₂ p₃ p₄).evalJ = (fig_1005_mid p₁ p₂ p₃ p₄).evalJ ∧
    (fig_1005_mid p₁ p₂ p₃ p₄).evalJ = (fig_1005_right p₁ p₂ p₃ p₄).evalJ ∧
    (fig_1005_right p₁ p₂ p₃ p₄).evalJ = (mergeTree4_leftRight p₁ p₂ p₃ p₄).evalJ ∧
    (mergeTree4_leftRight p₁ p₂ p₃ p₄).evalJ = (mergeTree4_rightLeft p₁ p₂ p₃ p₄).evalJ :=
  ⟨MergeTree.evalJ_eq_of_leaves_eq rfl, MergeTree.evalJ_eq_of_leaves_eq rfl,
   MergeTree.evalJ_eq_of_leaves_eq rfl, MergeTree.evalJ_eq_of_leaves_eq rfl⟩

/-- Proposition `proposition:entropy_4_strands` (`main.tex:1273-1276`, Figure `fig_1005`): for
$p_1 + p_2 + p_3 + p_4 = 1$, all three drawn $4$-strand trees in Figure `fig_1005` as well as
the remaining two planar binary trees evaluate to
$-p_1 \log |p_1| - p_2 \log |p_2| - p_3 \log |p_3| - p_4 \log |p_4|$. -/
theorem prop_entropy_4_strands (p₁ p₂ p₃ p₄ : ℝ) (hsum : p₁ + p₂ + p₃ + p₄ = 1) :
    let H := -p₁ * Real.log |p₁| - p₂ * Real.log |p₂| -
      p₃ * Real.log |p₃| - p₄ * Real.log |p₄|
    (fig_1005_left p₁ p₂ p₃ p₄).evalReal = H ∧
    (fig_1005_mid p₁ p₂ p₃ p₄).evalReal = H ∧
    (fig_1005_right p₁ p₂ p₃ p₄).evalReal = H ∧
    (mergeTree4_leftRight p₁ p₂ p₃ p₄).evalReal = H ∧
    (mergeTree4_rightLeft p₁ p₂ p₃ p₄).evalReal = H := by
  intro H
  have heval : ∀ T : MergeTree ℝ, T.leaves = [p₁, p₂, p₃, p₄] → T.evalReal = H := by
    intro T hleaves
    have htw : T.totalWeight = 1 := by
      rw [T.totalWeight_eq_leaves_sum, hleaves]; simpa [add_assoc] using hsum
    rw [T.evalReal_eq_shannonEntropy htw, hleaves]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Real.negMulLog, H, Real.log_abs]
    ring
  exact ⟨heval _ rfl, heval _ rfl, heval _ rfl, heval _ rfl, heval _ rfl⟩

/-- Left-associated comb merging `a :: bs` from left to right. -/
def MergeTree.ofListLeft {k : Type*} (a : k) (bs : List k) : MergeTree k :=
  bs.foldl (fun acc b ↦ .merge acc (.leaf b)) (.leaf a)

private lemma MergeTree.leaves_foldl_merge {k : Type*} (T : MergeTree k) (bs : List k) :
    (bs.foldl (fun acc b ↦ .merge acc (.leaf b)) T).leaves = T.leaves ++ bs := by
  induction bs generalizing T with
  | nil => simp
  | cons b bs ih => simp [List.foldl_cons, ih, List.append_assoc]

/-- The leaves of `ofListLeft a bs` are `a :: bs`. -/
@[simp] theorem MergeTree.leaves_ofListLeft {k : Type*} (a : k) (bs : List k) :
    (MergeTree.ofListLeft a bs).leaves = a :: bs := by
  simpa [MergeTree.ofListLeft] using MergeTree.leaves_foldl_merge (.leaf a) bs

/-- Right-associated comb merging `a :: bs` from right to left. -/
def MergeTree.ofListRight {k : Type*} : k → List k → MergeTree k
  | a, [] => .leaf a
  | a, b :: bs => .merge (.leaf a) (ofListRight b bs)

/-- The leaves of `ofListRight a bs` are `a :: bs`. -/
@[simp] theorem MergeTree.leaves_ofListRight {k : Type*} (a : k) (bs : List k) :
    (MergeTree.ofListRight a bs).leaves = a :: bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [MergeTree.ofListRight, ih]

/-- Left-comb $n$-strand tree (`fig_1006` left) for `p : Fin n → k` with `n ≥ 1`. -/
def MergeTree.leftComb {k : Type*} {n : ℕ} (p : Fin n → k) (hn : 1 ≤ n) : MergeTree k :=
  ofListLeft (p ⟨0, hn⟩) (List.ofFn p).tail

/-- Right-comb $n$-strand tree (`fig_1006` right) for `p : Fin n → k` with `n ≥ 1`. -/
def MergeTree.rightComb {k : Type*} {n : ℕ} (p : Fin n → k) (hn : 1 ≤ n) : MergeTree k :=
  ofListRight (p ⟨0, hn⟩) (List.ofFn p).tail

/-- Split-comb $n$-strand tree (`fig_1006` middle) merging the prefix of length `r` and the
suffix of length `n - r` separately before combining them (`1 ≤ r < n`). -/
def MergeTree.splitComb {k : Type*} {n : ℕ} (p : Fin n → k) (r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r < n) : MergeTree k :=
  .merge
    (ofListLeft (p ⟨0, by omega⟩) ((List.ofFn p).take r).tail)
    (ofListRight (p ⟨r, hr2⟩) ((List.ofFn p).drop r).tail)

private lemma list_eq_cons_tail_of_getElem {k : Type*} (l : List k) (hpos : 0 < l.length)
    (a : k) (ha : l[0] = a) : l = a :: l.tail := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos hpos
  rw [← ha, ← List.head_eq_getElem_zero hne, List.cons_head_tail]

/-- Leaves of `leftComb p hn` equal `List.ofFn p`. -/
@[simp] theorem MergeTree.leaves_leftComb {k : Type*} {n : ℕ} (p : Fin n → k) (hn : 1 ≤ n) :
    (MergeTree.leftComb p hn).leaves = List.ofFn p := by
  rw [MergeTree.leftComb, leaves_ofListLeft]
  exact (list_eq_cons_tail_of_getElem (List.ofFn p) (by rw [List.length_ofFn]; omega) _
    (by simp)).symm

/-- Leaves of `rightComb p hn` equal `List.ofFn p`. -/
@[simp] theorem MergeTree.leaves_rightComb {k : Type*} {n : ℕ} (p : Fin n → k) (hn : 1 ≤ n) :
    (MergeTree.rightComb p hn).leaves = List.ofFn p := by
  rw [MergeTree.rightComb, leaves_ofListRight]
  exact (list_eq_cons_tail_of_getElem (List.ofFn p) (by rw [List.length_ofFn]; omega) _
    (by simp)).symm

/-- Leaves of `splitComb p r hr1 hr2` equal `List.ofFn p`. -/
@[simp] theorem MergeTree.leaves_splitComb {k : Type*} {n : ℕ} (p : Fin n → k) (r : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r < n) :
    (MergeTree.splitComb p r hr1 hr2).leaves = List.ofFn p := by
  have htake := list_eq_cons_tail_of_getElem ((List.ofFn p).take r)
    (by rw [List.length_take, List.length_ofFn]; omega) (p ⟨0, by omega⟩) (by simp)
  have hdrop := list_eq_cons_tail_of_getElem ((List.ofFn p).drop r)
    (by rw [List.length_drop, List.length_ofFn]; omega) (p ⟨r, hr2⟩) (by simp)
  rw [MergeTree.splitComb, leaves_merge, leaves_ofListLeft, leaves_ofListRight,
    ← htake, ← hdrop, List.take_append_drop]

/-- Any planar binary merge tree with leaf list `List.ofFn p` evaluates to
`InformationTheory.finiteShannonEntropy p` whenever `∑ i, p i = 1`. -/
theorem MergeTree.evalReal_eq_finiteShannonEntropy {n : ℕ} (p : Fin n → ℝ)
    (T : MergeTree ℝ) (hleaves : T.leaves = List.ofFn p) (hsum : ∑ i : Fin n, p i = 1) :
    T.evalReal = InformationTheory.finiteShannonEntropy p := by
  have htw : T.totalWeight = 1 := by
    rw [T.totalWeight_eq_leaves_sum, hleaves, List.sum_ofFn, hsum]
  rw [T.evalReal_eq_shannonEntropy htw, hleaves, List.map_ofFn, List.sum_ofFn,
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]
  rfl

/-- Proposition `prop_entropy_general_case_n` (`main.tex:1353-1356`, Figure `fig_1006`): for
`p : Fin n → ℝ` summing to `1`, the left-comb, right-comb, and split-comb $n$-strand diagrams
all evaluate to `InformationTheory.finiteShannonEntropy p`. -/
theorem prop_entropy_general_case_n {n : ℕ} (p : Fin n → ℝ) (hn : 1 ≤ n)
    (hsum : ∑ i : Fin n, p i = 1) :
    (MergeTree.leftComb p hn).evalReal = InformationTheory.finiteShannonEntropy p ∧
    (MergeTree.rightComb p hn).evalReal = InformationTheory.finiteShannonEntropy p ∧
    (∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < n),
      (MergeTree.splitComb p r hr1 hr2).evalReal = InformationTheory.finiteShannonEntropy p) :=
  ⟨MergeTree.evalReal_eq_finiteShannonEntropy p _ (MergeTree.leaves_leftComb p hn) hsum,
   MergeTree.evalReal_eq_finiteShannonEntropy p _ (MergeTree.leaves_rightComb p hn) hsum,
   fun r hr1 hr2 ↦
     MergeTree.evalReal_eq_finiteShannonEntropy p _ (MergeTree.leaves_splitComb p r hr1 hr2) hsum⟩

/-! #### Local symmetry and orientation-reversal defect identities (`fig8_008`) -/

/-- Equation `entropy_special_case_n2` (`main.tex:1365-1367`): symmetry of `entropyBracket`
yields $(a + b) H(a / (a + b)) = (a + b) H(b / (a + b))$ for all $a, b \in \mathbb{R}$. -/
theorem entropy_special_case_n2 (a b : ℝ) :
    (a + b) * Real.binEntropy (a / (a + b)) = (a + b) * Real.binEntropy (b / (a + b)) := by
  by_cases h : a + b = 0
  · simp [h]
  · have hba : b + a ≠ 0 := by rwa [add_comm]
    calc
      (a + b) * Real.binEntropy (a / (a + b)) = entropyBracket a b :=
        (entropyBracket_of_add_ne_zero h).symm
      _ = entropyBracket b a := entropyBracket_comm a b
      _ = (b + a) * Real.binEntropy (b / (b + a)) := entropyBracket_of_add_ne_zero hba
      _ = (a + b) * Real.binEntropy (b / (a + b)) := by rw [add_comm b a]

/-- Specialization of Eq. `entropy_special_case_n2` (`main.tex:1369-1372`) at $a = p, b = 1 - p$.
-/
theorem entropy_special_case_n2_one_sub (p : ℝ) :
    entropyBracket p (1 - p) = entropyBracket (1 - p) p ∧
      Real.binEntropy p = Real.binEntropy (1 - p) :=
  ⟨entropyBracket_comm p (1 - p), binEntropy_symm p⟩

/-- Figure `fig8_008` left-to-center identity in $J(\mathbf{k})$ (`main.tex:1383-1384`):
$\langle p - q, 1 - p \rangle = \langle q - 1, p - q \rangle$. -/
theorem fig8_008_bracket_eq_center {k : Type*} [Field k] [CharZero k] (p q : k) :
    bracket (p - q) (1 - p) = bracket (q - 1) (p - q) := by
  have hneg : -((p - q) + (1 - p)) = q - 1 := by ring
  rw [bracket_eq_neg_add_left (p - q) (1 - p), hneg]

/-- Figure `fig8_008` center-to-right identity in $J(\mathbf{k})$ (`main.tex:1384-1385`):
$\langle q - 1, p - q \rangle = \langle p - q, q - 1 \rangle$. -/
theorem fig8_008_bracket_center_eq_right {k : Type*} [Field k] (p q : k) :
    bracket (q - 1) (p - q) = bracket (p - q) (q - 1) :=
  bracket_comm (q - 1) (p - q)

/-- Full $3$-term defect expressions for Figure `fig8_008` center and right (`main.tex:1383-1385`)
in $J(\mathbf{k})$ over a field of characteristic $0$. -/
theorem fig8_008_bracket_full {k : Type*} [Field k] [CharZero k] (p q : k) :
    bracket (p - q) (1 - p) =
        bracket (q - 1) (p - q) + bracket (p - 1) (1 - p) - bracket (q - 1) (1 - q) ∧
      bracket (p - q) (1 - p) =
        bracket (p - q) (q - 1) + bracket (1 - p) (p - 1) - bracket (1 - q) (q - 1) := by
  have hp : p - 1 = -(1 - p) := by ring
  have hq : q - 1 = -(1 - q) := by ring
  refine ⟨?_, ?_⟩
  · rw [hp, hq, bracket_self_neg, bracket_self_neg, add_zero, sub_zero, ← hq]
    exact fig8_008_bracket_eq_center p q
  · rw [hp, hq, bracket_neg_self, bracket_neg_self, add_zero, sub_zero, ← hq,
      ← fig8_008_bracket_center_eq_right]
    exact fig8_008_bracket_eq_center p q

/-- Real entropy identities from Figure `fig8_008` (`main.tex:1386-1389`):
$(1 - q) H((p - q) / (1 - q)) = (p - 1) H((q - 1) / (p - 1)) = (p - 1) H((p - q) / (p - 1))$. -/
theorem fig8_008_real_identities (p q : ℝ) :
    (1 - q) * Real.binEntropy ((p - q) / (1 - q)) =
        (p - 1) * Real.binEntropy ((q - 1) / (p - 1)) ∧
      (p - 1) * Real.binEntropy ((q - 1) / (p - 1)) =
        (p - 1) * Real.binEntropy ((p - q) / (p - 1)) := by
  have hbr : ∀ x y : ℝ, (x + y) * Real.binEntropy (x / (x + y)) = entropyBracket x y := fun x y ↦
    by by_cases h : x + y = 0
       · rw [h, zero_mul, entropyBracket_of_add_eq_zero h]
       · exact (entropyBracket_of_add_ne_zero h).symm
  have h1 : (1 - q) * Real.binEntropy ((p - q) / (1 - q)) = entropyBracket (p - q) (1 - p) := by
    have hs : (p - q) + (1 - p) = 1 - q := by ring
    rw [← hs, hbr]
  have h2 : (p - 1) * Real.binEntropy ((q - 1) / (p - 1)) = entropyBracket (q - 1) (p - q) := by
    have hs : (q - 1) + (p - q) = p - 1 := by ring
    rw [← hs, hbr]
  have h3 : (p - 1) * Real.binEntropy ((p - q) / (p - 1)) = entropyBracket (p - q) (q - 1) := by
    have hs : (p - q) + (q - 1) = p - 1 := by ring
    rw [← hs, hbr]
  rw [h1, h2, h3]
  exact ⟨by simpa using congrArg evalRealJ (fig8_008_bracket_eq_center p q),
    by simpa using congrArg evalRealJ (fig8_008_bracket_center_eq_right p q)⟩

end MergeTrees

/-! ### Section 6: Boundary wall absorption (`fig5_017`, `fig5_016`, `fig5_102`) -/

section BoundaryWall

/-- Floating defect in $\beta(\mathbf{k})$ emitted when a single additive merge vertex of
weights `a` and `b` is absorbed into the blue boundary wall (`fig5_017` left). -/
def boundaryWallVertex {k : Type*} [Field k] (a b : k) : CathelineauBeta k :=
  by classical exact if a + b = 0 then 0 else (a + b) • betaGen (a / (a + b))

/-- Evaluation of `boundaryWallVertex` when `a + b = 0`. -/
theorem boundaryWallVertex_of_add_eq_zero {k : Type*} [Field k] {a b : k} (h : a + b = 0) :
    boundaryWallVertex a b = 0 := by classical simp [boundaryWallVertex, h]

/-- Evaluation of `boundaryWallVertex` when `a + b ≠ 0`. -/
theorem boundaryWallVertex_of_add_ne_zero {k : Type*} [Field k] {a b : k} (h : a + b ≠ 0) :
    boundaryWallVertex a b = (a + b) • betaGen (a / (a + b)) := by
  classical simp [boundaryWallVertex, h]

/-- Total floating defect in $\beta(\mathbf{k})$ emitted when all additive vertices of a
planar binary merge tree `T` are absorbed into the blue boundary wall. -/
def boundaryWallAbsorb {k : Type*} [Field k] : MergeTree k → CathelineauBeta k
  | .leaf _ => 0
  | .merge l r =>
      boundaryWallAbsorb l + boundaryWallAbsorb r +
        boundaryWallVertex l.totalWeight r.totalWeight

/-- Absorption of a single leaf emits `0`. -/
@[simp] theorem boundaryWallAbsorb_leaf {k : Type*} [Field k] (a : k) :
    boundaryWallAbsorb (MergeTree.leaf a) = 0 := by rfl

/-- Absorption of a merged tree adds the subtree emissions and the root vertex emission. -/
@[simp] theorem boundaryWallAbsorb_merge {k : Type*} [Field k] (l r : MergeTree k) :
    boundaryWallAbsorb (MergeTree.merge l r) =
      boundaryWallAbsorb l + boundaryWallAbsorb r +
        boundaryWallVertex l.totalWeight r.totalWeight := by rfl

/-- Each absorbed vertex agrees with `betaEquivJ.symm (bracket a b)`. -/
theorem boundaryWallVertex_eq_betaEquivJ_symm {k : Type*} [Field k] [CharZero k] (a b : k) :
    boundaryWallVertex a b = betaEquivJ.symm (bracket a b) := by
  by_cases h : a + b = 0
  · rw [boundaryWallVertex_of_add_eq_zero h, betaEquivJ_symm_bracket_of_add_eq_zero h]
  · rw [boundaryWallVertex_of_add_ne_zero h, betaEquivJ_symm_bracket_of_add_ne_zero h]

/-- Boundary wall absorption of any merge tree equals `betaEquivJ.symm T.evalJ`. -/
theorem boundaryWallAbsorb_eq_betaEquivJ_symm_evalJ {k : Type*} [Field k] [CharZero k]
    (T : MergeTree k) :
    boundaryWallAbsorb T = betaEquivJ.symm T.evalJ := by
  induction T with
  | leaf a => simp
  | merge l r ihl ihr =>
    simp only [boundaryWallAbsorb_merge, MergeTree.evalJ_merge, map_add, ihl, ihr,
      boundaryWallVertex_eq_betaEquivJ_symm]

/-- Real evaluation of boundary wall absorption coincides with `T.evalReal`. -/
theorem evalRealBeta_boundaryWallAbsorb (T : MergeTree ℝ) :
    evalRealBeta (boundaryWallAbsorb T) = T.evalReal := by
  rw [boundaryWallAbsorb_eq_betaEquivJ_symm_evalJ, ← evalRealJ_betaEquivJ,
    LinearEquiv.apply_symm_apply, MergeTree.evalReal]

/-- Figure `fig5_017` left (`main.tex:1400`): absorbing a single merge of weights `a` and `b`
with `a + b ≠ 0` emits $(a + b)[a / (a + b)] \in \beta(\mathbf{k})$. -/
theorem fig5_017_left {k : Type*} [Field k] {a b : k} (hab : a + b ≠ 0) :
    boundaryWallAbsorb (MergeTree.merge (.leaf a) (.leaf b)) =
      (a + b) • betaGen (a / (a + b)) := by
  simp [boundaryWallVertex_of_add_ne_zero hab]

/-- Merge tree of Figure `fig5_017` right: $((b, (a - b, b - a)), 1 - b)$. -/
@[expose] def fig5_017_right_tree {k : Type*} [Sub k] [One k] (a b : k) : MergeTree k :=
  .merge (.merge (.leaf b) (.merge (.leaf (a - b)) (.leaf (b - a)))) (.leaf (1 - b))

/-- Figure `fig5_017` right (`main.tex:1400`): absorbing `((b, (a - b, b - a)), 1 - b)` emits
the single floating defect $[b] \in \beta(\mathbf{k})$. -/
theorem fig5_017_right {k : Type*} [Field k] (a b : k) :
    boundaryWallAbsorb (fig5_017_right_tree a b) = betaGen b := by
  have h0 : (a - b) + (b - a) = 0 := by ring
  have hmid : boundaryWallVertex b ((a - b) + (b - a)) = 0 := by
    rw [h0]
    by_cases hb : b = 0
    · subst hb; exact boundaryWallVertex_of_add_eq_zero (add_zero 0)
    · rw [boundaryWallVertex_of_add_ne_zero (by rwa [add_zero]), add_zero, div_self hb,
        betaGen_one, smul_zero]
  have htop : b + (1 - b) = 1 := by ring
  simp only [fig5_017_right_tree, boundaryWallAbsorb_merge, boundaryWallAbsorb_leaf,
    MergeTree.totalWeight_merge, MergeTree.totalWeight_leaf,
    boundaryWallVertex_of_add_eq_zero h0, hmid, zero_add, add_zero]
  rw [h0, add_zero, boundaryWallVertex_of_add_ne_zero (htop.symm ▸ one_ne_zero), htop, one_smul,
    div_one]

/-- Merge tree of Figure `fig5_016`: $((b, a - b), (b - a, 1 - b))$. -/
@[expose] def fig5_016_tree {k : Type*} [Sub k] [One k] (a b : k) : MergeTree k :=
  .merge (.merge (.leaf b) (.leaf (a - b))) (.merge (.leaf (b - a)) (.leaf (1 - b)))

/-- Figure `fig5_016` (`main.tex:1404`): absorbing `((b, a - b), (b - a, 1 - b))` emits
$a[b / a] + (1 - a)[(1 - b) / (1 - a)] + [a]$ in $\beta(\mathbf{k})$ when $a \notin \{0, 1\}$. -/
theorem fig5_016_absorb {k : Type*} [Field k] [CharZero k] {a b : k}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    boundaryWallAbsorb (fig5_016_tree a b) =
      a • betaGen (b / a) + (1 - a) • betaGen ((1 - b) / (1 - a)) + betaGen a := by
  have hl : b + (a - b) = a := by ring
  have hr : (b - a) + (1 - b) = 1 - a := by ring
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha1)
  have htop : a + (1 - a) = 1 := by ring
  have hsym : betaGen ((b - a) / (1 - a)) = betaGen ((1 - b) / (1 - a)) := by
    rw [betaGen_one_sub ((b - a) / (1 - a))]
    congr 1; field_simp [h1a]; ring
  simp only [fig5_016_tree, boundaryWallAbsorb_merge, boundaryWallAbsorb_leaf,
    MergeTree.totalWeight_merge, MergeTree.totalWeight_leaf, zero_add]
  rw [boundaryWallVertex_of_add_ne_zero (hl.symm ▸ ha0),
    boundaryWallVertex_of_add_ne_zero (hr.symm ▸ h1a), hl, hr,
    boundaryWallVertex_of_add_ne_zero (htop.symm ▸ one_ne_zero), htop, one_smul, div_one, hsym]

/-- Equating boundary wall absorption of `fig5_016_tree` and `fig5_017_right_tree` reproduces
the $4$-term relation in $\beta(\mathbf{k})$. -/
theorem fig5_016_four_term_relation {k : Type*} [Field k] [CharZero k] {a b : k}
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    betaGen a - betaGen b + a • betaGen (b / a) +
      (1 - a) • betaGen ((1 - b) / (1 - a)) = 0 := by
  have heq : boundaryWallAbsorb (fig5_016_tree a b) =
      boundaryWallAbsorb (fig5_017_right_tree a b) := by
    rw [boundaryWallAbsorb_eq_betaEquivJ_symm_evalJ, boundaryWallAbsorb_eq_betaEquivJ_symm_evalJ,
      MergeTree.evalJ_eq_of_leaves_eq (T₁ := fig5_016_tree a b) (T₂ := fig5_017_right_tree a b)
        rfl]
  rw [fig5_016_absorb ha0 ha1, fig5_017_right] at heq
  have hsub := sub_eq_zero.mpr heq
  abel_nf at hsub ⊢
  exact hsub

/-- Figure `fig5_102` (`main.tex:1408`): absorbing the $n$-strand left comb of probabilities
summing to `1` into the blue boundary wall yields Shannon entropy upon real evaluation. -/
theorem fig5_102_absorb {n : ℕ} (p : Fin n → ℝ) (hn : 1 ≤ n) (hsum : ∑ i : Fin n, p i = 1) :
    evalRealBeta (boundaryWallAbsorb (MergeTree.leftComb p hn)) =
      InformationTheory.finiteShannonEntropy p := by
  rw [evalRealBeta_boundaryWallAbsorb]
  exact (prop_entropy_general_case_n p hn hsum).1

end BoundaryWall

/-! ### Section 7: Monoidal category of diagrams and the Im--Khovanov proposition -/

section MonoidalDiagrams

/-- Orientation of a black additive strand (`up` or `down`). -/
inductive Orient : Type | up | down deriving DecidableEq

/-- Normal co-orientation of a red wavy multiplicative strand (`left` or `right`). -/
inductive CoOrient : Type | left | right deriving DecidableEq

/-- Generating object of the monoidal category of diagrams (`main.tex:1430`): an oriented
additive strand labeled by `a : k` or a co-oriented multiplicative strand labeled by `c : kˣ`. -/
inductive Strand (k : Type*) [Field k] : Type _
  | add (o : Orient) (a : k)
  | mul (co : CoOrient) (c : kˣ)

/-- Effective multiplicative weight of a red strand (`c` if left, `c⁻¹` if right; `fig_1001`). -/
@[expose] def coWeight {k : Type*} [Field k] : CoOrient → kˣ → kˣ
  | .left, c => c
  | .right, c => c⁻¹

/-- Signed additive weight of a black strand (`+a` if up, `-a` if down). -/
@[expose] def signedWeight {k : Type*} [Field k] : Orient → k → k
  | .up, a => a
  | .down, a => -a

private lemma signedWeight_up {k : Type*} [Field k] (a : k) : signedWeight .up a = a := rfl

private lemma signedWeight_down {k : Type*} [Field k] (a : k) : signedWeight .down a = -a := rfl

private lemma signedWeight_mul {k : Type*} [Field k] (w : k) (o : Orient) (a : k) :
    signedWeight o (w * a) = w * signedWeight o a := by cases o <;> simp [signedWeight]

private lemma signedWeight_zero {k : Type*} [Field k] (o : Orient) :
    signedWeight o (0 : k) = 0 := by cases o <;> simp [signedWeight]

private lemma bracket_neg_neg {k : Type*} [Field k] (a b : k) :
    bracket (-a) (-b) = -bracket a b := by
  calc
    bracket (-a) (-b) = bracket ((-1 : k) * a) ((-1 : k) * b) := by simp
    _ = (-1 : k) • bracket a b := bracket_smul (-1) a b
    _ = -bracket a b := neg_one_smul k _

/-- Total effective multiplicative weight of a boundary object `X : List (Strand k)`. -/
@[expose] def totalMulWeight {k : Type*} [Field k] : List (Strand k) → kˣ
  | [] => 1
  | .add _ _ :: xs => totalMulWeight xs
  | .mul co c :: xs => coWeight co c * totalMulWeight xs

/-- `totalMulWeight` is multiplicative under concatenation of boundary objects. -/
theorem totalMulWeight_append {k : Type*} [Field k] (X₁ X₂ : List (Strand k)) :
    totalMulWeight (X₁ ++ X₂) = totalMulWeight X₁ * totalMulWeight X₂ := by
  induction X₁ with
  | nil => simp [totalMulWeight]
  | cons s xs ih => cases s <;> simp [totalMulWeight, ih, mul_assoc]

/-- Auxiliary left-to-right pass rescaling each additive strand's signed weight by the product
of effective multiplicative weights to its left, starting from accumulated scalar `w`. -/
def leftRescaledWeightsAux {k : Type*} [Field k] (w : k) : List (Strand k) → List k
  | [] => []
  | .add o a :: xs => (w * signedWeight o a) :: leftRescaledWeightsAux w xs
  | .mul co c :: xs => leftRescaledWeightsAux (w * (coWeight co c : k)) xs

/-- List of left-rescaled signed additive weights of a boundary object `X : List (Strand k)`. -/
def leftRescaledWeights {k : Type*} [Field k] (X : List (Strand k)) : List k :=
  leftRescaledWeightsAux 1 X

private lemma leftRescaledWeightsAux_mul {k : Type*} [Field k] (w₁ w₂ : k)
    (X : List (Strand k)) :
    leftRescaledWeightsAux (w₁ * w₂) X = (leftRescaledWeightsAux w₂ X).map (w₁ * ·) := by
  induction X generalizing w₂ with
  | nil => rfl
  | cons s xs ih => cases s <;> simp [leftRescaledWeightsAux, mul_assoc, ih]

private lemma leftRescaledWeightsAux_append {k : Type*} [Field k] (w : k)
    (X₁ X₂ : List (Strand k)) :
    leftRescaledWeightsAux w (X₁ ++ X₂) =
      leftRescaledWeightsAux w X₁ ++
        leftRescaledWeightsAux (w * (totalMulWeight X₁ : k)) X₂ := by
  induction X₁ generalizing w with
  | nil => simp [leftRescaledWeightsAux, totalMulWeight]
  | cons s xs ih =>
    cases s with
    | add o a => simp [leftRescaledWeightsAux, totalMulWeight, ih]
    | mul co c =>
      simp only [List.cons_append, leftRescaledWeightsAux, totalMulWeight, Units.val_mul,
        ← mul_assoc]
      exact ih (w * (coWeight co c : k))

/-- Left-rescaled weights of a tensor product `X₁ ++ X₂`. -/
theorem leftRescaledWeights_append {k : Type*} [Field k] (X₁ X₂ : List (Strand k)) :
    leftRescaledWeights (X₁ ++ X₂) =
      leftRescaledWeights X₁ ++
        (leftRescaledWeights X₂).map ((totalMulWeight X₁ : k) * ·) := by
  unfold leftRescaledWeights
  rw [leftRescaledWeightsAux_append, one_mul, ← leftRescaledWeightsAux_mul, mul_one]

/-- Boundary potential of an object `X : List (Strand k)` in $J(\mathbf{k})$. -/
def boundaryPotential {k : Type*} [Field k] (X : List (Strand k)) : CathelineauJ k :=
  listPotential (leftRescaledWeights X)

/-- Tensor-product formula for `boundaryPotential`. -/
theorem boundaryPotential_append {k : Type*} [Field k] (X₁ X₂ : List (Strand k)) :
    boundaryPotential (X₁ ++ X₂) =
      boundaryPotential X₁ + (totalMulWeight X₁ : k) • boundaryPotential X₂ +
        bracket (leftRescaledWeights X₁).sum
          ((totalMulWeight X₁ : k) * (leftRescaledWeights X₂).sum) := by
  simp only [boundaryPotential, leftRescaledWeights_append, listPotential_append,
    listPotential_map_mul, sum_map_mul_left]

/-- Morphisms of the monoidal category of additive and multiplicative diagrams (`fig_1001`,
`fig_1007`, `fig_1002`, `fig7_003`, `fig7_004`, `fig8_004`, `fig8_008`). -/
inductive Diagram (k : Type*) [Field k] : List (Strand k) → List (Strand k) → Type _
  | id (X : List (Strand k)) : Diagram k X X
  | addMergeUp (a b : k) : Diagram k [.add .up a, .add .up b] [.add .up (a + b)]
  | addSplitUp (a b : k) : Diagram k [.add .up (a + b)] [.add .up a, .add .up b]
  | addMergeDown (a b : k) : Diagram k [.add .down (a + b)] [.add .down a, .add .down b]
  | addSplitDown (a b : k) : Diagram k [.add .down a, .add .down b] [.add .down (a + b)]
  | addCrossAdd (o₁ o₂ : Orient) (a b : k) :
      Diagram k [.add o₁ a, .add o₂ b] [.add o₂ b, .add o₁ a]
  | mulCrossMul (co₁ co₂ : CoOrient) (c₁ c₂ : kˣ) :
      Diagram k [.mul co₁ c₁, .mul co₂ c₂] [.mul co₂ c₂, .mul co₁ c₁]
  | mulAddCross (co : CoOrient) (c : kˣ) (o : Orient) (a : k) :
      Diagram k [.mul co c, .add o a] [.add o ((coWeight co c : k) * a), .mul co c]
  | addMulCross (o : Orient) (a : k) (co : CoOrient) (c : kˣ) :
      Diagram k [.add o ((coWeight co c : k) * a), .mul co c] [.mul co c, .add o a]
  | mulMerge (c₁ c₂ : kˣ) : Diagram k [.mul .left c₁, .mul .left c₂] [.mul .left (c₁ * c₂)]
  | mulSplit (c₁ c₂ : kˣ) : Diagram k [.mul .left (c₁ * c₂)] [.mul .left c₁, .mul .left c₂]
  | mulFlip (c : kˣ) : Diagram k [.mul .left c] [.mul .right c⁻¹]
  | mulFlipInv (c : kˣ) : Diagram k [.mul .right c] [.mul .left c⁻¹]
  | zeroBirth (o : Orient) : Diagram k [] [.add o 0]
  | zeroDeath (o : Orient) : Diagram k [.add o 0] []
  | orientDotUpDown (a : k) : Diagram k [.add .up a] [.add .down (-a)]
  | orientDotDownUp (a : k) : Diagram k [.add .down a] [.add .up (-a)]
  | cap (a : k) : Diagram k [.add .up a, .add .down a] []
  | cup (a : k) : Diagram k [] [.add .down a, .add .up a]
  | tensor {X₁ Y₁ X₂ Y₂ : List (Strand k)} (γ₁ : Diagram k X₁ Y₁) (γ₂ : Diagram k X₂ Y₂) :
      Diagram k (X₁ ++ X₂) (Y₁ ++ Y₂)
  | comp {X Y Z : List (Strand k)} (γ₁ : Diagram k X Y) (γ₂ : Diagram k Y Z) :
      Diagram k X Z

/-- Re-index the source boundary of a diagram along an equality of boundary lists. -/
def Diagram.castSrc {k : Type*} [Field k] {X X' Y : List (Strand k)}
    (h : X = X') (γ : Diagram k X Y) : Diagram k X' Y := h ▸ γ

/-- Re-index the target boundary of a diagram along an equality of boundary lists. -/
def Diagram.castTgt {k : Type*} [Field k] {X Y Y' : List (Strand k)}
    (h : Y = Y') (γ : Diagram k X Y) : Diagram k X Y' := h ▸ γ

/-- The diagrammatic invariant $\jmath : \mathsf{Diagrams} \to J(\mathbf{k})$
(`main.tex:1422-1426`), evaluating
$\sum_{p \in \mathrm{add}(\gamma)} s(p) \omega(p, \gamma) \langle a_p, b_p \rangle$. -/
def jmath {k : Type*} [Field k] : {X Y : List (Strand k)} → Diagram k X Y → CathelineauJ k
  | _, _, .id _ => 0
  | _, _, .addMergeUp a b => bracket a b
  | _, _, .addSplitUp a b => -bracket a b
  | _, _, .addMergeDown a b => bracket a b
  | _, _, .addSplitDown a b => -bracket a b
  | _, _, .addCrossAdd _ _ _ _ => 0
  | _, _, .mulCrossMul _ _ _ _ => 0
  | _, _, .mulAddCross _ _ _ _ => 0
  | _, _, .addMulCross _ _ _ _ => 0
  | _, _, .mulMerge _ _ => 0
  | _, _, .mulSplit _ _ => 0
  | _, _, .mulFlip _ => 0
  | _, _, .mulFlipInv _ => 0
  | _, _, .zeroBirth _ => 0
  | _, _, .zeroDeath _ => 0
  | _, _, .orientDotUpDown _ => 0
  | _, _, .orientDotDownUp _ => 0
  | _, _, .cap _ => 0
  | _, _, .cup _ => 0
  | _, _, .tensor (X₁ := X₁) γ₁ γ₂ => jmath γ₁ + (totalMulWeight X₁ : k) • jmath γ₂
  | _, _, .comp γ₁ γ₂ => jmath γ₁ + jmath γ₂

/-- Re-indexing the source boundary preserves `jmath`. -/
@[simp] theorem jmath_castSrc {k : Type*} [Field k] {X X' Y : List (Strand k)}
    (h : X = X') (γ : Diagram k X Y) : jmath (γ.castSrc h) = jmath γ := by subst h; rfl

/-- Re-indexing the target boundary preserves `jmath`. -/
@[simp] theorem jmath_castTgt {k : Type*} [Field k] {X Y Y' : List (Strand k)}
    (h : Y = Y') (γ : Diagram k X Y) : jmath (γ.castTgt h) = jmath γ := by subst h; rfl

/-- Conservation of total multiplicative weight across every diagram morphism. -/
theorem totalMulWeight_eq {k : Type*} [Field k] {X Y : List (Strand k)} (γ : Diagram k X Y) :
    totalMulWeight X = totalMulWeight Y := by
  induction γ with
  | tensor _ _ ih₁ ih₂ => simp [totalMulWeight_append, ih₁, ih₂]
  | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | _ => simp [totalMulWeight, coWeight, mul_comm]

/-- Conservation of total left-rescaled additive weight across every diagram morphism. -/
theorem sum_leftRescaledWeights_eq {k : Type*} [Field k] {X Y : List (Strand k)}
    (γ : Diagram k X Y) :
    (leftRescaledWeights X).sum = (leftRescaledWeights Y).sum := by
  induction γ with
  | tensor γ₁ _ ih₁ ih₂ =>
    simp only [leftRescaledWeights_append, List.sum_append, sum_map_mul_left, ih₁, ih₂,
      totalMulWeight_eq γ₁]
  | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | _ =>
    simp [leftRescaledWeights, leftRescaledWeightsAux, signedWeight_up, signedWeight_down,
      signedWeight_mul, signedWeight_zero, add_comm]

/-- Coboundary theorem: for every morphism `γ : Diagram k X Y` over a field of characteristic
$0$, $\jmath(\gamma)$ equals the difference of boundary potentials of `X` and `Y`. -/
theorem jmath_eq_boundaryPotential_sub {k : Type*} [Field k] [CharZero k]
    {X Y : List (Strand k)} (γ : Diagram k X Y) :
    jmath γ = boundaryPotential X - boundaryPotential Y := by
  induction γ with
  | addCrossAdd o₁ o₂ a b =>
    simp [jmath, boundaryPotential, leftRescaledWeights, leftRescaledWeightsAux,
      bracket_comm (signedWeight o₁ a) (signedWeight o₂ b)]
  | tensor γ₁ γ₂ ih₁ ih₂ =>
    rw [jmath, ih₁, ih₂, boundaryPotential_append, boundaryPotential_append,
      totalMulWeight_eq γ₁, sum_leftRescaledWeights_eq γ₁, sum_leftRescaledWeights_eq γ₂,
      smul_sub]
    abel
  | comp _ _ ih₁ ih₂ => rw [jmath, ih₁, ih₂]; abel
  | _ =>
    simp [jmath, boundaryPotential, leftRescaledWeights, leftRescaledWeightsAux, signedWeight_up,
      signedWeight_down, bracket_neg_neg]

/-- Proposition (Im--Khovanov) (`main.tex:1433-1435`): over a field of characteristic $0$, the
invariant $\jmath(\gamma) \in J(\mathbf{k})$ depends only on the source and target boundary
objects of $\gamma$. -/
theorem jmath_eq_of_same_boundary {k : Type*} [Field k] [CharZero k]
    {X Y : List (Strand k)} (γ₁ γ₂ : Diagram k X Y) :
    jmath γ₁ = jmath γ₂ := by
  rw [jmath_eq_boundaryPotential_sub γ₁, jmath_eq_boundaryPotential_sub γ₂]

/-- Corollary: every endomorphism `γ : Diagram k X X` satisfies $\jmath(\gamma) = 0$
(covering `fig7_003` left and `fig7_002`). -/
theorem jmath_self_eq_zero {k : Type*} [Field k] [CharZero k]
    {X : List (Strand k)} (γ : Diagram k X X) :
    jmath γ = 0 := by
  rw [jmath_eq_boundaryPotential_sub γ, sub_self]

/-- Embedding of any planar binary merge tree into the monoidal category `Diagram k`. -/
def MergeTree.toDiagram {k : Type*} [Field k] :
    (T : MergeTree k) → Diagram k (T.leaves.map (.add .up ·)) [.add .up T.totalWeight]
  | .leaf a => .id [.add .up a]
  | .merge l r =>
      Diagram.castSrc (by simp)
        (Diagram.comp (Diagram.tensor l.toDiagram r.toDiagram)
          (Diagram.addMergeUp l.totalWeight r.totalWeight))

private lemma totalMulWeight_map_add {k : Type*} [Field k] (o : Orient) (xs : List k) :
    totalMulWeight (xs.map (.add o ·)) = 1 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simpa [totalMulWeight] using ih

/-- Evaluating `jmath` on `T.toDiagram` recovers `T.evalJ`. -/
theorem jmath_toDiagram {k : Type*} [Field k] (T : MergeTree k) :
    jmath T.toDiagram = T.evalJ := by
  induction T with
  | leaf a => rfl
  | merge l r ihl ihr =>
    simp [MergeTree.toDiagram, jmath, totalMulWeight_map_add, ihl, ihr]

/-- Figure `fig7_003` left (`main.tex:1374`): merging $x_1, x_2$ and splitting back into
$x_1, x_2$ is an endomorphism with $\jmath = 0$. -/
theorem fig7_003_left_eq_zero {k : Type*} [Field k] [CharZero k] (x₁ x₂ : k) :
    jmath (Diagram.comp (Diagram.addMergeUp x₁ x₂) (Diagram.addSplitUp x₁ x₂)) = 0 :=
  jmath_self_eq_zero _

/-- Figure `fig_1002` bottom left (`main.tex:1238`): sliding a multiplicative red strand of
weight `c` past an additive merge yields $\langle c a, c b \rangle = c \langle a, b \rangle$
via `jmath_eq_of_same_boundary`. -/
theorem fig_1002_scaling_diagram {k : Type*} [Field k] [CharZero k] (c : kˣ) (a b : k) :
    let s₁ : Diagram k [.mul .left c, .add .up a, .add .up b]
        [.add .up ((c : k) * a), .mul .left c, .add .up b] :=
      Diagram.tensor (Diagram.mulAddCross .left c .up a) (Diagram.id [.add .up b])
    let s₂ : Diagram k [.add .up ((c : k) * a), .mul .left c, .add .up b]
        [.add .up ((c : k) * a), .add .up ((c : k) * b), .mul .left c] :=
      Diagram.tensor (Diagram.id [.add .up ((c : k) * a)]) (Diagram.mulAddCross .left c .up b)
    let s₃ : Diagram k [.add .up ((c : k) * a), .add .up ((c : k) * b), .mul .left c]
        [.add .up ((c : k) * a + (c : k) * b), .mul .left c] :=
      Diagram.tensor (Diagram.addMergeUp ((c : k) * a) ((c : k) * b)) (Diagram.id [.mul .left c])
    let s₄ : Diagram k [.add .up ((c : k) * a + (c : k) * b), .mul .left c]
        [.mul .left c, .add .up (a + b)] :=
      Diagram.castSrc (by rw [← mul_add]; rfl) (Diagram.addMulCross .up (a + b) .left c)
    let γ_left := Diagram.comp s₁ (Diagram.comp s₂ (Diagram.comp s₃ s₄))
    let γ_right : Diagram k [.mul .left c, .add .up a, .add .up b]
        [.mul .left c, .add .up (a + b)] :=
      Diagram.tensor (Diagram.id [.mul .left c]) (Diagram.addMergeUp a b)
    jmath γ_left = jmath γ_right ∧
      jmath γ_left = bracket ((c : k) * a) ((c : k) * b) ∧
      jmath γ_right = (c : k) • bracket a b := by
  intro s₁ s₂ s₃ s₄ γ_left γ_right
  refine ⟨jmath_eq_of_same_boundary γ_left γ_right, ?_, ?_⟩
  · simp [γ_left, s₁, s₂, s₃, s₄, jmath, totalMulWeight]
  · simp [γ_right, jmath, totalMulWeight, coWeight]

end MonoidalDiagrams

/-! ### Section 8: Joint and conditional entropy diagrams (`fig8_003`, `fig7_005`, `fig7_001`,
`fig7_002`) -/

section ConditionalEntropyDiagrams

/-- Figure `fig8_003` (`main.tex:1457, 1462`): $2 \times 2$ joint entropy diagram merging
$(p_{11}, p_{21})$ and $(p_{12}, p_{22})$ and then combining the two row marginals. -/
def fig8_003_diagram (p : Fin 2 → Fin 2 → ℝ) :
    Diagram ℝ
      [.add .up (p 0 0), .add .up (p 1 0), .add .up (p 0 1), .add .up (p 1 1)]
      [.add .up ((p 0 0 + p 1 0) + (p 0 1 + p 1 1))] :=
  Diagram.comp
    (Diagram.tensor (Diagram.addMergeUp (p 0 0) (p 1 0))
      (Diagram.addMergeUp (p 0 1) (p 1 1)))
    (Diagram.addMergeUp (p 0 0 + p 1 0) (p 0 1 + p 1 1))

/-- Figure `fig8_003` evaluates via `evalRealJ ∘ jmath` to `jointShannonEntropy p`. -/
theorem fig8_003_eval (p : Fin 2 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 2, ∑ j : Fin 2, p i j = 1) :
    evalRealJ (jmath (fig8_003_diagram p)) = jointShannonEntropy p := by
  rw [jointShannonEntropy_two_eq p hsum]
  simp [fig8_003_diagram, jmath, totalMulWeight]

/-- Helper merging three upward additive strands left-to-right: $((a, b), c) \mapsto a + b + c$.
-/
def merge3Up {k : Type*} [Field k] (a b c : k) :
    Diagram k [.add .up a, .add .up b, .add .up c] [.add .up (a + b + c)] :=
  Diagram.comp
    (Diagram.tensor (Diagram.addMergeUp a b) (Diagram.id [.add .up c]))
    (Diagram.addMergeUp (a + b) c)

/-- Helper splitting one upward additive strand into three: $a + b + c \mapsto ((a, b), c)$. -/
def split3Up {k : Type*} [Field k] (a b c : k) :
    Diagram k [.add .up (a + b + c)] [.add .up a, .add .up b, .add .up c] :=
  Diagram.comp
    (Diagram.addSplitUp (a + b) c)
    (Diagram.tensor (Diagram.addSplitUp a b) (Diagram.id [.add .up c]))

/-- Canonical $3 \times 2$ input boundary of upward additive strands (row-major order:
$p_{11}, p_{21}, p_{31}, p_{12}, p_{22}, p_{32}$) for Figures `fig7_005`, `fig7_001`, and
`fig7_002`. -/
@[expose] def jointGrid3x2 (p : Fin 3 → Fin 2 → ℝ) : List (Strand ℝ) :=
  [.add .up (p 0 0), .add .up (p 1 0), .add .up (p 2 0),
   .add .up (p 0 1), .add .up (p 1 1), .add .up (p 2 1)]

private lemma sum3x2_row_eq (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    (p 0 0 + p 1 0 + p 2 0) + (p 0 1 + p 1 1 + p 2 1) = 1 := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_two] at hsum; linarith

private lemma sum3x2_col_eq (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    (p 0 0 + p 0 1) + (p 1 0 + p 1 1) + (p 2 0 + p 2 1) = 1 := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_two] at hsum; linarith

/-- Virtual-crossing permutation reordering `jointGrid3x2 p` from row-major to column-major
order $[p_{11}, p_{12}, p_{21}, p_{22}, p_{31}, p_{32}]$. -/
def gridReorderRowToCol (p : Fin 3 → Fin 2 → ℝ) :
    Diagram ℝ (jointGrid3x2 p)
      [.add .up (p 0 0), .add .up (p 0 1), .add .up (p 1 0),
       .add .up (p 1 1), .add .up (p 2 0), .add .up (p 2 1)] :=
  Diagram.comp
    (Diagram.tensor (Diagram.id [.add .up (p 0 0), .add .up (p 1 0)])
      (Diagram.tensor (Diagram.addCrossAdd .up .up (p 2 0) (p 0 1))
        (Diagram.id [.add .up (p 1 1), .add .up (p 2 1)])))
    (Diagram.tensor (Diagram.id [.add .up (p 0 0)])
      (Diagram.tensor (Diagram.addCrossAdd .up .up (p 1 0) (p 0 1))
        (Diagram.tensor (Diagram.addCrossAdd .up .up (p 2 0) (p 1 1))
          (Diagram.id [.add .up (p 2 1)]))))

/-- Inverse virtual-crossing permutation reordering column-major order back to `jointGrid3x2 p`.
-/
def gridReorderColToRow (p : Fin 3 → Fin 2 → ℝ) :
    Diagram ℝ
      [.add .up (p 0 0), .add .up (p 0 1), .add .up (p 1 0),
       .add .up (p 1 1), .add .up (p 2 0), .add .up (p 2 1)]
      (jointGrid3x2 p) :=
  Diagram.comp
    (Diagram.tensor (Diagram.id [.add .up (p 0 0)])
      (Diagram.tensor (Diagram.addCrossAdd .up .up (p 0 1) (p 1 0))
        (Diagram.tensor (Diagram.addCrossAdd .up .up (p 1 1) (p 2 0))
          (Diagram.id [.add .up (p 2 1)]))))
    (Diagram.tensor (Diagram.id [.add .up (p 0 0), .add .up (p 1 0)])
      (Diagram.tensor (Diagram.addCrossAdd .up .up (p 0 1) (p 2 0))
        (Diagram.id [.add .up (p 1 1), .add .up (p 2 1)])))

/-- Figure `fig7_005` (`main.tex:1460, 1467`): groups the $3 \times 2$ joint probabilities along
$X$ within each $Y$-row to produce the two $Y$-marginals $\mathsf{y}_1, \mathsf{y}_2$. -/
def fig7_005_diagram (p : Fin 3 → Fin 2 → ℝ) :
    Diagram ℝ (jointGrid3x2 p)
      [.add .up (p 0 0 + p 1 0 + p 2 0), .add .up (p 0 1 + p 1 1 + p 2 1)] :=
  Diagram.tensor (merge3Up (p 0 0) (p 1 0) (p 2 0)) (merge3Up (p 0 1) (p 1 1) (p 2 1))

/-- Top merge in Figure `fig7_001` middle combining the two $Y$-marginals into `1`. -/
def fig7_001_middle_top (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    Diagram ℝ [.add .up (p 0 0 + p 1 0 + p 2 0), .add .up (p 0 1 + p 1 1 + p 2 1)]
      [.add .up 1] :=
  Diagram.castTgt (by rw [sum3x2_row_eq p hsum])
    (Diagram.addMergeUp (p 0 0 + p 1 0 + p 2 0) (p 0 1 + p 1 1 + p 2 1))

/-- Figure `fig7_001` middle (`main.tex:1468, 1472`): full $3 \times 2$ diagram decomposing
$H(X, Y) = H(X \mid Y) + H(Y)$. -/
def fig7_001_middle (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    Diagram ℝ (jointGrid3x2 p) [.add .up 1] :=
  Diagram.comp (fig7_005_diagram p) (fig7_001_middle_top p hsum)

/-- Lower part of Figure `fig7_001` bottom: groups along $Y$ within each $X$-column to produce
the three $X$-marginals $\mathsf{x}_1, \mathsf{x}_2, \mathsf{x}_3$. -/
def fig7_001_bottom_cond (p : Fin 3 → Fin 2 → ℝ) :
    Diagram ℝ (jointGrid3x2 p)
      [.add .up (p 0 0 + p 0 1), .add .up (p 1 0 + p 1 1), .add .up (p 2 0 + p 2 1)] :=
  Diagram.comp (gridReorderRowToCol p)
    (Diagram.tensor (Diagram.addMergeUp (p 0 0) (p 0 1))
      (Diagram.tensor (Diagram.addMergeUp (p 1 0) (p 1 1))
        (Diagram.addMergeUp (p 2 0) (p 2 1))))

/-- Top part of Figure `fig7_001` bottom: merges the three $X$-marginals into `1`. -/
def fig7_001_bottom_top (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    Diagram ℝ
      [.add .up (p 0 0 + p 0 1), .add .up (p 1 0 + p 1 1), .add .up (p 2 0 + p 2 1)]
      [.add .up 1] :=
  Diagram.castTgt (by rw [sum3x2_col_eq p hsum])
    (merge3Up (p 0 0 + p 0 1) (p 1 0 + p 1 1) (p 2 0 + p 2 1))

/-- Figure `fig7_001` bottom (`main.tex:1468, 1472`): full $3 \times 2$ diagram decomposing
$H(X, Y) = H(Y \mid X) + H(X)$. -/
def fig7_001_bottom (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    Diagram ℝ (jointGrid3x2 p) [.add .up 1] :=
  Diagram.comp (fig7_001_bottom_cond p) (fig7_001_bottom_top p hsum)

/-- Figure `fig7_005` evaluates via `evalRealJ ∘ jmath` to $H(X \mid Y) = H(X, Y) - H(Y)$. -/
theorem fig7_005_eval (p : Fin 3 → Fin 2 → ℝ) :
    evalRealJ (jmath (fig7_005_diagram p)) =
      jointShannonEntropy p -
        InformationTheory.finiteShannonEntropy (fun j : Fin 2 ↦ ∑ i : Fin 3, p i j) := by
  simp only [fig7_005_diagram, merge3Up, jmath, totalMulWeight, Units.val_one, one_smul,
    add_zero, map_add, evalRealJ_bracket, entropyBracket_eq_negMulLog,
    jointShannonEntropy_eq_sum_negMulLog, InformationTheory.finiteShannonEntropy_eq_sum_negMulLog,
    Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- The top merge of Figure `fig7_001` middle evaluates to the marginal entropy $H(Y)$. -/
theorem fig7_001_middle_top_eval (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    evalRealJ (jmath (fig7_001_middle_top p hsum)) =
      InformationTheory.finiteShannonEntropy (fun j : Fin 2 ↦ ∑ i : Fin 3, p i j) := by
  simp only [fig7_001_middle_top, jmath_castTgt, jmath, evalRealJ_bracket,
    entropyBracket_eq_negMulLog, sum3x2_row_eq p hsum, Real.negMulLog_one, sub_zero,
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The lower part of Figure `fig7_001` bottom evaluates to $H(Y \mid X) = H(X, Y) - H(X)$. -/
theorem fig7_001_bottom_cond_eval (p : Fin 3 → Fin 2 → ℝ) :
    evalRealJ (jmath (fig7_001_bottom_cond p)) =
      jointShannonEntropy p -
        InformationTheory.finiteShannonEntropy (fun i : Fin 3 ↦ ∑ j : Fin 2, p i j) := by
  simp only [fig7_001_bottom_cond, gridReorderRowToCol, jmath, totalMulWeight, Units.val_one,
    one_smul, add_zero, zero_add, map_add, evalRealJ_bracket, entropyBracket_eq_negMulLog,
    jointShannonEntropy_eq_sum_negMulLog, InformationTheory.finiteShannonEntropy_eq_sum_negMulLog,
    Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- The top part of Figure `fig7_001` bottom evaluates to the marginal entropy $H(X)$. -/
theorem fig7_001_bottom_top_eval (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    evalRealJ (jmath (fig7_001_bottom_top p hsum)) =
      InformationTheory.finiteShannonEntropy (fun i : Fin 3 ↦ ∑ j : Fin 2, p i j) := by
  simp only [fig7_001_bottom_top, merge3Up, jmath_castTgt, jmath, totalMulWeight,
    Units.val_one, one_smul, add_zero, map_add, evalRealJ_bracket, entropyBracket_eq_negMulLog,
    sum3x2_col_eq p hsum, Real.negMulLog_one,
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Both diagrams of Figure `fig7_001` have identical `jmath` in $J(\mathbb{R})$ and both
evaluate to `jointShannonEntropy p`, realizing $H(X, Y) = H(X \mid Y) + H(Y) = H(Y \mid X) +
H(X)$. -/
theorem fig7_001_eval (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    jmath (fig7_001_middle p hsum) = jmath (fig7_001_bottom p hsum) ∧
    evalRealJ (jmath (fig7_001_middle p hsum)) = jointShannonEntropy p ∧
    evalRealJ (jmath (fig7_001_bottom p hsum)) = jointShannonEntropy p := by
  refine ⟨jmath_eq_of_same_boundary _ _, ?_, ?_⟩
  · rw [fig7_001_middle, jmath, map_add, fig7_005_eval, fig7_001_middle_top_eval p hsum]; ring
  · rw [fig7_001_bottom, jmath, map_add, fig7_001_bottom_cond_eval,
      fig7_001_bottom_top_eval p hsum]
    ring

/-- Inverted top part of Figure `fig7_001` bottom (used in Figure `fig7_002`), splitting `1`
into the three $X$-marginals with contribution $-H(X)$. -/
def fig7_001_bottom_inv_top (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    Diagram ℝ [.add .up 1]
      [.add .up (p 0 0 + p 0 1), .add .up (p 1 0 + p 1 1), .add .up (p 2 0 + p 2 1)] :=
  Diagram.castSrc (by rw [sum3x2_col_eq p hsum])
    (split3Up (p 0 0 + p 0 1) (p 1 0 + p 1 1) (p 2 0 + p 2 1))

/-- Inverted lower part of Figure `fig7_001` bottom (used in Figure `fig7_002`), splitting the
three $X$-marginals back into `jointGrid3x2 p` with contribution $-H(Y \mid X)$. -/
def fig7_001_bottom_inv_cond (p : Fin 3 → Fin 2 → ℝ) :
    Diagram ℝ
      [.add .up (p 0 0 + p 0 1), .add .up (p 1 0 + p 1 1), .add .up (p 2 0 + p 2 1)]
      (jointGrid3x2 p) :=
  Diagram.comp
    (Diagram.tensor (Diagram.addSplitUp (p 0 0) (p 0 1))
      (Diagram.tensor (Diagram.addSplitUp (p 1 0) (p 1 1))
        (Diagram.addSplitUp (p 2 0) (p 2 1))))
    (gridReorderColToRow p)

/-- Inverted Figure `fig7_001` bottom diagram from `[.add .up 1]` to `jointGrid3x2 p`. -/
def fig7_001_bottom_inv (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    Diagram ℝ [.add .up 1] (jointGrid3x2 p) :=
  Diagram.comp (fig7_001_bottom_inv_top p hsum) (fig7_001_bottom_inv_cond p)

/-- Figure `fig7_002` (`main.tex:1469, 1474`): composition of `fig7_001_middle` with the
inverted `fig7_001_bottom`, forming an endomorphism of `jointGrid3x2 p`. -/
def fig7_002_diagram (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    Diagram ℝ (jointGrid3x2 p) (jointGrid3x2 p) :=
  Diagram.comp (fig7_001_middle p hsum) (fig7_001_bottom_inv p hsum)

/-- The two upper slices of Figure `fig7_002` evaluate to $-H(X)$ and $-H(Y \mid X)$. -/
theorem fig7_002_upper_slices_eval (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    evalRealJ (jmath (fig7_001_bottom_inv_top p hsum)) =
        -InformationTheory.finiteShannonEntropy (fun i : Fin 3 ↦ ∑ j : Fin 2, p i j) ∧
      evalRealJ (jmath (fig7_001_bottom_inv_cond p)) =
        -(jointShannonEntropy p -
          InformationTheory.finiteShannonEntropy (fun i : Fin 3 ↦ ∑ j : Fin 2, p i j)) := by
  refine ⟨?_, ?_⟩
  · simp only [fig7_001_bottom_inv_top, split3Up, jmath_castSrc, jmath, totalMulWeight,
      Units.val_one, one_smul, add_zero, map_add, map_neg, evalRealJ_bracket,
      entropyBracket_eq_negMulLog, sum3x2_col_eq p hsum, Real.negMulLog_one,
      InformationTheory.finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  · simp only [fig7_001_bottom_inv_cond, gridReorderColToRow, jmath, totalMulWeight,
      Units.val_one, one_smul, add_zero, map_add, map_neg, evalRealJ_bracket,
      entropyBracket_eq_negMulLog, jointShannonEntropy_eq_sum_negMulLog,
      InformationTheory.finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_three, Fin.sum_univ_two]
    ring

/-- Figure `fig7_002` (`main.tex:1469, 1474`): because the top and bottom boundaries of
`fig7_002_diagram` coincide, its invariant in $J(\mathbb{R})$ and real evaluation vanish. -/
theorem fig7_002_jmath_eq_zero (p : Fin 3 → Fin 2 → ℝ)
    (hsum : ∑ i : Fin 3, ∑ j : Fin 2, p i j = 1) :
    jmath (fig7_002_diagram p hsum) = 0 ∧
      evalRealJ (jmath (fig7_002_diagram p hsum)) = 0 :=
  ⟨jmath_self_eq_zero _, by rw [jmath_self_eq_zero, map_zero]⟩

end ConditionalEntropyDiagrams

end Papers.arxiv_2502_01983
