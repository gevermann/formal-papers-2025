module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nassim Athmouni, "Explicit
   Baker--Campbell--Hausdorff Radii in Special Banach--Malcev Algebras of Shifts",
   arXiv:2511.06357, https://arxiv.org/abs/2511.06357v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06357.Defs
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Catalan Majorization and Convergence of the Non-Associative BCH Series

Formalization of Section 3.1 (Lemma 3.1, Theorem 3.2, Figure 1, Corollary 3.4, and Figure 2) of
Nassim Athmouni, *Explicit Baker–Campbell–Hausdorff Radii in Special Banach–Malcev Algebras of
Shifts* (`arXiv:2511.06357v1`), under standard Lean axioms:

1. **Binary tree commutators and Lemma 3.1**: leaf labelings
   `Fin t.numLeaves → Bool` on `BinaryTree Unit`, iterated operation/commutator evaluation
   `evalTreeOp` / `evalTreeBracket`, verification of Figure 1,
   monomial norm estimate `‖evalTreeBracket x y t w‖ ≤ B ^ t.numNodes * ‖x‖ ^ n_x * ‖y‖ ^ n_y`,
   Lemma 3.1 (`‖evalTreeBracket x y t w‖ ≤ B ^ (n - 1) * (‖x‖ + ‖y‖) ^ n`), and exact binomial
   summation over all `2 ^ n` leaf labelings.
2. **Catalan majorization and Theorem 3.2**: Catalan bounds, boundary
   summability at `|r| = 1 / 4` vs. divergence for `r > 1 / 4`, homogeneous BCH components
   `bchHomogeneous`, truncated polynomial integrators `bchTrunc`, full BCH sum `bchSeries`,
   Step 2 bound `‖bchHomogeneous α x y n‖ ≤ K * catalan (n - 1) * B ^ (n - 1) * (‖x‖ + ‖y‖) ^ n`,
   absolute convergence for `B * (‖x‖ + ‖y‖) < 1 / (4 * K)` and on closed sub-diamonds (including
   over `ℂ`, `tendsto_bchTrunc_bchSeries_complex` and `map_bchSeries_of_malcevHom_of_rclike`),
   compatibility with continuous `MalcevHom` embeddings into `AltMalcev A`, and repaired
   Corollary 3.4 (`‖x‖, ‖y‖ < ρ / 2`) + inscribed Euclidean ball (`‖x‖^2 + ‖y‖^2 < ρ^2 / 2`) +
   unhalved-box counterexample `exists_box_outside_bchDiamond`.

## Main declarations

- `Papers.arxiv_2511_06357.evalTreeOp`, `Papers.arxiv_2511_06357.evalTreeBracket`,
  `Papers.arxiv_2511_06357.norm_evalTreeBracket_le`
- `Papers.arxiv_2511_06357.summable_catalan_mul_pow_quarter`,
  `Papers.arxiv_2511_06357.not_summable_catalan_mul_pow_of_gt_quarter`
- `Papers.arxiv_2511_06357.bchHomogeneous`, `Papers.arxiv_2511_06357.bchTrunc`,
  `Papers.arxiv_2511_06357.bchSeries`, `Papers.arxiv_2511_06357.norm_bchHomogeneous_le`
- `Papers.arxiv_2511_06357.summable_norm_bchHomogeneous`,
  `Papers.arxiv_2511_06357.summable_norm_bchHomogeneous_closedDiamond`,
  `Papers.arxiv_2511_06357.map_bchSeries_of_malcevHom`,
  `Papers.arxiv_2511_06357.tendsto_bchTrunc_bchSeries_of_normedSpace`,
  `Papers.arxiv_2511_06357.tendsto_bchTrunc_bchSeries_complex`,
  `Papers.arxiv_2511_06357.map_bchSeries_of_malcevHom_of_rclike`
- `Papers.arxiv_2511_06357.summable_bchHomogeneous_of_norm_lt_half_bchRadius`,
  `Papers.arxiv_2511_06357.summable_bchHomogeneous_of_sq_add_sq_lt`,
  `Papers.arxiv_2511_06357.exists_box_outside_bchDiamond`

## Source correspondence

- `main.tex` (`arXiv:2511.06357v1`), Section 3.1 (lines 217–393): Lemma 3.1, Theorem 3.2,
  Figure 1, Corollary 3.4, and Figure 2.

## Formalization Notes

- In `main.tex:333` and `main.tex:1115`, the Catalan series `∑_{k ≥ 0} C_k z^k` is stated to
  converge iff `|z| < 1 / 4` and to diverge at `z = 1 / 4`; it converges absolutely for
  `|z| ≤ 1 / 4` (`summable_catalan_mul_pow_quarter`) and diverges for `z > 1 / 4`
  (`not_summable_catalan_mul_pow_of_gt_quarter`).
- In Corollary 3.4 (`main.tex:356–358`) and Figure 2 (`main.tex:374–388`), `‖x‖ < ρ` and `‖y‖ < ρ`
  with `ρ = 1 / (4 K B)` yields `B (‖x‖ + ‖y‖) < 1 / (2 K)` rather than `< 1 / (4 K)`
  (`exists_box_outside_bchDiamond`); the sharp symmetric box inside the diamond is
  `‖x‖, ‖y‖ < ρ / 2 = 1 / (8 K B)` (`main.tex:1354`), and the largest inscribed Euclidean ball is
  `‖x‖^2 + ‖y‖^2 < ρ^2 / 2`.
-/

public noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2511_06357

/-! ### 1. Labeled binary trees, Figure 1, and Lemma 3.1 -/

section BinaryTreeEstimates

/-- Number of `x`-leaves (`false`) in a leaf labeling `w : Fin n → Bool`. -/
@[nolint defsWithUnderscore]
def countX {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ w i = false).card

/-- Number of `y`-leaves (`true`) in a leaf labeling `w : Fin n → Bool`. -/
@[nolint defsWithUnderscore]
def countY {n : ℕ} (w : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ w i = true).card

/-- The `x`-leaf and `y`-leaf counts partition all `n` leaves. -/
theorem countX_add_countY {n : ℕ} (w : Fin n → Bool) : countX w + countY w = n := by
  rw [countX, countY]
  have hcompl : (Finset.univ.filter fun i : Fin n ↦ w i = true) =
      (Finset.univ.filter fun i : Fin n ↦ w i = false)ᶜ := by
    ext i
    cases h : w i <;> simp [h]
  rw [hcompl, Finset.card_add_card_compl, Fintype.card_fin]

/-- Product representation `∏ i, (if w i then ry else rx) = rx ^ countX w * ry ^ countY w`. -/
theorem prod_ite_eq_pow_countX_mul_pow_countY {n : ℕ} (rx ry : ℝ) (w : Fin n → Bool) :
    (∏ i : Fin n, if w i then ry else rx) = rx ^ countX w * ry ^ countY w := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm, countX, countY]
  congr 2

/-- Exact binomial sum of leaf monomials over all `2 ^ n` labelings `w : Fin n → Bool`. -/
theorem sum_pow_countX_mul_pow_countY (n : ℕ) (rx ry : ℝ) :
    (∑ w : Fin n → Bool, rx ^ countX w * ry ^ countY w) = (rx + ry) ^ n := by
  simp_rw [← prod_ite_eq_pow_countX_mul_pow_countY]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) ↦ if b then ry else rx)]
  simp [add_comm]

/-- Unique leaf index `0` of `BinaryTree.nil`. -/
@[nolint defsWithUnderscore]
def nilLeafIdx : Fin (BinaryTree.nil (α := Unit)).numLeaves :=
  ⟨0, by decide⟩

/-- Definitional characterization of `nilLeafIdx`. -/
theorem nilLeafIdx_def :
    nilLeafIdx = (⟨0, by decide⟩ : Fin (BinaryTree.nil (α := Unit)).numLeaves) := by rfl

/-- Underlying natural index of `nilLeafIdx` is `0`. -/
@[simp, grind =]
theorem nilLeafIdx_val : nilLeafIdx.1 = 0 := by rfl

/-- Left-subtree restriction of a leaf labeling on `BinaryTree.node () l r`. -/
@[nolint defsWithUnderscore]
def leftLabeling {l r : BinaryTree Unit}
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) : Fin l.numLeaves → Bool :=
  fun i ↦ w (Fin.castAdd r.numLeaves i)

/-- Definitional characterization of `leftLabeling`. -/
theorem leftLabeling_def {l r : BinaryTree Unit}
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) :
    leftLabeling w = fun i ↦ w (Fin.castAdd r.numLeaves i) := by rfl

/-- Evaluation formula for `leftLabeling`. -/
@[simp, grind =]
theorem leftLabeling_apply {l r : BinaryTree Unit}
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) (i : Fin l.numLeaves) :
    leftLabeling w i = w (Fin.castAdd r.numLeaves i) := by rfl

/-- Right-subtree restriction of a leaf labeling on `BinaryTree.node () l r`. -/
@[nolint defsWithUnderscore]
def rightLabeling {l r : BinaryTree Unit}
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) : Fin r.numLeaves → Bool :=
  fun j ↦ w (Fin.natAdd l.numLeaves j)

/-- Definitional characterization of `rightLabeling`. -/
theorem rightLabeling_def {l r : BinaryTree Unit}
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) :
    rightLabeling w = fun j ↦ w (Fin.natAdd l.numLeaves j) := by rfl

/-- Evaluation formula for `rightLabeling`. -/
@[simp, grind =]
theorem rightLabeling_apply {l r : BinaryTree Unit}
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) (j : Fin r.numLeaves) :
    rightLabeling w j = w (Fin.natAdd l.numLeaves j) := by rfl

/-- Recursive evaluation of a binary operation `op : M → M → M` along a full binary tree
`t : BinaryTree Unit` with `{x, y}` leaf labeling `w : Fin t.numLeaves → Bool`. -/
@[nolint defsWithUnderscore]
def evalTreeOp {M : Type*} (op : M → M → M) (x y : M) :
    (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → M
  | .nil, w => if w nilLeafIdx then y else x
  | .node () l r, w =>
      op (evalTreeOp op x y l (leftLabeling w)) (evalTreeOp op x y r (rightLabeling w))

/-- Evaluation of `evalTreeOp` on a single leaf `.nil`. -/
@[simp, grind =]
theorem evalTreeOp_nil {M : Type*} (op : M → M → M) (x y : M)
    (w : Fin (BinaryTree.nil (α := Unit)).numLeaves → Bool) :
    evalTreeOp op x y .nil w = if w nilLeafIdx then y else x := by rfl

/-- Evaluation of `evalTreeOp` on an internal node `.node () l r`. -/
@[simp, grind =]
theorem evalTreeOp_node {M : Type*} (op : M → M → M) (x y : M) (l r : BinaryTree Unit)
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) :
    evalTreeOp op x y (.node () l r) w =
      op (evalTreeOp op x y l (leftLabeling w)) (evalTreeOp op x y r (rightLabeling w)) := by rfl

/-- Nested commutator `[x, y]_T` prescribed by a full binary tree `t : BinaryTree Unit` and leaf
labeling `w : Fin t.numLeaves → Bool` (`main.tex:230–234`, `278–281`). -/
@[nolint defsWithUnderscore]
def evalTreeBracket {M : Type*} [Bracket M M] (x y : M)
    (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool) : M :=
  evalTreeOp (fun u v ↦ ⁅u, v⁆) x y t w

/-- Evaluation of `evalTreeBracket` on a leaf `.nil`. -/
@[simp, grind =]
theorem evalTreeBracket_nil {M : Type*} [Bracket M M] (x y : M)
    (w : Fin (BinaryTree.nil (α := Unit)).numLeaves → Bool) :
    evalTreeBracket x y .nil w = if w nilLeafIdx then y else x := by rfl

/-- Evaluation of `evalTreeBracket` on an internal node `.node () l r`. -/
@[simp, grind =]
theorem evalTreeBracket_node {M : Type*} [Bracket M M] (x y : M) (l r : BinaryTree Unit)
    (w : Fin (BinaryTree.node () l r).numLeaves → Bool) :
    evalTreeBracket x y (.node () l r) w =
      ⁅evalTreeBracket x y l (leftLabeling w), evalTreeBracket x y r (rightLabeling w)⁆ := by rfl

/-- Figure 1 (`main.tex:284–316`) left-comb trees on `n = 2, 3, 4`
leaves evaluate to `⁅x, y⁆`, `⁅⁅x, y⁆, x⁆`, and `⁅⁅⁅x, y⁆, x⁆, y⁆`. -/
theorem evalTreeBracket_fig1 {M : Type*} [Bracket M M] (x y : M) :
    let t2 : BinaryTree Unit := .node () .nil .nil
    let t3 : BinaryTree Unit := .node () t2 .nil
    let t4 : BinaryTree Unit := .node () t3 .nil
    evalTreeBracket x y t2 (fun i ↦ ![false, true] ⟨i.1, i.2⟩) = ⁅x, y⁆ ∧
      evalTreeBracket x y t3 (fun i ↦ ![false, true, false] ⟨i.1, i.2⟩) = ⁅⁅x, y⁆, x⁆ ∧
      evalTreeBracket x y t4 (fun i ↦ ![false, true, false, true] ⟨i.1, i.2⟩) =
        ⁅⁅⁅x, y⁆, x⁆, y⁆ := by
  simp [evalTreeBracket, evalTreeOp, leftLabeling, rightLabeling, nilLeafIdx]

/-- Monomial arborescent bound for any normed binary operation `‖op u v‖ ≤ B * ‖u‖ * ‖v‖`:
`‖evalTreeOp op x y t w‖ ≤ B ^ t.numNodes * (‖x‖ ^ countX w * ‖y‖ ^ countY w)`. -/
theorem norm_evalTreeOp_le_monomial {M : Type*} [SeminormedAddCommGroup M] (op : M → M → M)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u v : M, ‖op u v‖ ≤ B * ‖u‖ * ‖v‖) (x y : M)
    (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool) :
    ‖evalTreeOp op x y t w‖ ≤ B ^ t.numNodes * (‖x‖ ^ countX w * ‖y‖ ^ countY w) := by
  rw [← prod_ite_eq_pow_countX_mul_pow_countY]
  induction t with
  | nil =>
    have hfin : (Finset.univ : Finset (Fin (BinaryTree.nil (α := Unit)).numLeaves)) =
        {nilLeafIdx} := by decide
    rw [evalTreeOp_nil, BinaryTree.numNodes, pow_zero, one_mul, hfin, Finset.prod_singleton]
    cases w nilLeafIdx <;> simp
  | node u l r ihl ihr =>
    cases u
    have hl := ihl (leftLabeling w)
    have hr := ihr (rightLabeling w)
    have hprod_split :
        (∏ i : Fin (l.numLeaves + r.numLeaves), if w i then ‖y‖ else ‖x‖) =
          (∏ i : Fin l.numLeaves, if leftLabeling w i then ‖y‖ else ‖x‖) *
            (∏ j : Fin r.numLeaves, if rightLabeling w j then ‖y‖ else ‖x‖) :=
      Fin.prod_univ_add (fun i ↦ if w i then ‖y‖ else ‖x‖)
    have hl_prod_nn : 0 ≤ ∏ i : Fin l.numLeaves, if leftLabeling w i then ‖y‖ else ‖x‖ :=
      Finset.prod_nonneg fun i _ ↦ by cases leftLabeling w i <;> exact norm_nonneg _
    calc ‖evalTreeOp op x y (.node () l r) w‖
        ≤ B * ‖evalTreeOp op x y l (leftLabeling w)‖ *
            ‖evalTreeOp op x y r (rightLabeling w)‖ := hB _ _
      _ ≤ B * (B ^ l.numNodes * ∏ i : Fin l.numLeaves, if leftLabeling w i then ‖y‖ else ‖x‖) *
            (B ^ r.numNodes * ∏ j : Fin r.numLeaves, if rightLabeling w j then ‖y‖ else ‖x‖) := by
          have h1 := mul_le_mul_of_nonneg_left hl hB0
          exact mul_le_mul h1 hr (norm_nonneg _)
            (mul_nonneg hB0 (mul_nonneg (pow_nonneg hB0 _) hl_prod_nn))
      _ = B ^ (l.numNodes + r.numNodes + 1) *
            ∏ i : Fin (l.numLeaves + r.numLeaves), if w i then ‖y‖ else ‖x‖ := by
          rw [hprod_split]
          ring

/-- Refined monomial form of Lemma 3.1: for `0 ≤ B` and `‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖`,
`‖evalTreeBracket x y t w‖ ≤ B ^ t.numNodes * (‖x‖ ^ countX w * ‖y‖ ^ countY w)`. -/
theorem norm_evalTreeBracket_le_monomial {𝔤 : Type*} [SeminormedAddCommGroup 𝔤] [Bracket 𝔤 𝔤]
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖) (x y : 𝔤)
    (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool) :
    ‖evalTreeBracket x y t w‖ ≤ B ^ t.numNodes * (‖x‖ ^ countX w * ‖y‖ ^ countY w) :=
  norm_evalTreeOp_le_monomial (fun u v ↦ ⁅u, v⁆) hB0 hB x y t w

/-- **Lemma 3.1 (`main.tex:229–234`)**: for every full binary tree
`t : BinaryTree Unit` with `n = t.numLeaves` leaves and `{x, y}` leaf labeling `w`,
`‖evalTreeBracket x y t w‖ ≤ B ^ (t.numLeaves - 1) * (‖x‖ + ‖y‖) ^ t.numLeaves`. -/
theorem norm_evalTreeBracket_le {𝔤 : Type*} [NormedAddCommGroup 𝔤] [Bracket 𝔤 𝔤]
    {B : ℝ} (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖) (x y : 𝔤)
    (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool) :
    ‖evalTreeBracket x y t w‖ ≤ B ^ (t.numLeaves - 1) * (‖x‖ + ‖y‖) ^ t.numLeaves := by
  rcases subsingleton_or_nontrivial 𝔤 with hsub | hnontriv
  · rw [Subsingleton.elim (evalTreeBracket x y t w) 0, Subsingleton.elim x 0, Subsingleton.elim y 0,
      norm_zero, add_zero, zero_pow (BinaryTree.numLeaves_pos t).ne', mul_zero]
  · have hB0 : 0 ≤ B := bracketConst_nonneg_of_nontrivial hB
    have hnodes : t.numLeaves - 1 = t.numNodes := by
      rw [BinaryTree.numLeaves_eq_numNodes_succ]; omega
    rw [hnodes]
    have hmon := norm_evalTreeBracket_le_monomial hB0 hB x y t w
    have hleaf : ‖x‖ ^ countX w * ‖y‖ ^ countY w ≤ (‖x‖ + ‖y‖) ^ t.numLeaves := by
      calc ‖x‖ ^ countX w * ‖y‖ ^ countY w
          ≤ (‖x‖ + ‖y‖) ^ countX w * (‖x‖ + ‖y‖) ^ countY w :=
            mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_right (norm_nonneg y)) _)
              (pow_le_pow_left₀ (norm_nonneg y) (le_add_of_nonneg_left (norm_nonneg x)) _)
              (pow_nonneg (norm_nonneg y) _)
              (pow_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y)) _)
        _ = (‖x‖ + ‖y‖) ^ t.numLeaves := by
            rw [← pow_add, countX_add_countY]
    exact hmon.trans (mul_le_mul_of_nonneg_left hleaf (pow_nonneg hB0 _))

/-- Sum of `‖evalTreeOp op x y t w‖` over all `2 ^ t.numLeaves` leaf labelings of a single tree
shape `t` is bounded by `B ^ t.numNodes * (‖x‖ + ‖y‖) ^ t.numLeaves`. -/
theorem sum_norm_evalTreeOp_le {M : Type*} [SeminormedAddCommGroup M] (op : M → M → M)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u v : M, ‖op u v‖ ≤ B * ‖u‖ * ‖v‖) (x y : M)
    (t : BinaryTree Unit) :
    (∑ w : Fin t.numLeaves → Bool, ‖evalTreeOp op x y t w‖) ≤
      B ^ t.numNodes * (‖x‖ + ‖y‖) ^ t.numLeaves := by
  calc (∑ w : Fin t.numLeaves → Bool, ‖evalTreeOp op x y t w‖)
      ≤ ∑ w : Fin t.numLeaves → Bool, B ^ t.numNodes * (‖x‖ ^ countX w * ‖y‖ ^ countY w) :=
        Finset.sum_le_sum fun w _ ↦ norm_evalTreeOp_le_monomial op hB0 hB x y t w
    _ = B ^ t.numNodes * ∑ w : Fin t.numLeaves → Bool, (‖x‖ ^ countX w * ‖y‖ ^ countY w) :=
        (Finset.mul_sum _ _ _).symm
    _ = B ^ t.numNodes * (‖x‖ + ‖y‖) ^ t.numLeaves := by
        rw [sum_pow_countX_mul_pow_countY]

end BinaryTreeEstimates

/-! ### 2. Catalan number bounds, boundary summability at `1/4`, and divergence for `r > 1/4` -/

section CatalanSeries

/-- Elementary upper bound `catalan k ≤ 4 ^ k` for all `k : ℕ`. -/
theorem catalan_le_four_pow (k : ℕ) : catalan k ≤ 4 ^ k := by
  calc catalan k ≤ (k + 1) * catalan k := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    _ = k.centralBinom := succ_mul_catalan_eq_centralBinom k
    _ ≤ 4 ^ k := Nat.centralBinom_le_four_pow k

/-- Stepwise ratio bound `catalan (k + 1) ≤ 4 * catalan k` for all `k : ℕ`. -/
theorem catalan_succ_le_four_mul (k : ℕ) : catalan (k + 1) ≤ 4 * catalan k := by
  have h1 : (k + 1) * ((k + 2) * catalan (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * catalan k) := by
    calc (k + 1) * ((k + 2) * catalan (k + 1))
        = (k + 1) * (k + 1).centralBinom := by rw [succ_mul_catalan_eq_centralBinom (k + 1)]
      _ = 2 * (2 * k + 1) * k.centralBinom := Nat.succ_mul_centralBinom_succ k
      _ = 2 * (2 * k + 1) * ((k + 1) * catalan k) := by rw [succ_mul_catalan_eq_centralBinom k]
      _ = (k + 1) * (2 * (2 * k + 1) * catalan k) := by ring
  have h2 : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h1
  have h3 : (k + 2) * catalan (k + 1) ≤ (k + 2) * (4 * catalan k) := by
    rw [h2]
    nlinarith
  exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos (k + 1))

/-- Shifted Catalan ratio bound `catalan (N + j) ≤ catalan N * 4 ^ j` for all `N, j : ℕ`. -/
theorem catalan_add_le_mul_four_pow (N j : ℕ) : catalan (N + j) ≤ catalan N * 4 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc catalan (N + j + 1) ≤ 4 * catalan (N + j) := catalan_succ_le_four_mul (N + j)
      _ ≤ 4 * (catalan N * 4 ^ j) := Nat.mul_le_mul_left 4 ih
      _ = catalan N * 4 ^ (j + 1) := by ring

/-- Exact telescoping identity `(catalan k : ℝ) * (1 / 4) ^ k = 2 * u_k - 2 * u_{k+1}` where
`u_k = centralBinom k / 4 ^ k`. -/
theorem catalan_mul_quarter_pow_eq_sub (k : ℕ) :
    (catalan k : ℝ) * (1 / 4 : ℝ) ^ k =
      2 * ((k.centralBinom : ℝ) / (4 : ℝ) ^ k) -
        2 * (((k + 1).centralBinom : ℝ) / (4 : ℝ) ^ (k + 1)) := by
  have hc : ((k + 1 : ℝ) * (catalan k : ℝ)) = (k.centralBinom : ℝ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  have hs : ((k + 1 : ℝ) * ((k + 1).centralBinom : ℝ)) =
      2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
  have hcat : (catalan k : ℝ) = (k.centralBinom : ℝ) / ((k : ℝ) + 1) :=
    (eq_div_iff hk1).mpr (by linarith)
  have hcb : ((k + 1).centralBinom : ℝ) =
      2 * (2 * (k : ℝ) + 1) * (k.centralBinom : ℝ) / ((k : ℝ) + 1) :=
    (eq_div_iff hk1).mpr (by linarith)
  rw [hcat, hcb, one_div, inv_pow, pow_succ]
  field_simp [hk1, h4]
  ring

/-- The Catalan series `∑' k, (catalan k : ℝ) * r ^ k` converges absolutely for all `|r| ≤ 1 / 4`
(including the boundary point `|r| = 1 / 4`, clarifying `main.tex:333` and `main.tex:1115`). -/
theorem summable_catalan_mul_pow_of_abs_le_quarter {r : ℝ} (hr : |r| ≤ 1 / 4) :
    Summable fun k : ℕ ↦ |(catalan k : ℝ) * r ^ k| := by
  have hquarter : Summable fun k : ℕ ↦ (catalan k : ℝ) * (1 / 4 : ℝ) ^ k := by
    refine summable_of_sum_range_le (c := 2) (fun k ↦ by positivity) fun N ↦ ?_
    have htel : (∑ k ∈ Finset.range N, (catalan k : ℝ) * (1 / 4 : ℝ) ^ k) =
        2 * (((0 : ℕ).centralBinom : ℝ) / (4 : ℝ) ^ 0) -
          2 * ((N.centralBinom : ℝ) / (4 : ℝ) ^ N) := by
      simp_rw [catalan_mul_quarter_pow_eq_sub]
      exact Finset.sum_range_sub'
        (fun k ↦ 2 * ((k.centralBinom : ℝ) / (4 : ℝ) ^ k)) N
    rw [htel, Nat.centralBinom_zero, Nat.cast_one, pow_zero, div_one, mul_one]
    have hnonneg : 0 ≤ 2 * ((N.centralBinom : ℝ) / (4 : ℝ) ^ N) := by positivity
    linarith
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hquarter
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (catalan k)), abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) hr k) (Nat.cast_nonneg _)

/-- At the critical point `r = 1 / 4`, the Catalan series `∑' k, (catalan k : ℝ) * (1 / 4) ^ k` is
summable (refuting the divergence statement at `r = 1 / 4` in `main.tex:333` and `1115`). -/
theorem summable_catalan_mul_pow_quarter :
    Summable fun k : ℕ ↦ (catalan k : ℝ) * (1 / 4 : ℝ) ^ k :=
  (summable_catalan_mul_pow_of_abs_le_quarter (by norm_num : |(1 / 4 : ℝ)| ≤ 1 / 4)).of_abs

/-- Lower bound `(4 : ℝ) ^ k / ((2 * k + 1) * (k + 1)) ≤ catalan k` from
`Nat.four_pow_le_two_mul_add_one_mul_centralBinom`. -/
theorem four_pow_div_poly_le_catalan (k : ℕ) :
    (4 : ℝ) ^ k / ((2 * (k : ℝ) + 1) * ((k : ℝ) + 1)) ≤ (catalan k : ℝ) := by
  have hpos : (0 : ℝ) < (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) := by positivity
  rw [div_le_iff₀ hpos]
  have hnat : 4 ^ k ≤ (2 * k + 1) * ((k + 1) * catalan k) := by
    rw [succ_mul_catalan_eq_centralBinom]
    exact Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  have hreal : (4 : ℝ) ^ k ≤ (2 * (k : ℝ) + 1) * (((k : ℝ) + 1) * (catalan k : ℝ)) := by
    exact_mod_cast hnat
  linarith

/-- For every `r > 1 / 4`, the Catalan series `∑' k, (catalan k : ℝ) * r ^ k` diverges, confirming
that `1 / 4` is the exact radius of convergence of the Catalan generating function. -/
theorem not_summable_catalan_mul_pow_of_gt_quarter {r : ℝ} (hr : 1 / 4 < r) :
    ¬ Summable fun k : ℕ ↦ (catalan k : ℝ) * r ^ k := by
  intro hsum
  have hr0 : 0 < r := by linarith
  have h4r : 1 < 4 * r := by linarith
  have htend0 := hsum.tendsto_atTop_zero
  have hrat : Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ 2) / (4 * r) ^ k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 h4r
  have hdom : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2 * 2) / (4 * r) ^ k) atTop (𝓝 0) := by
    have hbound : ∀ᶠ k : ℕ in atTop,
        ‖(((k : ℝ) + 1) ^ 2 * 2) / (4 * r) ^ k‖ ≤ 8 * ((k : ℝ) ^ 2 / (4 * r) ^ k) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hden_pos : (0 : ℝ) < (4 * r) ^ k := by positivity
      rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc,
        div_le_div_iff_of_pos_right hden_pos]
      nlinarith
    refine squeeze_zero_norm' hbound ?_
    simpa using hrat.const_mul 8
  have hprod0 : Tendsto (fun k : ℕ ↦
      ((catalan k : ℝ) * r ^ k) * ((((k : ℝ) + 1) ^ 2 * 2) / (4 * r) ^ k)) atTop (𝓝 0) := by
    simpa using htend0.mul hdom
  have hone : ∀ k : ℕ, 1 ≤ ((catalan k : ℝ) * r ^ k) * ((((k : ℝ) + 1) ^ 2 * 2) / (4 * r) ^ k) :=
    fun k ↦ by
      have hcat := four_pow_div_poly_le_catalan k
      have hden : (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ 2 * 2 := by nlinarith
      have hstep : (4 : ℝ) ^ k ≤ (catalan k : ℝ) * (((k : ℝ) + 1) ^ 2 * 2) := by
        have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ 2 * 2 := by positivity
        exact (div_le_iff₀ hpos).mp
          ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans hcat)
      have h4rk : (0 : ℝ) < (4 * r) ^ k := by positivity
      rw [← mul_div_assoc, le_div_iff₀ h4rk, one_mul, mul_pow]
      calc (4 : ℝ) ^ k * r ^ k
          ≤ ((catalan k : ℝ) * (((k : ℝ) + 1) ^ 2 * 2)) * r ^ k :=
            mul_le_mul_of_nonneg_right hstep (pow_nonneg hr0.le k)
        _ = (catalan k : ℝ) * r ^ k * (((k : ℝ) + 1) ^ 2 * 2) := by ring
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto' hprod0 hone
  norm_num at hle0

end CatalanSeries

/-! ### 3. BCH series, Theorem 3.2, and Corollary 3.4 -/

section GeneralBCH

/-- Homogeneous degree-`n` component `Z_n(x, y)` of the non-associative BCH expansion (`Z_0 = 0`,
and for `n = k + 1 ≥ 1`, summing `α t w • evalTreeBracket x y t w` over all full binary trees
`t ∈ BinaryTree.treesOfNumNodesEq k` and `{x, y}` leaf labelings `w`; `main.tex:274–281`). -/
@[nolint defsWithUnderscore]
def bchHomogeneous {𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : 𝔤) : ℕ → 𝔤
  | 0 => 0
  | k + 1 =>
      ∑ t ∈ BinaryTree.treesOfNumNodesEq k,
        ∑ w : Fin t.numLeaves → Bool, α t w • evalTreeBracket x y t w

/-- Degree-`0` homogeneous component vanishes. -/
@[simp, grind =]
theorem bchHomogeneous_zero {𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : 𝔤) :
    bchHomogeneous α x y 0 = 0 := by rfl

/-- Degree-`(k + 1)` homogeneous component formula (`main.tex:276`). -/
@[simp, grind =]
theorem bchHomogeneous_succ {𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : 𝔤) (k : ℕ) :
    bchHomogeneous α x y (k + 1) =
      ∑ t ∈ BinaryTree.treesOfNumNodesEq k,
        ∑ w : Fin t.numLeaves → Bool, α t w • evalTreeBracket x y t w := by rfl

/-- Truncated non-associative BCH polynomial `BCH_N(x, y) = ∑_{n = 1}^N Z_n(x, y)`
(`main.tex:835`). -/
@[nolint defsWithUnderscore]
def bchTrunc {𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (N : ℕ) (x y : 𝔤) : 𝔤 :=
  ∑ k ∈ Finset.range N, bchHomogeneous α x y (k + 1)

/-- Evaluation formula for `bchTrunc`. -/
@[simp, grind =]
theorem bchTrunc_apply {𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (N : ℕ) (x y : 𝔤) :
    bchTrunc α N x y = ∑ k ∈ Finset.range N, bchHomogeneous α x y (k + 1) := by rfl

/-- Infinite non-associative BCH series `BCH(x, y) = ∑' k, Z_{k + 1}(x, y)` (`main.tex:225`). -/
@[nolint defsWithUnderscore]
def bchSeries {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : 𝔤) : 𝔤 :=
  ∑' k : ℕ, bchHomogeneous α x y (k + 1)

/-- Evaluation formula for `bchSeries`. -/
@[simp, grind =]
theorem bchSeries_apply {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤]
    (α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ) (x y : 𝔤) :
    bchSeries α x y = ∑' k : ℕ, bchHomogeneous α x y (k + 1) := by rfl

/-- **Step 2 of Theorem 3.2 (`main.tex:319–324`)**: under `‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖` (`0 ≤ B`)
and `|α t w| ≤ K` (`0 ≤ K`), the degree-`(k + 1)` homogeneous BCH component satisfies
`‖bchHomogeneous α x y (k + 1)‖ ≤ K * catalan k * B ^ k * (‖x‖ + ‖y‖) ^ (k + 1)`. -/
theorem norm_bchHomogeneous_le {𝔤 : Type*} [SeminormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [Bracket 𝔤 𝔤] {B K : ℝ} (hB0 : 0 ≤ B) (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK0 : 0 ≤ K) (hα : ∀ t w, |α t w| ≤ K) (x y : 𝔤) (k : ℕ) :
    ‖bchHomogeneous α x y (k + 1)‖ ≤
      K * (catalan k : ℝ) * B ^ k * (‖x‖ + ‖y‖) ^ (k + 1) := by
  rw [bchHomogeneous_succ]
  calc ‖∑ t ∈ BinaryTree.treesOfNumNodesEq k,
          ∑ w : Fin t.numLeaves → Bool, α t w • evalTreeBracket x y t w‖
      ≤ ∑ t ∈ BinaryTree.treesOfNumNodesEq k,
          ∑ w : Fin t.numLeaves → Bool, ‖α t w • evalTreeBracket x y t w‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ norm_sum_le _ _)
    _ ≤ ∑ t ∈ BinaryTree.treesOfNumNodesEq k,
          K * (B ^ k * (‖x‖ + ‖y‖) ^ (k + 1)) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have hnodes : t.numNodes = k := BinaryTree.mem_treesOfNumNodesEq.mp ht
        have hleaves : t.numLeaves = k + 1 := by
          rw [BinaryTree.numLeaves_eq_numNodes_succ, hnodes]
        calc (∑ w : Fin t.numLeaves → Bool, ‖α t w • evalTreeBracket x y t w‖)
            ≤ ∑ w : Fin t.numLeaves → Bool, K * ‖evalTreeBracket x y t w‖ := by
              refine Finset.sum_le_sum fun w _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hα t w) (norm_nonneg _)
          _ = K * ∑ w : Fin t.numLeaves → Bool, ‖evalTreeBracket x y t w‖ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ K * (B ^ t.numNodes * (‖x‖ + ‖y‖) ^ t.numLeaves) :=
              mul_le_mul_of_nonneg_left
                (sum_norm_evalTreeOp_le (fun u v ↦ ⁅u, v⁆) hB0 hB x y t) hK0
          _ = K * (B ^ k * (‖x‖ + ‖y‖) ^ (k + 1)) := by rw [hnodes, hleaves]
    _ = K * (catalan k : ℝ) * B ^ k * (‖x‖ + ‖y‖) ^ (k + 1) := by
        rw [Finset.sum_const, BinaryTree.treesOfNumNodesEq_card_eq_catalan, nsmul_eq_mul]
        ring

/-- **Theorem 3.2 (`main.tex:256–266`)**: in any Banach space `𝔤`
with a continuous bracket `‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖` and BCH coefficient bound `|α t w| ≤ K`
(`1 ≤ K`), the BCH series converges absolutely in norm whenever `B * (‖x‖ + ‖y‖) < 1 / (4 * K)`. -/
theorem summable_norm_bchHomogeneous {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [Bracket 𝔤 𝔤] {B K : ℝ} (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hconv : B * (‖x‖ + ‖y‖) < 1 / (4 * K)) :
    Summable fun k : ℕ ↦ ‖bchHomogeneous α x y (k + 1)‖ := by
  rcases subsingleton_or_nontrivial 𝔤 with hsub | hnontriv
  · refine summable_zero.congr fun k ↦ ?_
    rw [Subsingleton.elim (bchHomogeneous α x y (k + 1)) 0, norm_zero]
  · have hB0 : 0 ≤ B := bracketConst_nonneg_of_nontrivial hB
    have hK0 : 0 ≤ K := zero_le_one.trans hK
    set s := ‖x‖ + ‖y‖
    have hs0 : 0 ≤ s := add_nonneg (norm_nonneg x) (norm_nonneg y)
    set r := B * s
    have hr0 : 0 ≤ r := mul_nonneg hB0 hs0
    have hr_lt : r < 1 / 4 := by
      have hle : 1 / (4 * K) ≤ 1 / 4 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        linarith
      exact hconv.trans_le hle
    have hcat : Summable fun k : ℕ ↦ (catalan k : ℝ) * r ^ k :=
      (summable_catalan_mul_pow_of_abs_le_quarter
        (by rw [abs_of_nonneg hr0]; exact hr_lt.le)).of_abs
    have hdom : Summable fun k : ℕ ↦ K * s * ((catalan k : ℝ) * r ^ k) :=
      hcat.mul_left (K * s)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
    calc ‖bchHomogeneous α x y (k + 1)‖
        ≤ K * (catalan k : ℝ) * B ^ k * s ^ (k + 1) :=
          norm_bchHomogeneous_le hB0 hB hK0 hα x y k
      _ = K * s * ((catalan k : ℝ) * (B * s) ^ k) := by rw [pow_succ, mul_pow]; ring

/-- Closed sub-diamond formulation of **Theorem 3.2 (`main.tex:265`)**: for any
`r ∈ (0, 1 / (4 * K))`, the BCH series converges absolutely in norm on
`{(x, y) : B * (‖x‖ + ‖y‖) ≤ r}`. -/
theorem summable_norm_bchHomogeneous_closedDiamond {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤] {B K r : ℝ} (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K)
    (hr : r < 1 / (4 * K)) {x y : 𝔤} (hxy : B * (‖x‖ + ‖y‖) ≤ r) :
    Summable fun k : ℕ ↦ ‖bchHomogeneous α x y (k + 1)‖ :=
  summable_norm_bchHomogeneous hB hK hα (hxy.trans_lt hr)

/-- Banach–Malcev convergence corollary of **Theorem 3.2**: in a complete `NormedMalcevAlgebra ℝ 𝔤`
satisfying `‖⁅x, y⁆‖ ≤ B * ‖x‖ * ‖y‖` and `B * (‖x‖ + ‖y‖) < 1 / (4 * K)`, the partial sums
`bchTrunc α N x y` converge in norm to `bchSeries α x y`. -/
theorem tendsto_bchTrunc_bchSeries {𝔤 : Type*} [NormedMalcevRing 𝔤] [NormedMalcevAlgebra ℝ 𝔤]
    [CompleteSpace 𝔤] {B K : ℝ} (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hconv : B * (‖x‖ + ‖y‖) < 1 / (4 * K)) :
    Tendsto (fun N : ℕ ↦ bchTrunc α N x y) atTop (𝓝 (bchSeries α x y)) :=
  (Summable.of_norm (summable_norm_bchHomogeneous hB hK hα hconv)).hasSum.tendsto_sum_nat

/-- Banach-space convergence corollary of **Theorem 3.2** (applying to real, complex, or
`[RCLike 𝕜]` Banach–Malcev algebras via scalar restriction, `main.tex:136, 256`). -/
theorem tendsto_bchTrunc_bchSeries_of_normedSpace {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤] [CompleteSpace 𝔤] {B K : ℝ}
    (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hconv : B * (‖x‖ + ‖y‖) < 1 / (4 * K)) :
    Tendsto (fun N : ℕ ↦ bchTrunc α N x y) atTop (𝓝 (bchSeries α x y)) :=
  (Summable.of_norm (summable_norm_bchHomogeneous hB hK hα hconv)).hasSum.tendsto_sum_nat

/-- Complex Banach–Malcev specialization of **Theorem 3.2** (`main.tex:136, 256`). -/
theorem tendsto_bchTrunc_bchSeries_complex {𝔤 : Type*} [NormedMalcevRing 𝔤]
    [NormedMalcevAlgebra ℂ 𝔤] [CompleteSpace 𝔤] {B K : ℝ}
    (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hconv : B * (‖x‖ + ‖y‖) < 1 / (4 * K)) :
    Tendsto (fun N : ℕ ↦ bchTrunc α N x y) atTop (𝓝 (bchSeries α x y)) :=
  tendsto_bchTrunc_bchSeries_of_normedSpace hB hK hα hconv

/-- Compatibility of `bchSeries` with a continuous `MalcevHom` embedding into an ambient
commutator Malcev algebra `AltMalcev A` (`main.tex:145–152`, `185–193`): `ι (BCH(x, y)) =
BCH(ι x, ι y)`. -/
theorem map_bchSeries_of_malcevHom {𝔤 A : Type*} [NormedMalcevRing 𝔤] [NormedMalcevAlgebra ℝ 𝔤]
    [CompleteSpace 𝔤] [NonUnitalNormedRing A] [IsAlternative A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (ι : MalcevHom ℝ 𝔤 (AltMalcev A)) (hcont : Continuous ι)
    {B K : ℝ} (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hconv : B * (‖x‖ + ‖y‖) < 1 / (4 * K)) :
    ι (bchSeries α x y) = bchSeries α (ι x) (ι y) := by
  have htree : ∀ (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool),
      ι (evalTreeBracket x y t w) = evalTreeBracket (ι x) (ι y) t w := by
    intro t
    induction t with
    | nil =>
      intro w
      rw [evalTreeBracket_nil, evalTreeBracket_nil]
      cases w nilLeafIdx <;> rfl
    | node u l r ihl ihr =>
      cases u
      intro w
      rw [evalTreeBracket_node, evalTreeBracket_node, ι.map_lie, ihl, ihr]
  have hhom : ∀ k : ℕ, ι (bchHomogeneous α x y (k + 1)) = bchHomogeneous α (ι x) (ι y) (k + 1) :=
    fun k ↦ by
      rw [bchHomogeneous_succ, bchHomogeneous_succ, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_smul, htree]
  have hsum : Summable fun k : ℕ ↦ bchHomogeneous α x y (k + 1) :=
    .of_norm (summable_norm_bchHomogeneous hB hK hα hconv)
  have hmap : ∑' k : ℕ, ι (bchHomogeneous α x y (k + 1)) =
      ι (∑' k : ℕ, bchHomogeneous α x y (k + 1)) :=
    (hsum.hasSum.map ι.toAddMonoidHom hcont).tsum_eq
  rw [bchSeries_apply, bchSeries_apply, ← hmap]
  exact tsum_congr hhom

/-- Compatibility of `bchSeries` with a continuous `MalcevHom` over `[RCLike 𝕜]` (covering both
`ℝ` and `ℂ`, `main.tex:136, 145–152, 185–193`). -/
theorem map_bchSeries_of_malcevHom_of_rclike (𝕜 : Type*) [RCLike 𝕜] {𝔤 A : Type*}
    [NormedMalcevRing 𝔤] [NormedMalcevAlgebra 𝕜 𝔤] [NormedSpace ℝ 𝔤] [IsScalarTower ℝ 𝕜 𝔤]
    [CompleteSpace 𝔤] [NonUnitalNormedRing A] [IsAlternative A] [NormedSpace 𝕜 A]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    (ι : MalcevHom 𝕜 𝔤 (AltMalcev A)) (hcont : Continuous ι)
    {B K : ℝ} (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hconv : B * (‖x‖ + ‖y‖) < 1 / (4 * K)) :
    ι (bchSeries α x y) = bchSeries α (ι x) (ι y) := by
  have htree : ∀ (t : BinaryTree Unit) (w : Fin t.numLeaves → Bool),
      ι (evalTreeBracket x y t w) = evalTreeBracket (ι x) (ι y) t w := by
    intro t
    induction t with
    | nil =>
      intro w
      rw [evalTreeBracket_nil, evalTreeBracket_nil]
      cases w nilLeafIdx <;> rfl
    | node u l r ihl ihr =>
      cases u
      intro w
      rw [evalTreeBracket_node, evalTreeBracket_node, ι.map_lie, ihl, ihr]
  have : IsScalarTower ℝ 𝕜 (AltMalcev A) :=
    ⟨fun a b z ↦ by
      change AltMalcev.of ((a • b) • z.toRing) = AltMalcev.of (a • (b • z.toRing))
      rw [smul_assoc]⟩
  have hsmulR : ∀ (r : ℝ) (u : 𝔤), ι (r • u) = r • ι u := fun r u ↦ by
    rw [← smul_one_smul 𝕜 r u, map_smul, smul_one_smul]
  have hhom : ∀ k : ℕ, ι (bchHomogeneous α x y (k + 1)) = bchHomogeneous α (ι x) (ι y) (k + 1) :=
    fun k ↦ by
      rw [bchHomogeneous_succ, bchHomogeneous_succ, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hsmulR, htree]
  have hsum : Summable fun k : ℕ ↦ bchHomogeneous α x y (k + 1) :=
    .of_norm (summable_norm_bchHomogeneous hB hK hα hconv)
  have hmap : ∑' k : ℕ, ι (bchHomogeneous α x y (k + 1)) =
      ι (∑' k : ℕ, bchHomogeneous α x y (k + 1)) :=
    (hsum.hasSum.map ι.toAddMonoidHom hcont).tsum_eq
  rw [bchSeries_apply, bchSeries_apply, ← hmap]
  exact tsum_congr hhom

/-- Complex specialization of `map_bchSeries_of_malcevHom_of_rclike` (`main.tex:136, 145–152`). -/
theorem map_bchSeries_of_malcevHom_complex {𝔤 A : Type*} [NormedMalcevRing 𝔤]
    [NormedMalcevAlgebra ℂ 𝔤] [CompleteSpace 𝔤] [NonUnitalNormedRing A] [IsAlternative A]
    [NormedSpace ℂ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (ι : MalcevHom ℂ 𝔤 (AltMalcev A)) (hcont : Continuous ι)
    {B K : ℝ} (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hconv : B * (‖x‖ + ‖y‖) < 1 / (4 * K)) :
    ι (bchSeries α x y) = bchSeries α (ι x) (ι y) :=
  map_bchSeries_of_malcevHom_of_rclike ℂ ι hcont hB hK hα hconv

/-- **Repaired Corollary 3.4 (`main.tex:356–358` & `main.tex:1354`)**: if
`‖x‖ < bchRadius K B / 2` and `‖y‖ < bchRadius K B / 2` (`0 < B`, `1 ≤ K`), then
`B * (‖x‖ + ‖y‖) < 1 / (4 * K)` and the BCH series converges absolutely in norm. -/
theorem summable_bchHomogeneous_of_norm_lt_half_bchRadius {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤] {B K : ℝ} (hBpos : 0 < B)
    (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hx : ‖x‖ < bchRadius K B / 2) (hy : ‖y‖ < bchRadius K B / 2) :
    Summable fun k : ℕ ↦ ‖bchHomogeneous α x y (k + 1)‖ := by
  refine summable_norm_bchHomogeneous hB hK hα ?_
  have hsum_lt : ‖x‖ + ‖y‖ < bchRadius K B := by linarith
  have hmul : B * (‖x‖ + ‖y‖) < B * bchRadius K B := mul_lt_mul_of_pos_left hsum_lt hBpos
  have hrad : B * bchRadius K B = 1 / (4 * K) := by
    rw [bchRadius_apply]
    have hK0 : K ≠ 0 := by linarith
    have hB0 : B ≠ 0 := hBpos.ne'
    field_simp [hK0, hB0]
  exact hrad ▸ hmul

/-- **Repaired Remark 3.6 / Figure 2 (`main.tex:370–389`)**: the
largest Euclidean norm ball inscribed in the BCH diamond `B * (‖x‖ + ‖y‖) < 1 / (4 * K)` has
radius `bchRadius K B / √2` (`‖x‖ ^ 2 + ‖y‖ ^ 2 < (bchRadius K B) ^ 2 / 2`), guaranteeing absolute
BCH convergence. -/
theorem summable_bchHomogeneous_of_sq_add_sq_lt {𝔤 : Type*} [NormedAddCommGroup 𝔤]
    [NormedSpace ℝ 𝔤] [Bracket 𝔤 𝔤] {B K : ℝ} (hBpos : 0 < B)
    (hB : ∀ u v : 𝔤, ‖⁅u, v⁆‖ ≤ B * ‖u‖ * ‖v‖)
    {α : (t : BinaryTree Unit) → (Fin t.numLeaves → Bool) → ℝ}
    (hK : 1 ≤ K) (hα : ∀ t w, |α t w| ≤ K) {x y : 𝔤}
    (hball : ‖x‖ ^ 2 + ‖y‖ ^ 2 < (bchRadius K B) ^ 2 / 2) :
    Summable fun k : ℕ ↦ ‖bchHomogeneous α x y (k + 1)‖ := by
  refine summable_norm_bchHomogeneous hB hK hα ?_
  have hKpos : 0 < K := by linarith
  have hρpos : 0 < bchRadius K B := bchRadius_pos hKpos hBpos
  have hsq : (‖x‖ + ‖y‖) ^ 2 < (bchRadius K B) ^ 2 := by
    have hnn : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
    nlinarith
  have hlt : ‖x‖ + ‖y‖ < bchRadius K B :=
    lt_of_pow_lt_pow_left₀ 2 hρpos.le hsq
  have hmul : B * (‖x‖ + ‖y‖) < B * bchRadius K B := mul_lt_mul_of_pos_left hlt hBpos
  have hrad : B * bchRadius K B = 1 / (4 * K) := by
    rw [bchRadius_apply]
    have hK0 : K ≠ 0 := hKpos.ne'
    have hB0 : B ≠ 0 := hBpos.ne'
    field_simp [hK0, hB0]
  exact hrad ▸ hmul

/-- Counterexample to the unhalved box hypothesis `‖x‖ < 1 / (4 * K * B)` and
`‖y‖ < 1 / (4 * K * B)` in Corollary 3.4 (`main.tex:357`) and Figure 2 (`main.tex:374`): on any
nontrivial normed space over `ℝ`, choosing `‖x‖ = ‖y‖ = (3 / 4) * bchRadius K B` satisfies both
strict inequalities while violating `B * (‖x‖ + ‖y‖) < 1 / (4 * K)` (and for `K = 1`, the Catalan
majorant `∑' k, catalan k * (B * (‖x‖ + ‖y‖)) ^ (k + 1)` diverges). -/
theorem exists_box_outside_bchDiamond {𝔤 : Type*} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
    [Nontrivial 𝔤] {K B : ℝ} (hK : 1 ≤ K) (hB : 0 < B) :
    ∃ x y : 𝔤,
      ‖x‖ < bchRadius K B ∧
      ‖y‖ < bchRadius K B ∧
      ¬ (B * (‖x‖ + ‖y‖) < 1 / (4 * K)) ∧
      (K = 1 → ¬ Summable fun k : ℕ ↦ (catalan k : ℝ) * (B * (‖x‖ + ‖y‖)) ^ (k + 1)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : 𝔤)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hKpos : 0 < K := by linarith
  have hρpos : 0 < bchRadius K B := bchRadius_pos hKpos hB
  let c : ℝ := (3 / 4 * bchRadius K B) / ‖v‖
  have hcpos : 0 < c := div_pos (by positivity) hvpos
  let x : 𝔤 := c • v
  have hxnorm : ‖x‖ = 3 / 4 * bchRadius K B := by
    rw [norm_smul, Real.norm_of_nonneg hcpos.le, div_mul_cancel₀ _ hvpos.ne']
  have hprod : B * (‖x‖ + ‖x‖) = 3 / (8 * K) := by
    rw [hxnorm, bchRadius_apply]
    field_simp [hKpos.ne', hB.ne']
    ring
  refine ⟨x, x, ?_, ?_, ?_, ?_⟩
  · rw [hxnorm]; linarith
  · rw [hxnorm]; linarith
  · rw [hprod]
    have hle : 1 / (4 * K) ≤ 3 / (8 * K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact not_lt.mpr hle
  · intro hK1 hs
    rw [hprod, hK1, mul_one] at hs
    have hs' : Summable fun k : ℕ ↦ (catalan k : ℝ) * (3 / 8 : ℝ) ^ k := by
      have hmul := hs.mul_right (8 / 3 : ℝ)
      refine hmul.congr fun k ↦ ?_
      rw [pow_succ]
      ring
    exact not_summable_catalan_mul_pow_of_gt_quarter (by norm_num : (1 / 4 : ℝ) < 3 / 8) hs'

end GeneralBCH

end Papers.arxiv_2511_06357
