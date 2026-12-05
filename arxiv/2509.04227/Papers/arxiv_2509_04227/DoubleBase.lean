module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Lu, Wolfgang Steiner, Yuru Zou,
   "Hausdorff dimension of double‐base expansions and binary shifts with a hole",
   arXiv:2509.04227, https://arxiv.org/abs/2509.04227, DOI: https://doi.org/10.1112/blms.70344.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Christoffel
public import PaperLib.MeasureTheory.Geometric.SymbolicFrostman
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Order.CompleteLattice.PiLex

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Double-Base Expansions, Quasi-Greedy Orbits, and Substitution Rescaling

This module formalizes the analytic, dynamical, and symbolic foundations of double-base expansions
$\pi_{q_0, q_1}$ over the binary sequence space `ℕ → Fin 2` for real bases $q_0, q_1 > 1$:

- **Double-base evaluation, continuity, and duality**: `baseVal`,
  `baseInv`, `doubleBaseWordEval`,
  `doubleBaseEval`, summability, `[0, 1 / (q₁ - 1)]` bounds, exact values on
  $0^\infty, 1^\infty, 10^\infty, 01^\infty$, the one-step shift equation, finite-prefix
  decomposition, weighted symbolic Lipschitz continuity, joint continuity in `(q₀, q₁, x)`, and
  bit-complement duality.
- **Substitution rescaling and analyticity**: `doubleBaseSubstBase`,
  `doubleBaseSubstOffset`, `doubleBaseSubstSlope`, the
  binary substitution affine rescaling formula and Hausdorff-dimension bound, large-$t$ positivity
  of $\pi_{q_0^t, q_1^t}(b) - \pi_{q_0^t, q_1^t}(a)$, and isolated zeros via complex-analytic
  continuation to the open right half-plane.
- **Attractor, univoque set, and quasi-greedy/quasi-lazy orbits**:
  `doubleBaseSet`, `univoqueSet`,
  `uniqueExpSeqs`, `expandingBranch`, together with
  bit-complement duality, shift invariance, and overlap symmetry.

## Main declarations

- `baseVal`, `baseInv`,
  `doubleBaseWordEval`, `doubleBaseEval`.
- `doubleBaseEval_eq_step`, `doubleBaseEval_prependWord`,
  `abs_doubleBaseEval_sub_le`,
  `continuousOn_doubleBaseEval`,
  `doubleBaseEval_sub_one`.
- `doubleBaseSubstOffset`, `doubleBaseSubstSlope`,
  `doubleBaseEval_subst_eq`,
  `dimH_image_doubleBaseEval_subst_le`,
  `eventually_doubleBaseEval_rpow_lt`,
  `exists_doubleBaseEval_rpow_sub_ne`.
- `doubleBaseSet`, `univoqueSet`,
  `uniqueExpSeqs`, `expandingBranch`.

## Source correspondence

- Source file: `uniquehd.tex`
  - Abstract & Section 1 (pp. 1--4): `doubleBaseEval`, `doubleBaseSet`, `univoqueSet`,
    `uniqueExpSeqs`.
  - : `expandingBranch`.
  -  (rescaling step): `doubleBaseEval_subst_eq`,
    `dimH_image_doubleBaseEval_subst_le`.
  -  (isolated-zero & large-$t$ steps): `eventually_doubleBaseEval_rpow_lt`,
    `exists_doubleBaseEval_rpow_sub_ne`.

## Formalization Notes

- In the proof of  (line 667 of `uniquehd.tex`), the definition of $d_1$ writes
  $\prod_{j=k+1}^n q_{u_j}$ instead of $\prod_{j=k+1}^n q_{v_j}$, and line 671 writes equality of
  Hausdorff dimensions without noting that the affine slope $d_1 - d_0 \frac{q'_1 - 1}{q'_0 - 1}$
  can vanish at exceptional base pairs (in which case the image is a singleton of Hausdorff
  dimension $0 \le \dim_H \pi_{q'_0, q'_1}(S)$, so the upper bound needed in  holds
  unconditionally). Both are formalized cleanly via `doubleBaseEval_subst_eq` and
  `dimH_image_doubleBaseEval_subst_le`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory SymbolicDynamics.FullShift
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_04227

/-! ### Part 1: Bases, Double-Base Evaluation, Duality, and Joint Continuity -/

/-- Choice of base `q₀` for digit `0` and `q₁` for digit `1`. -/
def baseVal (q₀ q₁ : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then q₀ else q₁

theorem baseVal_def (q₀ q₁ : ℝ) (i : Fin 2) :
    baseVal q₀ q₁ i = if i = 0 then q₀ else q₁ := rfl

@[simp, grind =]
theorem baseVal_zero (q₀ q₁ : ℝ) : baseVal q₀ q₁ 0 = q₀ := rfl

@[simp, grind =]
theorem baseVal_one (q₀ q₁ : ℝ) : baseVal q₀ q₁ 1 = q₁ := rfl

/-- Bit-complement swaps the two bases in `baseVal`. -/
@[simp, grind =]
theorem baseVal_one_sub (q₀ q₁ : ℝ) (i : Fin 2) :
    baseVal q₁ q₀ (1 - i) = baseVal q₀ q₁ i := by
  fin_cases i <;> rfl

/-- Strictly positive lower bound `1 < baseVal q₀ q₁ i` when `1 < q₀` and `1 < q₁`. -/
theorem one_lt_baseVal {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (i : Fin 2) :
    1 < baseVal q₀ q₁ i := by
  fin_cases i <;> simpa

/-- Positivity of `baseVal q₀ q₁ i` when `0 < q₀` and `0 < q₁`. -/
theorem baseVal_pos {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (i : Fin 2) :
    0 < baseVal q₀ q₁ i := by
  fin_cases i <;> simpa

/-- Reciprocal letter weights `i ↦ (baseVal q₀ q₁ i)⁻¹` on `Fin 2`. -/
noncomputable def baseInv (q₀ q₁ : ℝ) (i : Fin 2) : ℝ :=
  (baseVal q₀ q₁ i)⁻¹

theorem baseInv_def (q₀ q₁ : ℝ) (i : Fin 2) :
    baseInv q₀ q₁ i = (baseVal q₀ q₁ i)⁻¹ := rfl

@[simp, grind =]
theorem baseInv_zero (q₀ q₁ : ℝ) : baseInv q₀ q₁ 0 = q₀⁻¹ := rfl

@[simp, grind =]
theorem baseInv_one (q₀ q₁ : ℝ) : baseInv q₀ q₁ 1 = q₁⁻¹ := rfl

/-- Positivity of `baseInv q₀ q₁ i` when `1 < q₀` and `1 < q₁`. -/
theorem baseInv_pos {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (i : Fin 2) :
    0 < baseInv q₀ q₁ i :=
  inv_pos.mpr (zero_lt_one.trans (one_lt_baseVal hq₀ hq₁ i))

/-- Contraction bound `baseInv q₀ q₁ i < 1` when `1 < q₀` and `1 < q₁`. -/
theorem baseInv_lt_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (i : Fin 2) :
    baseInv q₀ q₁ i < 1 :=
  inv_lt_one_of_one_lt₀ (one_lt_baseVal hq₀ hq₁ i)

/-- Upper bound `baseInv q₀ q₁ i ≤ max q₀⁻¹ q₁⁻¹`. -/
theorem baseInv_le_max (q₀ q₁ : ℝ) (i : Fin 2) :
    baseInv q₀ q₁ i ≤ max q₀⁻¹ q₁⁻¹ := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Finite-word partial evaluation $\sum_{k=1}^{|w|} w_k / (q_{w_1} \cdots q_{w_k})$, defined
recursively along `w : List (Fin 2)`. -/
noncomputable def doubleBaseWordEval (q₀ q₁ : ℝ) : List (Fin 2) → ℝ
  | [] => 0
  | a :: w => ((a.val : ℝ) + doubleBaseWordEval q₀ q₁ w) / baseVal q₀ q₁ a

theorem doubleBaseWordEval_def (q₀ q₁ : ℝ) (w : List (Fin 2)) :
    doubleBaseWordEval q₀ q₁ w =
      match w with
      | [] => 0
      | a :: u => ((a.val : ℝ) + doubleBaseWordEval q₀ q₁ u) / baseVal q₀ q₁ a := by
  cases w <;> rfl

@[simp, grind =]
theorem doubleBaseWordEval_nil (q₀ q₁ : ℝ) : doubleBaseWordEval q₀ q₁ [] = 0 := rfl

@[simp, grind =]
theorem doubleBaseWordEval_cons (q₀ q₁ : ℝ) (a : Fin 2) (w : List (Fin 2)) :
    doubleBaseWordEval q₀ q₁ (a :: w) =
      ((a.val : ℝ) + doubleBaseWordEval q₀ q₁ w) / baseVal q₀ q₁ a := rfl

/-- Concatenation formula for `doubleBaseWordEval`. -/
@[simp, grind =]
theorem doubleBaseWordEval_append (q₀ q₁ : ℝ) (u v : List (Fin 2)) :
    doubleBaseWordEval q₀ q₁ (u ++ v) =
      doubleBaseWordEval q₀ q₁ u +
        PiNat.wordWeight (baseInv q₀ q₁) u * doubleBaseWordEval q₀ q₁ v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, doubleBaseWordEval_cons, ih, PiNat.wordWeight_cons, baseInv_def]
    rw [add_div, add_div, div_eq_inv_mul (doubleBaseWordEval q₀ q₁ u),
      div_eq_inv_mul (PiNat.wordWeight _ u * _)]
    ring

/-- Explicit partial-sum representation of `doubleBaseWordEval` on the length-`n` prefix of `x`. -/
theorem doubleBaseWordEval_ofFn (q₀ q₁ : ℝ) (x : ℕ → Fin 2) (n : ℕ) :
    doubleBaseWordEval q₀ q₁ (List.ofFn (fun i : Fin n ↦ x i)) =
      ∑ k ∈ Finset.range n,
        ((x k).val : ℝ) / ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : (List.ofFn fun i : Fin n ↦ x i.castSucc) = List.ofFn fun i : Fin n ↦ x i := rfl
    rw [List.ofFn_succ', List.concat_eq_append, doubleBaseWordEval_append, hcast, ih,
      PiNat.wordWeight_prefix_eq, Finset.sum_range_succ]
    congr 1
    simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, add_zero, baseInv_def,
      Finset.prod_inv_distrib, Finset.prod_range_succ, Fin.val_last]
    rw [inv_mul_eq_div, div_div, mul_comm]

/-- Nonnegativity of `doubleBaseWordEval` for positive bases. -/
theorem doubleBaseWordEval_nonneg {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (w : List (Fin 2)) : 0 ≤ doubleBaseWordEval q₀ q₁ w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [doubleBaseWordEval_cons]
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) ih) (baseVal_pos hq₀ hq₁ a).le

/-- Sharp upper bound `doubleBaseWordEval q₀ q₁ w ≤ 1 / (q₁ - 1)` for `1 < q₀` and `1 < q₁`. -/
theorem doubleBaseWordEval_le {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (w : List (Fin 2)) : doubleBaseWordEval q₀ q₁ w ≤ 1 / (q₁ - 1) := by
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  induction w with
  | nil => exact div_nonneg zero_le_one hq₁_sub.le
  | cons a w ih =>
    fin_cases a
    · simp only [doubleBaseWordEval_cons, Fin.zero_eta, Fin.val_zero, Nat.cast_zero, zero_add,
        baseVal_zero]
      have hpos : 0 ≤ 1 / (q₁ - 1) := div_nonneg zero_le_one hq₁_sub.le
      calc doubleBaseWordEval q₀ q₁ w / q₀
          ≤ (1 / (q₁ - 1)) / q₀ := div_le_div_of_nonneg_right ih (zero_lt_one.trans hq₀).le
        _ ≤ 1 / (q₁ - 1) := div_le_self hpos hq₀.le
    · simp only [doubleBaseWordEval_cons, Fin.mk_one, Fin.val_one, Nat.cast_one, baseVal_one]
      rw [div_le_iff₀ (zero_lt_one.trans hq₁)]
      calc 1 + doubleBaseWordEval q₀ q₁ w
          ≤ 1 + 1 / (q₁ - 1) := add_le_add_right ih 1
        _ = 1 / (q₁ - 1) * q₁ := by field_simp; ring

/-- Double-base evaluation $\pi_{q_0, q_1}(x) = \sum_{k=0}^\infty x_k / \prod_{j=0}^k q_{x_j}$ of a
binary sequence `x : ℕ → Fin 2`. -/
noncomputable def doubleBaseEval (q₀ q₁ : ℝ) (x : ℕ → Fin 2) : ℝ :=
  ∑' k : ℕ, ((x k).val : ℝ) / ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (x j)

theorem doubleBaseEval_def (q₀ q₁ : ℝ) (x : ℕ → Fin 2) :
    doubleBaseEval q₀ q₁ x =
      ∑' k : ℕ, ((x k).val : ℝ) / ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (x j) := rfl

private lemma doubleBaseEval_term_nonneg {q₀ q₁ : ℝ} (hq₀ : 0 < q₀) (hq₁ : 0 < q₁)
    (x : ℕ → Fin 2) (k : ℕ) :
    0 ≤ ((x k).val : ℝ) / ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (x j) :=
  div_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun j _ ↦ (baseVal_pos hq₀ hq₁ (x j)).le)

/-- Summability of the defining series of `doubleBaseEval q₀ q₁ x` for `1 < q₀` and `1 < q₁`. -/
theorem summable_doubleBaseEval_term {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x : ℕ → Fin 2) :
    Summable (fun k : ℕ ↦
      ((x k).val : ℝ) / ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (x j)) := by
  refine summable_of_sum_range_le (c := 1 / (q₁ - 1))
    (doubleBaseEval_term_nonneg (zero_lt_one.trans hq₀) (zero_lt_one.trans hq₁) x) fun n ↦ ?_
  rw [← doubleBaseWordEval_ofFn]
  exact doubleBaseWordEval_le hq₀ hq₁ _

/-- Nonnegativity `0 ≤ doubleBaseEval q₀ q₁ x` for `1 < q₀` and `1 < q₁`. -/
theorem doubleBaseEval_nonneg {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (x : ℕ → Fin 2) :
    0 ≤ doubleBaseEval q₀ q₁ x :=
  tsum_nonneg (doubleBaseEval_term_nonneg (zero_lt_one.trans hq₀) (zero_lt_one.trans hq₁) x)

/-- Sharp upper bound `doubleBaseEval q₀ q₁ x ≤ 1 / (q₁ - 1)` for `1 < q₀` and `1 < q₁`. -/
theorem doubleBaseEval_le {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (x : ℕ → Fin 2) :
    doubleBaseEval q₀ q₁ x ≤ 1 / (q₁ - 1) := by
  refine (summable_doubleBaseEval_term hq₀ hq₁ x).tsum_le_of_sum_range_le fun n ↦ ?_
  rw [← doubleBaseWordEval_ofFn]
  exact doubleBaseWordEval_le hq₀ hq₁ _

/-- Exact evaluation $\pi_{q_0, q_1}(0^\infty) = 0$. -/
@[simp, grind =]
theorem doubleBaseEval_const_zero (q₀ q₁ : ℝ) :
    doubleBaseEval q₀ q₁ (fun _ ↦ 0) = 0 := by
  simp [doubleBaseEval_def]

/-- Exact evaluation $\pi_{q_0, q_1}(1^\infty) = 1 / (q_1 - 1)$ for $1 < q_1$. -/
@[simp]
theorem doubleBaseEval_const_one {q₀ q₁ : ℝ} (hq₁ : 1 < q₁) :
    doubleBaseEval q₀ q₁ (fun _ ↦ 1) = 1 / (q₁ - 1) := by
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hinv_lt : q₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq₁
  have hinv_nn : 0 ≤ q₁⁻¹ := inv_nonneg.mpr hq₁_pos.le
  have hrewrite_term :
      (fun k : ℕ ↦ ((1 : Fin 2).val : ℝ) / ∏ _ ∈ Finset.range (k + 1), baseVal q₀ q₁ 1) =
        fun k : ℕ ↦ q₁⁻¹ * (q₁⁻¹) ^ k := by
    ext k
    simp only [Fin.val_one, Nat.cast_one, baseVal_one, Finset.prod_const, Finset.card_range,
      one_div, inv_pow, pow_succ', mul_inv]
  rw [doubleBaseEval_def, hrewrite_term, tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt]
  field_simp

/-- One-step shift equation $\pi_{q_0, q_1}(x) = (x_0 + \pi_{q_0, q_1}(\sigma(x))) / q_{x_0}$. -/
theorem doubleBaseEval_eq_step {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (x : ℕ → Fin 2) :
    doubleBaseEval q₀ q₁ x =
      (((x 0).val : ℝ) + doubleBaseEval q₀ q₁ (shift 1 x)) / baseVal q₀ q₁ (x 0) := by
  rw [doubleBaseEval_def, (summable_doubleBaseEval_term hq₀ hq₁ x).tsum_eq_zero_add]
  have hzero :
      ((x 0).val : ℝ) / ∏ j ∈ Finset.range 1, baseVal q₀ q₁ (x j) =
        ((x 0).val : ℝ) / baseVal q₀ q₁ (x 0) := by simp
  have htail :
      (fun k : ℕ ↦ ((x (k + 1)).val : ℝ) / ∏ j ∈ Finset.range (k + 2), baseVal q₀ q₁ (x j)) =
        fun k : ℕ ↦ (baseVal q₀ q₁ (x 0))⁻¹ *
          (((shift 1 x k).val : ℝ) /
            ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (shift 1 x j)) := by
    ext k
    rw [Finset.prod_range_succ' (fun j ↦ baseVal q₀ q₁ (x j)) (k + 1)]
    simp only [shift_apply, Nat.add_comm 1]
    rw [mul_comm _ (baseVal q₀ q₁ (x 0)), ← div_div, div_eq_inv_mul]
    ring
  rw [hzero, htail, tsum_mul_left, ← doubleBaseEval_def, add_div,
    div_eq_inv_mul (doubleBaseEval ..)]

/-- Prefix decomposition of `doubleBaseEval` along `PiNat.prependWord w x`. -/
theorem doubleBaseEval_prependWord {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (w : List (Fin 2)) (x : ℕ → Fin 2) :
    doubleBaseEval q₀ q₁ (PiNat.prependWord w x) =
      doubleBaseWordEval q₀ q₁ w +
        PiNat.wordWeight (baseInv q₀ q₁) w * doubleBaseEval q₀ q₁ x := by
  induction w with
  | nil => simp
  | cons a u ih =>
    have hcons : PiNat.prependWord (a :: u) x = PiNat.prependWord [a] (PiNat.prependWord u x) :=
      PiNat.prependWord_append [a] u x
    have hhead : PiNat.prependWord [a] (PiNat.prependWord u x) 0 = a := by
      simpa using PiNat.prependWord_apply_of_lt (w := [a]) (x := PiNat.prependWord u x) (n := 0)
        (by simp)
    have hshift : shift 1 (PiNat.prependWord [a] (PiNat.prependWord u x)) =
        PiNat.prependWord u x :=
      funext fun k ↦ PiNat.prependWord_apply_length_add [a] (PiNat.prependWord u x) k
    rw [hcons, doubleBaseEval_eq_step hq₀ hq₁, hhead, hshift, ih, doubleBaseWordEval_cons,
      PiNat.wordWeight_cons, baseInv_def, add_div, add_div,
      div_eq_inv_mul (PiNat.wordWeight _ u * _)]
    ring

/-- Prefix-shift decomposition of `doubleBaseEval q₀ q₁ x` at any horizon `n : ℕ`. -/
theorem doubleBaseEval_eq_wordEval_add_shift {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x : ℕ → Fin 2) (n : ℕ) :
    doubleBaseEval q₀ q₁ x =
      doubleBaseWordEval q₀ q₁ (List.ofFn (fun i : Fin n ↦ x i)) +
        PiNat.wordWeight (baseInv q₀ q₁) (List.ofFn (fun i : Fin n ↦ x i)) *
          doubleBaseEval q₀ q₁ (shift n x) := by
  have hx : PiNat.prependWord (List.ofFn (fun i : Fin n ↦ x i)) (shift n x) = x := by
    have h := PiNat.prependWord_eq_self (w := List.ofFn (fun i : Fin n ↦ x i)) (y := x)
      fun i hi ↦ by simp
    have hsh : (fun k ↦ x ((List.ofFn (fun i : Fin n ↦ x i)).length + k)) = shift n x := by
      ext1 k; simp
    rwa [hsh] at h
  conv_lhs => rw [← hx, doubleBaseEval_prependWord hq₀ hq₁]

/-- Exact evaluation $\pi_{q_0, q_1}(10^\infty) = 1 / q_1$. -/
@[simp]
theorem doubleBaseEval_prependWord_one_zero (q₀ q₁ : ℝ) :
    doubleBaseEval q₀ q₁ (PiNat.prependWord [1] (fun _ ↦ 0)) = 1 / q₁ := by
  have hsum :
      Summable (fun k : ℕ ↦
        ((PiNat.prependWord [1] (fun _ ↦ (0 : Fin 2)) k).val : ℝ) /
          ∏ j ∈ Finset.range (k + 1),
            baseVal q₀ q₁ (PiNat.prependWord [1] (fun _ ↦ 0) j)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by simpa using hk)
    simp [PiNat.prependWord_apply_of_le (w := [(1 : Fin 2)]) hk1]
  rw [doubleBaseEval_def, hsum.tsum_eq_zero_add]
  have htail :
      (∑' k : ℕ, ((PiNat.prependWord [1] (fun _ ↦ (0 : Fin 2)) (k + 1)).val : ℝ) /
        ∏ j ∈ Finset.range (k + 2),
          baseVal q₀ q₁ (PiNat.prependWord [1] (fun _ ↦ 0) j)) = 0 := by
    convert tsum_zero with k
    have hk1 : ([1] : List (Fin 2)).length ≤ k + 1 := by simp
    simp [PiNat.prependWord_apply_of_le hk1]
  have h0 : PiNat.prependWord [1] (fun _ ↦ (0 : Fin 2)) 0 = 1 :=
    PiNat.prependWord_apply_of_lt (w := [1]) (n := 0) (by simp)
  simp [htail, h0]

/-- Exact evaluation $\pi_{q_0, q_1}(01^\infty) = 1 / (q_0 (q_1 - 1))$ for $1 < q_0, 1 < q_1$. -/
@[simp]
theorem doubleBaseEval_prependWord_zero_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    doubleBaseEval q₀ q₁ (PiNat.prependWord [0] (fun _ ↦ 1)) = 1 / (q₀ * (q₁ - 1)) := by
  rw [doubleBaseEval_prependWord hq₀ hq₁, doubleBaseEval_const_one hq₁]
  simp only [doubleBaseWordEval_cons, doubleBaseWordEval_nil, Fin.val_zero, Nat.cast_zero,
    add_zero, baseVal_zero, zero_div, zero_add, PiNat.wordWeight_cons, PiNat.wordWeight_nil,
    mul_one, baseInv_zero]
  field_simp

/-- Characterization $\pi_{q_0, q_1}(x) = 0 \iff x = 0^\infty$ for $1 < q_0$ and $1 < q_1$. -/
theorem doubleBaseEval_eq_zero_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {x : ℕ → Fin 2} : doubleBaseEval q₀ q₁ x = 0 ↔ x = fun _ ↦ 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ h ▸ doubleBaseEval_const_zero q₀ q₁⟩
  by_contra hxk
  have hxk1 : x k = 1 := by omega
  have hterm_pos :
      0 < ((x k).val : ℝ) / ∏ j ∈ Finset.range (k + 1), baseVal q₀ q₁ (x j) := by
    rw [hxk1, Fin.val_one, Nat.cast_one]
    exact div_pos one_pos
      (Finset.prod_pos fun j _ ↦ baseVal_pos (zero_lt_one.trans hq₀) (zero_lt_one.trans hq₁) _)
  have hle := (summable_doubleBaseEval_term hq₀ hq₁ x).le_tsum k fun m _ ↦
    doubleBaseEval_term_nonneg (zero_lt_one.trans hq₀) (zero_lt_one.trans hq₁) x m
  rw [doubleBaseEval_def] at h
  linarith

/-- Weighted symbolic Lipschitz estimate for `doubleBaseEval q₀ q₁`. -/
theorem abs_doubleBaseEval_sub_le {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x y : ℕ → Fin 2) :
    |doubleBaseEval q₀ q₁ x - doubleBaseEval q₀ q₁ y| ≤
      (1 / (q₁ - 1)) * PiNat.weightedSymDist (baseInv q₀ q₁) x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  set m := PiNat.firstDiff x y
  set w := List.ofFn (fun i : Fin m ↦ x i)
  have hwy : List.ofFn (fun i : Fin m ↦ y i) = w :=
    List.ext_getElem (by simp [w]) fun i hi1 hi2 ↦ by
      simp only [List.getElem_ofFn, w]
      exact (PiNat.apply_eq_of_lt_firstDiff (by simpa [w] using hi1)).symm
  rw [doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ x m,
    doubleBaseEval_eq_wordEval_add_shift hq₀ hq₁ y m, hwy, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, PiNat.wordWeight_prefix_eq, ← PiNat.weightedSymDist_of_ne _ hne,
    abs_of_nonneg (PiNat.weightedSymDist_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) x y),
    mul_comm]
  refine mul_le_mul_of_nonneg_right (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    (PiNat.weightedSymDist_nonneg (fun i ↦ (baseInv_pos hq₀ hq₁ i).le) x y)
  · linarith [doubleBaseEval_le hq₀ hq₁ (shift m x), doubleBaseEval_nonneg hq₀ hq₁ (shift m y)]
  · linarith [doubleBaseEval_le hq₀ hq₁ (shift m y), doubleBaseEval_nonneg hq₀ hq₁ (shift m x)]

private lemma continuousAt_wordEval_prefix {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x₀ : ℕ → Fin 2) (N : ℕ) :
    ContinuousAt
      (fun p : ℝ × ℝ × (ℕ → Fin 2) ↦
        doubleBaseWordEval p.1 p.2.1 (List.ofFn (fun i : Fin N ↦ p.2.2 i)))
      (q₀, q₁, x₀) := by
  have h_word :
      ∀ w : List (Fin 2),
        ContinuousAt (fun p : ℝ × ℝ × (ℕ → Fin 2) ↦ doubleBaseWordEval p.1 p.2.1 w)
          (q₀, q₁, x₀) := by
    intro w
    induction w with
    | nil => exact continuousAt_const
    | cons a u ih =>
      fin_cases a
      · simp only [doubleBaseWordEval_cons, Fin.zero_eta, Fin.val_zero, Nat.cast_zero, zero_add,
          baseVal_zero]
        exact ih.div continuousAt_fst (zero_lt_one.trans hq₀).ne'
      · simp only [doubleBaseWordEval_cons, Fin.mk_one, Fin.val_one, Nat.cast_one, baseVal_one]
        exact (continuousAt_const.add ih).div (continuousAt_fst.comp continuousAt_snd)
          (zero_lt_one.trans hq₁).ne'
  refine (h_word (List.ofFn (fun i : Fin N ↦ x₀ i))).congr_of_eventuallyEq ?_
  have hcyl : (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ PiNat.cylinder x₀ N) ∈ 𝓝 (q₀, q₁, x₀) :=
    prod_mem_nhds univ_mem (prod_mem_nhds univ_mem
      ((PiNat.isOpen_cylinder _ x₀ N).mem_nhds (PiNat.self_mem_cylinder x₀ N)))
  filter_upwards [hcyl] with p hp
  have hp_eq : List.ofFn (fun i : Fin N ↦ p.2.2 i) = List.ofFn (fun i : Fin N ↦ x₀ i) :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp only [List.getElem_ofFn]
      exact PiNat.mem_cylinder_iff.mp hp.2.2 i (by simpa using hi)
  rw [hp_eq]

/-- Joint continuity of `(q₀, q₁, x) ↦ doubleBaseEval q₀ q₁ x` on `{p | 1 < p.1 ∧ 1 < p.2.1}`. -/
theorem continuousOn_doubleBaseEval :
    ContinuousOn (fun p : ℝ × ℝ × (ℕ → Fin 2) ↦ doubleBaseEval p.1 p.2.1 p.2.2)
      {p | 1 < p.1 ∧ 1 < p.2.1} := by
  have hopen : IsOpen {p : ℝ × ℝ × (ℕ → Fin 2) | 1 < p.1 ∧ 1 < p.2.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
  refine hopen.continuousOn_iff.mpr fun ⟨q₀, q₁, x₀⟩ ⟨hq₀, hq₁⟩ ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set r₀ := (1 + min q₀ q₁) / 2
  have hr₀_gt : 1 < r₀ := by simp [r₀]; linarith [lt_min hq₀ hq₁]
  have hr₀_q₀ : r₀ < q₀ := by simp [r₀]; linarith [min_le_left q₀ q₁, lt_min hq₀ hq₁]
  have hr₀_q₁ : r₀ < q₁ := by simp [r₀]; linarith [min_le_right q₀ q₁, lt_min hq₀ hq₁]
  have hr₀_inv_lt : r₀⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr₀_gt
  have hr₀_inv_pos : 0 < r₀⁻¹ := inv_pos.mpr (zero_lt_one.trans hr₀_gt)
  have hr₀_sub : 0 < r₀ - 1 := sub_pos.mpr hr₀_gt
  have htend : Tendsto (fun N : ℕ ↦ (r₀⁻¹) ^ N * (1 / (r₀ - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀_inv_pos.le hr₀_inv_lt).mul_const
      (1 / (r₀ - 1))
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))).exists
  have htail_bound :
      ∀ a b : ℝ, r₀ < a → r₀ < b → ∀ x : ℕ → Fin 2,
        |doubleBaseEval a b x - doubleBaseWordEval a b (List.ofFn (fun i : Fin N ↦ x i))| <
          ε / 3 := by
    intro a b ha hb x
    have ha1 : 1 < a := hr₀_gt.trans ha
    have hb1 : 1 < b := hr₀_gt.trans hb
    rw [doubleBaseEval_eq_wordEval_add_shift ha1 hb1 x N, add_sub_cancel_left, abs_mul,
      abs_of_nonneg (PiNat.wordWeight_nonneg (fun i ↦ (baseInv_pos ha1 hb1 i).le) _),
      abs_of_nonneg (doubleBaseEval_nonneg ha1 hb1 _)]
    have hw_le : PiNat.wordWeight (baseInv a b) (List.ofFn (fun i : Fin N ↦ x i)) ≤
        (r₀⁻¹) ^ N := by
      calc PiNat.wordWeight (baseInv a b) (List.ofFn (fun i : Fin N ↦ x i))
          ≤ (Finset.univ.sup' Finset.univ_nonempty (baseInv a b)) ^ N := by
            simpa using PiNat.wordWeight_le_pow_sup (fun i ↦ (baseInv_pos ha1 hb1 i).le)
              (List.ofFn (fun i : Fin N ↦ x i))
        _ ≤ (r₀⁻¹) ^ N := by
            refine pow_le_pow_left₀
              ((baseInv_pos ha1 hb1 0).le.trans (Finset.le_sup' _ (Finset.mem_univ 0)))
              ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ ?_) N
            fin_cases i
            · exact inv_anti₀ (zero_lt_one.trans hr₀_gt) ha.le
            · exact inv_anti₀ (zero_lt_one.trans hr₀_gt) hb.le
    have heval_le : doubleBaseEval a b (shift N x) ≤ 1 / (r₀ - 1) :=
      (doubleBaseEval_le ha1 hb1 _).trans
        (one_div_le_one_div_of_le hr₀_sub (sub_le_sub_right hb.le 1))
    exact (mul_le_mul hw_le heval_le (doubleBaseEval_nonneg ha1 hb1 _)
      (pow_nonneg hr₀_inv_pos.le N)).trans_lt hN
  have hopen_r : IsOpen {p : ℝ × ℝ × (ℕ → Fin 2) | r₀ < p.1 ∧ r₀ < p.2.1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
  have hmem₁ : {p : ℝ × ℝ × (ℕ → Fin 2) | r₀ < p.1 ∧ r₀ < p.2.1} ∈ 𝓝 (q₀, q₁, x₀) :=
    hopen_r.mem_nhds ⟨hr₀_q₀, hr₀_q₁⟩
  have hmem₂ : ∀ᶠ p : ℝ × ℝ × (ℕ → Fin 2) in 𝓝 (q₀, q₁, x₀),
      dist (doubleBaseWordEval p.1 p.2.1 (List.ofFn (fun i : Fin N ↦ p.2.2 i)))
        (doubleBaseWordEval q₀ q₁ (List.ofFn (fun i : Fin N ↦ x₀ i))) < ε / 3 :=
    Metric.tendsto_nhds.mp (continuousAt_wordEval_prefix hq₀ hq₁ x₀ N) (ε / 3) (by linarith)
  filter_upwards [hmem₁, hmem₂] with p hp_r hp_mid
  rw [Real.dist_eq] at hp_mid ⊢
  have hp_tail := htail_bound p.1 p.2.1 hp_r.1 hp_r.2 p.2.2
  have h0_tail := htail_bound q₀ q₁ hr₀_q₀ hr₀_q₁ x₀
  linarith [abs_sub_le (doubleBaseEval p.1 p.2.1 p.2.2)
      (doubleBaseWordEval p.1 p.2.1 (List.ofFn (fun i : Fin N ↦ p.2.2 i)))
      (doubleBaseEval q₀ q₁ x₀),
    abs_sub_le (doubleBaseWordEval p.1 p.2.1 (List.ofFn (fun i : Fin N ↦ p.2.2 i)))
      (doubleBaseWordEval q₀ q₁ (List.ofFn (fun i : Fin N ↦ x₀ i)))
      (doubleBaseEval q₀ q₁ x₀),
    abs_sub_comm (doubleBaseEval q₀ q₁ x₀)
      (doubleBaseWordEval q₀ q₁ (List.ofFn (fun i : Fin N ↦ x₀ i)))]

/-- Contractive uniqueness principle: any bounded functional satisfying the homogeneous one-step
contraction $|F(x)| \le \max(q_0^{-1}, q_1^{-1}) |F(\sigma(x))|$ vanishes identically. -/
private lemma eq_zero_of_step_contraction {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {Δ : (ℕ → Fin 2) → ℝ} {B : ℝ} (hbound : ∀ x, |Δ x| ≤ B)
    (hstep : ∀ x, |Δ x| ≤ max q₀⁻¹ q₁⁻¹ * |Δ (shift 1 x)|) (x : ℕ → Fin 2) :
    Δ x = 0 := by
  set r := max q₀⁻¹ q₁⁻¹
  have hr0 : 0 ≤ r := le_trans (inv_nonneg.mpr (zero_lt_one.trans hq₀).le) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (inv_lt_one_of_one_lt₀ hq₀) (inv_lt_one_of_one_lt₀ hq₁)
  have hiter : ∀ n : ℕ, ∀ y : ℕ → Fin 2, |Δ y| ≤ r ^ n * B := by
    intro n
    induction n with
    | zero => intro y; simpa using hbound y
    | succ n ih =>
      intro y
      calc |Δ y|
          ≤ r * |Δ (shift 1 y)| := hstep y
        _ ≤ r * (r ^ n * B) := mul_le_mul_of_nonneg_left (ih (shift 1 y)) hr0
        _ = r ^ (n + 1) * B := by ring
  have htend : Tendsto (fun n : ℕ ↦ r ^ n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const B
  exact abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hiter n x) (abs_nonneg _))

/-- Bit-complement duality $\pi_{q_1, q_0}(1 - x) = (1 - (q_1 - 1) \pi_{q_0, q_1}(x)) / (q_0 - 1)$
for $1 < q_0$ and $1 < q_1$. -/
theorem doubleBaseEval_sub_one {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) (x : ℕ → Fin 2) :
    doubleBaseEval q₁ q₀ (fun n ↦ 1 - x n) =
      (1 - (q₁ - 1) * doubleBaseEval q₀ q₁ x) / (q₀ - 1) := by
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₁_pos : 0 < q₁ := zero_lt_one.trans hq₁
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  let Δ : (ℕ → Fin 2) → ℝ := fun y ↦
    doubleBaseEval q₁ q₀ (fun n ↦ 1 - y n) -
      (1 - (q₁ - 1) * doubleBaseEval q₀ q₁ y) / (q₀ - 1)
  have hΔ : ∀ y, Δ y = doubleBaseEval q₁ q₀ (fun n ↦ 1 - y n) -
      (1 - (q₁ - 1) * doubleBaseEval q₀ q₁ y) / (q₀ - 1) := fun _ ↦ rfl
  suffices h0 : Δ x = 0 from sub_eq_zero.mp h0
  refine eq_zero_of_step_contraction hq₀ hq₁ (B := 1 / (q₀ - 1) + 1 / (q₀ - 1)) (fun y ↦ ?_)
    (fun y ↦ ?_) x
  · have hl0 : 0 ≤ doubleBaseEval q₁ q₀ (fun n ↦ 1 - y n) := doubleBaseEval_nonneg hq₁ hq₀ _
    have hl1 : doubleBaseEval q₁ q₀ (fun n ↦ 1 - y n) ≤ 1 / (q₀ - 1) := doubleBaseEval_le hq₁ hq₀ _
    have hr0 : 0 ≤ (1 - (q₁ - 1) * doubleBaseEval q₀ q₁ y) / (q₀ - 1) := by
      refine div_nonneg ?_ hq₀_sub.le
      have hy_le := doubleBaseEval_le hq₀ hq₁ y
      have hmul : (q₁ - 1) * doubleBaseEval q₀ q₁ y ≤ 1 := by
        calc (q₁ - 1) * doubleBaseEval q₀ q₁ y
            ≤ (q₁ - 1) * (1 / (q₁ - 1)) := mul_le_mul_of_nonneg_left hy_le hq₁_sub.le
          _ = 1 := mul_one_div_cancel hq₁_sub.ne'
      linarith
    have hr1 : (1 - (q₁ - 1) * doubleBaseEval q₀ q₁ y) / (q₀ - 1) ≤ 1 / (q₀ - 1) := by
      refine div_le_div_of_nonneg_right ?_ hq₀_sub.le
      linarith [mul_nonneg hq₁_sub.le (doubleBaseEval_nonneg hq₀ hq₁ y)]
    rw [hΔ y]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hshift_comp : shift 1 (fun n ↦ 1 - y n) = fun n ↦ 1 - shift 1 y n := rfl
    have hstep_eq : Δ y = baseInv q₀ q₁ (y 0) * Δ (shift 1 y) := by
      rw [hΔ y, hΔ (shift 1 y), doubleBaseEval_eq_step hq₁ hq₀ (fun n ↦ 1 - y n), hshift_comp,
        doubleBaseEval_eq_step hq₀ hq₁ y]
      cases h0 : y 0 using Fin.cases with
      | zero =>
        simp only [sub_zero, Fin.val_one, Nat.cast_one, baseVal_one, Fin.val_zero,
          Nat.cast_zero, zero_add, baseVal_zero, baseInv_zero]
        field_simp
        ring
      | succ j =>
        obtain rfl : j = 0 := Fin.eq_zero j
        simp only [Fin.succ_zero_eq_one, sub_self, Fin.val_zero, Nat.cast_zero, zero_add,
          baseVal_zero, Fin.val_one, Nat.cast_one, baseVal_one, baseInv_one]
        field_simp
        ring
    rw [hstep_eq, abs_mul, abs_of_nonneg (baseInv_pos hq₀ hq₁ (y 0)).le]
    exact mul_le_mul_of_nonneg_right (baseInv_le_max q₀ q₁ (y 0)) (abs_nonneg _)

/-- Characterization $\pi_{q_0, q_1}(x) = 1 / (q_1 - 1) \iff x = 1^\infty$ for
$1 < q_0$ and $1 < q_1$. -/
theorem doubleBaseEval_eq_max_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {x : ℕ → Fin 2} : doubleBaseEval q₀ q₁ x = 1 / (q₁ - 1) ↔ x = fun _ ↦ 1 := by
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₁_sub : 0 < q₁ - 1 := sub_pos.mpr hq₁
  constructor
  · intro h
    have hcomp : doubleBaseEval q₁ q₀ (fun n ↦ 1 - x n) = 0 := by
      rw [doubleBaseEval_sub_one hq₀ hq₁ x, h]
      field_simp
      ring
    have hzero := (doubleBaseEval_eq_zero_iff hq₁ hq₀).mp hcomp
    ext n
    have hn : 1 - x n = 0 := congrFun hzero n
    omega
  · rintro rfl
    exact doubleBaseEval_const_one hq₁

/-! ### Part 2: Binary Substitution Rescaling and Analyticity of Base-Power Differences -/

/-- Effective base $(\mathrm{wordWeight}(q_0^{-1}, q_1^{-1})(w))^{-1}$ of a finite word `w`. -/
noncomputable def doubleBaseSubstBase (q₀ q₁ : ℝ) (w : List (Fin 2)) : ℝ :=
  (PiNat.wordWeight (baseInv q₀ q₁) w)⁻¹

theorem doubleBaseSubstBase_def (q₀ q₁ : ℝ) (w : List (Fin 2)) :
    doubleBaseSubstBase q₀ q₁ w = (PiNat.wordWeight (baseInv q₀ q₁) w)⁻¹ := rfl

/-- For any nonempty word `w` and bases `1 < q₀, 1 < q₁`, `1 < doubleBaseSubstBase q₀ q₁ w`. -/
theorem one_lt_doubleBaseSubstBase {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {w : List (Fin 2)} (hw : w ≠ []) : 1 < doubleBaseSubstBase q₀ q₁ w :=
  (one_lt_inv₀ (PiNat.wordWeight_pos (baseInv_pos hq₀ hq₁) w)).mpr
    (PiNat.wordWeight_lt_one_of_ne_nil (baseInv_pos hq₀ hq₁) (baseInv_lt_one hq₀ hq₁) hw)

/-- Constant offset in the affine rescaling formula for a binary stream substitution `0 ↦ u`. -/
noncomputable def doubleBaseSubstOffset (q₀ q₁ : ℝ) (u : List (Fin 2)) : ℝ :=
  doubleBaseSubstBase q₀ q₁ u * doubleBaseWordEval q₀ q₁ u / (doubleBaseSubstBase q₀ q₁ u - 1)

theorem doubleBaseSubstOffset_def (q₀ q₁ : ℝ) (u : List (Fin 2)) :
    doubleBaseSubstOffset q₀ q₁ u =
      doubleBaseSubstBase q₀ q₁ u * doubleBaseWordEval q₀ q₁ u /
        (doubleBaseSubstBase q₀ q₁ u - 1) := rfl

/-- Linear slope in the affine rescaling formula for a binary stream substitution `0 ↦ u, 1 ↦ v`. -/
noncomputable def doubleBaseSubstSlope (q₀ q₁ : ℝ) (u v : List (Fin 2)) : ℝ :=
  doubleBaseSubstBase q₀ q₁ v * doubleBaseWordEval q₀ q₁ v -
    (doubleBaseSubstBase q₀ q₁ v - 1) * doubleBaseSubstOffset q₀ q₁ u

theorem doubleBaseSubstSlope_def (q₀ q₁ : ℝ) (u v : List (Fin 2)) :
    doubleBaseSubstSlope q₀ q₁ u v =
      doubleBaseSubstBase q₀ q₁ v * doubleBaseWordEval q₀ q₁ v -
        (doubleBaseSubstBase q₀ q₁ v - 1) * doubleBaseSubstOffset q₀ q₁ u := rfl

/-- Affine rescaling identity for any binary substitution map `f` satisfying
`f x = prependWord (if x 0 = 0 then u else v) (f (shift 1 x))` with nonempty words `u, v`. -/
theorem doubleBaseEval_subst_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u v : List (Fin 2)} (hu : u ≠ []) (hv : v ≠ [])
    {f : (ℕ → Fin 2) → (ℕ → Fin 2)}
    (hf : ∀ x, f x = PiNat.prependWord (if x 0 = 0 then u else v) (f (shift 1 x)))
    (x : ℕ → Fin 2) :
    doubleBaseEval q₀ q₁ (f x) =
      doubleBaseSubstOffset q₀ q₁ u +
        doubleBaseSubstSlope q₀ q₁ u v *
          doubleBaseEval (doubleBaseSubstBase q₀ q₁ u) (doubleBaseSubstBase q₀ q₁ v) x := by
  set q'₀ := doubleBaseSubstBase q₀ q₁ u
  set q'₁ := doubleBaseSubstBase q₀ q₁ v
  have hq'₀ : 1 < q'₀ := one_lt_doubleBaseSubstBase hq₀ hq₁ hu
  have hq'₁ : 1 < q'₁ := one_lt_doubleBaseSubstBase hq₀ hq₁ hv
  have hq'₀_pos : 0 < q'₀ := zero_lt_one.trans hq'₀
  have hq'₁_pos : 0 < q'₁ := zero_lt_one.trans hq'₁
  have hq'₀_sub : 0 < q'₀ - 1 := sub_pos.mpr hq'₀
  have hq'₁_sub : 0 < q'₁ - 1 := sub_pos.mpr hq'₁
  set c₀ := doubleBaseSubstOffset q₀ q₁ u
  set c₁ := doubleBaseSubstSlope q₀ q₁ u v
  set Δ : (ℕ → Fin 2) → ℝ := fun y ↦
    doubleBaseEval q₀ q₁ (f y) - (c₀ + c₁ * doubleBaseEval q'₀ q'₁ y)
  suffices h0 : Δ x = 0 from sub_eq_zero.mp h0
  set B := 1 / (q₁ - 1) + |c₀| + |c₁| * (1 / (q'₁ - 1))
  refine eq_zero_of_step_contraction hq'₀ hq'₁ (B := B) (fun y ↦ ?_) (fun y ↦ ?_) x
  · dsimp [Δ, B]
    have hfy0 : 0 ≤ doubleBaseEval q₀ q₁ (f y) := doubleBaseEval_nonneg hq₀ hq₁ _
    have hfy1 : doubleBaseEval q₀ q₁ (f y) ≤ 1 / (q₁ - 1) := doubleBaseEval_le hq₀ hq₁ _
    have hy0 : 0 ≤ doubleBaseEval q'₀ q'₁ y := doubleBaseEval_nonneg hq'₀ hq'₁ _
    have hy1 : doubleBaseEval q'₀ q'₁ y ≤ 1 / (q'₁ - 1) := doubleBaseEval_le hq'₀ hq'₁ _
    have hmul : |c₁ * doubleBaseEval q'₀ q'₁ y| ≤ |c₁| * (1 / (q'₁ - 1)) := by
      rw [abs_mul, abs_of_nonneg hy0]
      exact mul_le_mul_of_nonneg_left hy1 (abs_nonneg _)
    exact abs_le.mpr
      ⟨by linarith [le_abs_self c₀, (abs_le.mp hmul).2],
       by linarith [neg_abs_le c₀, (abs_le.mp hmul).1]⟩
  · have hstep_eq : Δ y = baseInv q'₀ q'₁ (y 0) * Δ (shift 1 y) := by
      dsimp [Δ]
      conv_lhs => rw [hf y, doubleBaseEval_prependWord hq₀ hq₁,
        doubleBaseEval_eq_step hq'₀ hq'₁ y]
      cases hy0 : y 0 using Fin.cases with
      | zero =>
        simp only [↓reduceIte, Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero, baseInv_zero]
        have hwu : PiNat.wordWeight (baseInv q₀ q₁) u = q'₀⁻¹ := by
          simp [q'₀, doubleBaseSubstBase_def]
        rw [hwu]
        dsimp [c₀, doubleBaseSubstOffset]
        change doubleBaseWordEval q₀ q₁ u + q'₀⁻¹ * doubleBaseEval q₀ q₁ (f (shift 1 y)) -
            (q'₀ * doubleBaseWordEval q₀ q₁ u / (q'₀ - 1) +
              c₁ * (doubleBaseEval q'₀ q'₁ (shift 1 y) / q'₀)) =
          q'₀⁻¹ * (doubleBaseEval q₀ q₁ (f (shift 1 y)) -
            (q'₀ * doubleBaseWordEval q₀ q₁ u / (q'₀ - 1) +
              c₁ * doubleBaseEval q'₀ q'₁ (shift 1 y)))
        field_simp
        ring
      | succ j =>
        obtain rfl : j = 0 := Fin.eq_zero j
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Fin.succ_zero_eq_one, h10, ↓reduceIte, Fin.val_one, Nat.cast_one, baseVal_one,
          baseInv_one]
        have hwv : PiNat.wordWeight (baseInv q₀ q₁) v = q'₁⁻¹ := by
          simp [q'₁, doubleBaseSubstBase_def]
        rw [hwv]
        have hc₁ : c₁ = q'₁ * doubleBaseWordEval q₀ q₁ v - (q'₁ - 1) * c₀ := rfl
        rw [hc₁]
        field_simp
        ring
    rw [hstep_eq, abs_mul, abs_of_nonneg (baseInv_pos hq'₀ hq'₁ (y 0)).le]
    exact mul_le_mul_of_nonneg_right (baseInv_le_max q'₀ q'₁ (y 0)) (abs_nonneg _)

/-- Unconditional Hausdorff dimension bound under a binary substitution `f`:
`dimH (doubleBaseEval q₀ q₁ '' (f '' S)) ≤ dimH (doubleBaseEval q'₀ q'₁ '' S)` whether or not
`doubleBaseSubstSlope q₀ q₁ u v` vanishes. -/
theorem dimH_image_doubleBaseEval_subst_le {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u v : List (Fin 2)} (hu : u ≠ []) (hv : v ≠ [])
    {f : (ℕ → Fin 2) → (ℕ → Fin 2)}
    (hf : ∀ x, f x = PiNat.prependWord (if x 0 = 0 then u else v) (f (shift 1 x)))
    (S : Set (ℕ → Fin 2)) :
    dimH (doubleBaseEval q₀ q₁ '' (f '' S)) ≤
      dimH (doubleBaseEval (doubleBaseSubstBase q₀ q₁ u) (doubleBaseSubstBase q₀ q₁ v) '' S) := by
  set c₀ := doubleBaseSubstOffset q₀ q₁ u
  set c₁ := doubleBaseSubstSlope q₀ q₁ u v
  set q'₀ := doubleBaseSubstBase q₀ q₁ u
  set q'₁ := doubleBaseSubstBase q₀ q₁ v
  have himg :
      doubleBaseEval q₀ q₁ '' (f '' S) =
        (fun y : ℝ ↦ c₀ + c₁ * y) '' (doubleBaseEval q'₀ q'₁ '' S) := by
    rw [← image_comp, ← image_comp]
    refine image_congr fun x _ ↦ ?_
    exact doubleBaseEval_subst_eq hq₀ hq₁ hu hv hf x
  rw [himg]
  have hdiff : Differentiable ℝ (fun y : ℝ ↦ c₀ + c₁ * y) := by fun_prop
  exact hdiff.differentiableOn.dimH_image_le

/-- Nondegenerate Hausdorff dimension invariance under a binary substitution when
`doubleBaseSubstSlope q₀ q₁ u v ≠ 0`. -/
theorem dimH_image_doubleBaseEval_subst_eq {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u v : List (Fin 2)} (hu : u ≠ []) (hv : v ≠ [])
    (hslope : doubleBaseSubstSlope q₀ q₁ u v ≠ 0)
    {f : (ℕ → Fin 2) → (ℕ → Fin 2)}
    (hf : ∀ x, f x = PiNat.prependWord (if x 0 = 0 then u else v) (f (shift 1 x)))
    (S : Set (ℕ → Fin 2)) :
    dimH (doubleBaseEval q₀ q₁ '' (f '' S)) =
      dimH (doubleBaseEval (doubleBaseSubstBase q₀ q₁ u) (doubleBaseSubstBase q₀ q₁ v) '' S) := by
  refine le_antisymm (dimH_image_doubleBaseEval_subst_le hq₀ hq₁ hu hv hf S) ?_
  set c₀ := doubleBaseSubstOffset q₀ q₁ u
  set c₁ := doubleBaseSubstSlope q₀ q₁ u v
  set q'₀ := doubleBaseSubstBase q₀ q₁ u
  set q'₁ := doubleBaseSubstBase q₀ q₁ v
  have hrev :
      doubleBaseEval q'₀ q'₁ '' S =
        (fun z : ℝ ↦ (z - c₀) / c₁) '' (doubleBaseEval q₀ q₁ '' (f '' S)) := by
    rw [← image_comp, ← image_comp]
    refine image_congr fun x _ ↦ ?_
    simp only [Function.comp_apply, doubleBaseEval_subst_eq hq₀ hq₁ hu hv hf x]
    change doubleBaseEval q'₀ q'₁ x = (c₀ + c₁ * doubleBaseEval q'₀ q'₁ x - c₀) / c₁
    field_simp
    ring
  conv_lhs => rw [hrev]
  have hdiff : Differentiable ℝ (fun z : ℝ ↦ (z - c₀) / c₁) := by fun_prop
  exact hdiff.differentiableOn.dimH_image_le

/-- Large-$t$ positivity: for $1 < q_0, 1 < q_1$, $a_0 = 0$, and $b_0 = 1$,
$\pi_{q_0^t, q_1^t}(a) < \pi_{q_0^t, q_1^t}(b)$ for all sufficiently large $t > 0$. -/
theorem eventually_doubleBaseEval_rpow_lt {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T,
      doubleBaseEval (q₀ ^ t) (q₁ ^ t) a < doubleBaseEval (q₀ ^ t) (q₁ ^ t) b := by
  have hlog₀ : 0 < Real.log q₀ := Real.log_pos hq₀
  have hlog₁ : 0 < Real.log q₁ := Real.log_pos hq₁
  set T : ℝ := max (Real.log 2 / Real.log q₀) (Real.log 2 / Real.log q₁) + 1
  have hT_pos : 0 < T :=
    add_pos_of_nonneg_of_pos
      (le_trans (div_nonneg (Real.log_nonneg one_le_two) hlog₀.le) (le_max_left _ _)) zero_lt_one
  refine ⟨T, hT_pos, fun t ht ↦ ?_⟩
  have hmax_lt : max (Real.log 2 / Real.log q₀) (Real.log 2 / Real.log q₁) < t := by
    have h1 : max (Real.log 2 / Real.log q₀) (Real.log 2 / Real.log q₁) < T :=
      lt_add_one _
    exact h1.trans_le ht
  have hq₀t_gt2 : 2 < q₀ ^ t := by
    have ht0 : Real.log 2 / Real.log q₀ < t := (le_max_left _ _).trans_lt hmax_lt
    rw [div_lt_iff₀ hlog₀] at ht0
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq₀), ← Real.exp_log two_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hq₁t_gt2 : 2 < q₁ ^ t := by
    have ht1 : Real.log 2 / Real.log q₁ < t := (le_max_right _ _).trans_lt hmax_lt
    rw [div_lt_iff₀ hlog₁] at ht1
    rw [Real.rpow_def_of_pos (zero_lt_one.trans hq₁), ← Real.exp_log two_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hq₀t : 1 < q₀ ^ t := by linarith
  have hq₁t : 1 < q₁ ^ t := by linarith
  have ha_le : doubleBaseEval (q₀ ^ t) (q₁ ^ t) a ≤ 1 / (q₀ ^ t * (q₁ ^ t - 1)) := by
    rw [doubleBaseEval_eq_step hq₀t hq₁t a, ha0]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, baseVal_zero]
    rw [mul_comm (q₀ ^ t), ← div_div]
    exact div_le_div_of_nonneg_right (doubleBaseEval_le hq₀t hq₁t _) (by positivity)
  have hb_ge : 1 / (q₁ ^ t) ≤ doubleBaseEval (q₀ ^ t) (q₁ ^ t) b := by
    rw [doubleBaseEval_eq_step hq₀t hq₁t b, hb0]
    simp only [Fin.val_one, Nat.cast_one, baseVal_one]
    exact div_le_div_of_nonneg_right
      (by linarith [doubleBaseEval_nonneg hq₀t hq₁t (shift 1 b)]) (by positivity)
  refine ha_le.trans_lt (lt_of_lt_of_le ?_ hb_ge)
  rw [one_div_lt_one_div (by positivity) (by positivity)]
  nlinarith

/-- Complexified Dirichlet-type series extending $t \mapsto \pi_{q_0^t, q_1^t}(x)$ to
$\{z \in \mathbb{C} \mid 0 < \mathrm{Re}(z)\}$. -/
private noncomputable def complexDoubleBaseEval (q₀ q₁ : ℝ) (x : ℕ → Fin 2) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((x k).val : ℂ) *
    Complex.exp (-z * ∑ j ∈ Finset.range (k + 1), (Real.log (baseVal q₀ q₁ (x j)) : ℂ))

private lemma differentiableOn_complexDoubleBaseEval {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x : ℕ → Fin 2) :
    DifferentiableOn ℂ (complexDoubleBaseEval q₀ q₁ x) {z : ℂ | 0 < z.re} := by
  set cmin := min (Real.log q₀) (Real.log q₁)
  have hcmin : 0 < cmin := lt_min (Real.log_pos hq₀) (Real.log_pos hq₁)
  have hsum_ge : ∀ k : ℕ, ((k : ℝ) + 1) * cmin ≤
      ∑ j ∈ Finset.range (k + 1), Real.log (baseVal q₀ q₁ (x j)) := by
    intro k
    calc ((k : ℝ) + 1) * cmin
        = ∑ _ ∈ Finset.range (k + 1), cmin := by simp [Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.range (k + 1), Real.log (baseVal q₀ q₁ (x j)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rcases (by omega : x j = 0 ∨ x j = 1) with hxj | hxj
          · rw [hxj, baseVal_zero]; exact min_le_left _ _
          · rw [hxj, baseVal_one]; exact min_le_right _ _
  have h_half : ∀ η : ℝ, 0 < η →
      DifferentiableOn ℂ (complexDoubleBaseEval q₀ q₁ x) {z : ℂ | η < z.re} := by
    intro η hη
    have hopen : IsOpen {z : ℂ | η < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hr_lt : Real.exp (-η * cmin) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hr_nn : 0 ≤ Real.exp (-η * cmin) := (Real.exp_pos _).le
    have hu_sum : Summable (fun k : ℕ ↦ (Real.exp (-η * cmin)) ^ (k + 1)) := by
      simpa [pow_succ'] using (summable_geometric_of_lt_one hr_nn hr_lt).mul_left
        (Real.exp (-η * cmin))
    refine Complex.differentiableOn_tsum_of_summable_norm hu_sum (fun k ↦ ?_) hopen
      (fun k w hw ↦ ?_)
    · refine Differentiable.differentiableOn ?_
      fun_prop
    · simp only [norm_mul, Complex.norm_exp]
      have hxk_le : ‖((x k).val : ℂ)‖ ≤ 1 := by
        rcases (by omega : x k = 0 ∨ x k = 1) with hxk | hxk <;> simp [hxk]
      have hre_eq :
          (-w * ∑ j ∈ Finset.range (k + 1), (Real.log (baseVal q₀ q₁ (x j)) : ℂ)).re =
            -w.re * ∑ j ∈ Finset.range (k + 1), Real.log (baseVal q₀ q₁ (x j)) := by
        rw [← Complex.ofReal_sum]
        simp [Complex.mul_re]
      have hexp_le :
          Real.exp ((-w * ∑ j ∈ Finset.range (k + 1),
            (Real.log (baseVal q₀ q₁ (x j)) : ℂ)).re) ≤ (Real.exp (-η * cmin)) ^ (k + 1) := by
        rw [hre_eq, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hw_re : η < w.re := hw
        have hS := hsum_ge k
        have hS_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), Real.log (baseVal q₀ q₁ (x j)) :=
          le_trans (by positivity) hS
        push_cast
        nlinarith
      calc ‖((x k).val : ℂ)‖ *
            Real.exp ((-w * ∑ j ∈ Finset.range (k + 1),
              (Real.log (baseVal q₀ q₁ (x j)) : ℂ)).re)
          ≤ 1 * (Real.exp (-η * cmin)) ^ (k + 1) :=
            mul_le_mul hxk_le hexp_le (Real.exp_pos _).le zero_le_one
        _ = (Real.exp (-η * cmin)) ^ (k + 1) := one_mul _
  intro z hz
  have hz_pos : 0 < z.re := hz
  have hopen_half : IsOpen {w : ℂ | z.re / 2 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  exact ((h_half (z.re / 2) (half_pos hz_pos)).differentiableAt
    (hopen_half.mem_nhds (half_lt_self hz_pos))).differentiableWithinAt

private lemma complexDoubleBaseEval_ofReal {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (x : ℕ → Fin 2) (t : ℝ) :
    complexDoubleBaseEval q₀ q₁ x (t : ℂ) = (doubleBaseEval (q₀ ^ t) (q₁ ^ t) x : ℂ) := by
  rw [doubleBaseEval_def, Complex.ofReal_tsum, complexDoubleBaseEval]
  congr 1
  ext k
  simp only [Complex.ofReal_div, Complex.ofReal_natCast]
  rw [div_eq_mul_inv]
  congr 1
  have hprod_eq :
      ∏ j ∈ Finset.range (k + 1), baseVal (q₀ ^ t) (q₁ ^ t) (x j) =
        Real.exp (t * ∑ j ∈ Finset.range (k + 1), Real.log (baseVal q₀ q₁ (x j))) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases (by omega : x j = 0 ∨ x j = 1) with hxj | hxj
    · simp [hxj, Real.rpow_def_of_pos (zero_lt_one.trans hq₀), mul_comm]
    · simp [hxj, Real.rpow_def_of_pos (zero_lt_one.trans hq₁), mul_comm]
  rw [← Complex.ofReal_inv, hprod_eq, ← Real.exp_neg, Complex.ofReal_exp]
  congr 1
  rw [← Complex.ofReal_sum]
  push_cast
  ring

/-- Isolated-zero property on $(0, \infty)$: for $1 < q_0, 1 < q_1$, $a_0 = 0$, $b_0 = 1$, and
every $s > 0$ and $\delta > 0$, there exists $\varepsilon \in (0, \min(s, \delta))$ with
$\pi_{q_0^{s - \varepsilon}, q_1^{s - \varepsilon}}(a) \ne
\pi_{q_0^{s - \varepsilon}, q_1^{s - \varepsilon}}(b)$. -/
theorem exists_doubleBaseEval_rpow_sub_ne {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {a b : ℕ → Fin 2} (ha0 : a 0 = 0) (hb0 : b 0 = 1)
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ ε ∈ Ioo 0 (min s δ),
      doubleBaseEval (q₀ ^ (s - ε)) (q₁ ^ (s - ε)) a ≠
        doubleBaseEval (q₀ ^ (s - ε)) (q₁ ^ (s - ε)) b := by
  by_contra! hall
  set U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  set F : ℂ → ℂ := fun z ↦ complexDoubleBaseEval q₀ q₁ b z - complexDoubleBaseEval q₀ q₁ a z
  have hF_diff : DifferentiableOn ℂ F U :=
    (differentiableOn_complexDoubleBaseEval hq₀ hq₁ b).sub
      (differentiableOn_complexDoubleBaseEval hq₀ hq₁ a)
  have hF_ana : AnalyticOnNhd ℂ F U := (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr
    hF_diff
  set m := min s δ
  have hm : 0 < m := lt_min hs hδ
  set seq : ℕ → ℂ := fun n ↦ ((s - m / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hseq_mem : ∀ n : ℕ, seq n ∈ {z : ℂ | F z = 0} \ {(s : ℂ)} := by
    intro n
    have hε_pos : 0 < m / ((n : ℝ) + 2) := by positivity
    have hε_lt : m / ((n : ℝ) + 2) < m :=
      div_lt_self hm (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨?_, ?_⟩
    · simp only [mem_ofPred_eq, F, seq,
        complexDoubleBaseEval_ofReal hq₀ hq₁ b (s - m / ((n : ℝ) + 2)),
        complexDoubleBaseEval_ofReal hq₀ hq₁ a (s - m / ((n : ℝ) + 2)),
        sub_eq_zero, Complex.ofReal_inj]
      exact (hall (m / ((n : ℝ) + 2)) ⟨hε_pos, hε_lt⟩).symm
    · simp only [mem_singleton_iff, seq, Complex.ofReal_inj]
      linarith
  have hseq_tend : Tendsto seq atTop (𝓝 (s : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto s).comp ?_
    have h0 : Tendsto (fun n : ℕ ↦ m / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  have hclosure : (s : ℂ) ∈ closure ({z : ℂ | F z = 0} \ {(s : ℂ)}) :=
    mem_closure_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)
  have hF_zero : EqOn F 0 U :=
    hF_ana.eqOn_zero_of_preconnected_of_mem_closure hU_conn (by simpa [U] using hs) hclosure
  obtain ⟨T, hT_pos, hT⟩ := eventually_doubleBaseEval_rpow_lt hq₀ hq₁ ha0 hb0
  have hFT : F (T : ℂ) = 0 := hF_zero (by simpa [U] using hT_pos)
  rw [
    show F (T : ℂ) =
      (doubleBaseEval (q₀ ^ T) (q₁ ^ T) b : ℂ) - (doubleBaseEval (q₀ ^ T) (q₁ ^ T) a : ℂ) by
      simp [F, complexDoubleBaseEval_ofReal hq₀ hq₁ b T,
        complexDoubleBaseEval_ofReal hq₀ hq₁ a T],
    sub_eq_zero, Complex.ofReal_inj] at hFT
  exact (hT T le_rfl).ne' hFT

/-! ### Part 3: Attractor, Univoque Set, and Quasi-Greedy / Quasi-Lazy Expansions -/

/-- Predicate that a binary sequence `u : ℕ → Fin 2` is eventually `0`
($u \in \{0,1\}^* 0^\infty$). -/
def EventuallyZero (u : ℕ → Fin 2) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, u n = 0

theorem eventuallyZero_def (u : ℕ → Fin 2) :
    EventuallyZero u = ∃ N : ℕ, ∀ n ≥ N, u n = 0 := rfl

@[simp, grind =]
theorem eventuallyZero_iff {u : ℕ → Fin 2} :
    EventuallyZero u ↔ ∃ N : ℕ, ∀ n ≥ N, u n = 0 := Iff.rfl

/-- Positive witness: `0^\infty` satisfies `EventuallyZero`. -/
theorem eventuallyZero_const_zero : EventuallyZero (fun _ ↦ 0) :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- Negative witness: `1^\infty` does not satisfy `EventuallyZero`. -/
theorem not_eventuallyZero_const_one : ¬ EventuallyZero (fun _ ↦ 1) := by
  rintro ⟨N, hN⟩
  have h := hN N le_rfl
  simp at h

/-- Shift invariance of `EventuallyZero`. -/
@[grind =]
theorem eventuallyZero_shift_iff {k : ℕ} {u : ℕ → Fin 2} :
    EventuallyZero (shift k u) ↔ EventuallyZero u := by
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨k + N, fun n hn ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ hN (k + n) (by omega)⟩⟩
  have heq : u n = shift k u (n - k) := by simp [shift_apply, Nat.add_sub_of_le (by omega : k ≤ n)]
  rw [heq]
  exact hN (n - k) (by omega)

/-- Countability of `{u : ℕ → Fin 2 | EventuallyZero u}`. -/
theorem countable_eventuallyZero : {u : ℕ → Fin 2 | EventuallyZero u}.Countable := by
  refine Countable.mono (s₂ := range fun w : List (Fin 2) ↦ PiNat.prependWord w (fun _ ↦ 0))
    (fun u ⟨N, hN⟩ ↦ ⟨List.ofFn (fun i : Fin N ↦ u i), ?_⟩) (countable_range _)
  have htail : (fun k ↦ u ((List.ofFn (fun i : Fin N ↦ u i)).length + k)) = fun _ ↦ 0 := by
    ext1 k
    simp only [List.length_ofFn]
    exact hN (N + k) (Nat.le_add_right N k)
  have h := PiNat.prependWord_eq_self (w := List.ofFn (fun i : Fin N ↦ u i)) (y := u)
    fun i hi ↦ by simp
  rwa [htail] at h

/-- Predicate that a binary sequence `u : ℕ → Fin 2` is eventually `1`
($u \in \{0,1\}^* 1^\infty$). -/
def EventuallyOne (u : ℕ → Fin 2) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, u n = 1

theorem eventuallyOne_def (u : ℕ → Fin 2) :
    EventuallyOne u = ∃ N : ℕ, ∀ n ≥ N, u n = 1 := rfl

@[simp, grind =]
theorem eventuallyOne_iff {u : ℕ → Fin 2} :
    EventuallyOne u ↔ ∃ N : ℕ, ∀ n ≥ N, u n = 1 := Iff.rfl

/-- Positive witness: `1^\infty` satisfies `EventuallyOne`. -/
theorem eventuallyOne_const_one : EventuallyOne (fun _ ↦ 1) :=
  ⟨0, fun _ _ ↦ rfl⟩

/-- Negative witness: `0^\infty` does not satisfy `EventuallyOne`. -/
theorem not_eventuallyOne_const_zero : ¬ EventuallyOne (fun _ ↦ 0) := by
  rintro ⟨N, hN⟩
  have h := hN N le_rfl
  simp at h

theorem eventuallyZero_one_sub_iff {u : ℕ → Fin 2} :
    EventuallyZero (fun n ↦ 1 - u n) ↔ EventuallyOne u := by
  refine exists_congr fun N ↦ forall₂_congr fun n _ ↦ ?_
  have h01 : u n = 0 ∨ u n = 1 := by omega
  rcases h01 with h | h <;> simp [h]

theorem eventuallyOne_one_sub_iff {u : ℕ → Fin 2} :
    EventuallyOne (fun n ↦ 1 - u n) ↔ EventuallyZero u := by
  refine exists_congr fun N ↦ forall₂_congr fun n _ ↦ ?_
  have h01 : u n = 0 ∨ u n = 1 := by omega
  rcases h01 with h | h <;> simp [h]

/-- Countability of `{u : ℕ → Fin 2 | EventuallyOne u}`. -/
theorem countable_eventuallyOne : {u : ℕ → Fin 2 | EventuallyOne u}.Countable := by
  have heq : {u : ℕ → Fin 2 | EventuallyOne u} =
      (fun u : ℕ → Fin 2 ↦ fun n ↦ 1 - u n) '' {u | EventuallyZero u} := by
    ext u
    simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hu ↦ ⟨fun n ↦ 1 - u n, eventuallyZero_one_sub_iff.mpr hu, ?_⟩, ?_⟩
    · ext1 n; have h : u n = 0 ∨ u n = 1 := by omega
      rcases h with h | h <;> simp [h]
    · rintro ⟨v, hv, rfl⟩; exact eventuallyOne_one_sub_iff.mpr hv
  rw [heq]
  exact countable_eventuallyZero.image _

/-- The double-base attractor $I_{q_0, q_1} = \pi_{q_0, q_1}(\{0, 1\}^{\mathbb{N}})$. -/
noncomputable def doubleBaseSet (q₀ q₁ : ℝ) : Set ℝ :=
  range (doubleBaseEval q₀ q₁)

theorem doubleBaseSet_def (q₀ q₁ : ℝ) :
    doubleBaseSet q₀ q₁ = range (doubleBaseEval q₀ q₁) := rfl

@[simp, grind =]
theorem mem_doubleBaseSet_iff {q₀ q₁ y : ℝ} :
    y ∈ doubleBaseSet q₀ q₁ ↔ ∃ x : ℕ → Fin 2, doubleBaseEval q₀ q₁ x = y := Iff.rfl

/-- The real univoque set $\mathcal{U}_{q_0, q_1}$ of numbers with a unique
$(q_0, q_1)$-expansion. -/
def univoqueSet (q₀ q₁ : ℝ) : Set ℝ :=
  {y : ℝ | ∃! x : ℕ → Fin 2, doubleBaseEval q₀ q₁ x = y}

theorem univoqueSet_def (q₀ q₁ : ℝ) :
    univoqueSet q₀ q₁ = {y : ℝ | ∃! x : ℕ → Fin 2, doubleBaseEval q₀ q₁ x = y} := rfl

@[simp, grind =]
theorem mem_univoqueSet_iff {q₀ q₁ y : ℝ} :
    y ∈ univoqueSet q₀ q₁ ↔ ∃! x : ℕ → Fin 2, doubleBaseEval q₀ q₁ x = y := Iff.rfl

/-- The symbolic unique-expansion set
$U_{q_0, q_1} = \pi_{q_0, q_1}^{-1}(\mathcal{U}_{q_0, q_1})$. -/
def uniqueExpSeqs (q₀ q₁ : ℝ) : Set (ℕ → Fin 2) :=
  {x : ℕ → Fin 2 | ∀ y : ℕ → Fin 2, doubleBaseEval q₀ q₁ y = doubleBaseEval q₀ q₁ x → y = x}

theorem uniqueExpSeqs_def (q₀ q₁ : ℝ) :
    uniqueExpSeqs q₀ q₁ =
      {x : ℕ → Fin 2 | ∀ y : ℕ → Fin 2, doubleBaseEval q₀ q₁ y = doubleBaseEval q₀ q₁ x → y = x} :=
  rfl

@[simp, grind =]
theorem mem_uniqueExpSeqs_iff {q₀ q₁ : ℝ} {x : ℕ → Fin 2} :
    x ∈ uniqueExpSeqs q₀ q₁ ↔
      ∀ y : ℕ → Fin 2, doubleBaseEval q₀ q₁ y = doubleBaseEval q₀ q₁ x → y = x := Iff.rfl

/-- `univoqueSet q₀ q₁` is the image of `uniqueExpSeqs q₀ q₁` under `doubleBaseEval q₀ q₁`. -/
theorem image_doubleBaseEval_uniqueExpSeqs (q₀ q₁ : ℝ) :
    doubleBaseEval q₀ q₁ '' uniqueExpSeqs q₀ q₁ = univoqueSet q₀ q₁ := by
  ext y
  simp only [mem_image, mem_uniqueExpSeqs_iff, mem_univoqueSet_iff, ExistsUnique]
  exact ⟨fun ⟨x, huniq, hxy⟩ ↦ ⟨x, hxy, fun z hz ↦ huniq z (hz.trans hxy.symm)⟩,
    fun ⟨x, hxy, huniq⟩ ↦ ⟨x, fun z hz ↦ huniq z (hz.trans hxy), hxy⟩⟩

/-- `doubleBaseEval q₀ q₁` is injective on `uniqueExpSeqs q₀ q₁`. -/
theorem injOn_doubleBaseEval_uniqueExpSeqs (q₀ q₁ : ℝ) :
    InjOn (doubleBaseEval q₀ q₁) (uniqueExpSeqs q₀ q₁) :=
  fun _ _ _ hy h ↦ hy _ h

/-- `univoqueSet q₀ q₁ ⊆ [0, 1 / (q₁ - 1)]` for `1 < q₀` and `1 < q₁`. -/
theorem univoqueSet_subset_Icc {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    univoqueSet q₀ q₁ ⊆ Icc 0 (1 / (q₁ - 1)) := by
  rintro y ⟨x, rfl, _⟩
  exact ⟨doubleBaseEval_nonneg hq₀ hq₁ x, doubleBaseEval_le hq₀ hq₁ x⟩

/-- `0^\infty` always belongs to `uniqueExpSeqs q₀ q₁` for `1 < q₀, 1 < q₁`. -/
theorem const_zero_mem_uniqueExpSeqs {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    (fun _ ↦ 0) ∈ uniqueExpSeqs q₀ q₁ := by
  intro y hy
  rw [doubleBaseEval_const_zero] at hy
  exact (doubleBaseEval_eq_zero_iff hq₀ hq₁).mp hy

/-- `1^\infty` always belongs to `uniqueExpSeqs q₀ q₁` for `1 < q₀, 1 < q₁`. -/
theorem const_one_mem_uniqueExpSeqs {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    (fun _ ↦ 1) ∈ uniqueExpSeqs q₀ q₁ := by
  intro y hy
  rw [doubleBaseEval_const_one hq₁] at hy
  exact (doubleBaseEval_eq_max_iff hq₀ hq₁).mp hy

/-- `{0, 1 / (q₁ - 1)} ⊆ univoqueSet q₀ q₁` for `1 < q₀, 1 < q₁`. -/
theorem pair_subset_univoqueSet {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁) :
    ({0, 1 / (q₁ - 1)} : Set ℝ) ⊆ univoqueSet q₀ q₁ := by
  rw [← image_doubleBaseEval_uniqueExpSeqs]
  rintro y (rfl | rfl)
  · exact ⟨fun _ ↦ 0, const_zero_mem_uniqueExpSeqs hq₀ hq₁, doubleBaseEval_const_zero q₀ q₁⟩
  · exact ⟨fun _ ↦ 1, const_one_mem_uniqueExpSeqs hq₀ hq₁, doubleBaseEval_const_one hq₁⟩

/-- Forward shift invariance of `uniqueExpSeqs q₀ q₁` for `1 < q₀, 1 < q₁`. -/
theorem shift_mem_uniqueExpSeqs {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u : ℕ → Fin 2} (hu : u ∈ uniqueExpSeqs q₀ q₁) (n : ℕ) :
    shift n u ∈ uniqueExpSeqs q₀ q₁ := by
  intro v hv
  set w := List.ofFn (fun i : Fin n ↦ u i)
  have hu_eq : PiNat.prependWord w (shift n u) = u := by
    have h := PiNat.prependWord_eq_self (w := w) (y := u) fun i hi ↦ by simp [w]
    have hsh : (fun k ↦ u (w.length + k)) = shift n u := by ext1 k; simp [w]
    rwa [hsh] at h
  have heval : doubleBaseEval q₀ q₁ (PiNat.prependWord w v) = doubleBaseEval q₀ q₁ u := by
    rw [← hu_eq, doubleBaseEval_prependWord hq₀ hq₁, doubleBaseEval_prependWord hq₀ hq₁, hv]
  have hp : PiNat.prependWord w v = PiNat.prependWord w (shift n u) :=
    (hu _ heval).trans hu_eq.symm
  exact PiNat.prependWord_injective w hp

/-- Bit-complement symmetry of `uniqueExpSeqs` under swapping `(q₀, q₁)` and `(q₁, q₀)`. -/
theorem one_sub_mem_uniqueExpSeqs_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    {u : ℕ → Fin 2} :
    (fun n ↦ 1 - u n) ∈ uniqueExpSeqs q₁ q₀ ↔ u ∈ uniqueExpSeqs q₀ q₁ := by
  have hq₀_sub : (q₀ - 1) ≠ 0 := (sub_pos.mpr hq₀).ne'
  have hq₁_sub : (q₁ - 1) ≠ 0 := (sub_pos.mpr hq₁).ne'
  constructor
  · intro h v hv
    have hc : (fun n ↦ 1 - v n) = fun n ↦ 1 - u n := by
      refine h _ ?_
      rw [doubleBaseEval_sub_one hq₀ hq₁ v, doubleBaseEval_sub_one hq₀ hq₁ u, hv]
    ext n
    have hn := congrFun hc n
    omega
  · intro h v hv
    have h1 : doubleBaseEval q₁ q₀ (fun n ↦ 1 - (1 - v n)) = doubleBaseEval q₁ q₀ v := by
      congr 1; ext1 n; have h01 : v n = 0 ∨ v n = 1 := by omega
      rcases h01 with h0 | h0 <;> simp [h0]
    have hc : (fun n ↦ 1 - v n) = u := by
      refine h _ ?_
      have h2 := doubleBaseEval_sub_one hq₀ hq₁ (fun n ↦ 1 - v n)
      rw [h1, hv, doubleBaseEval_sub_one hq₀ hq₁ u] at h2
      field_simp at h2
      exact (mul_left_cancel₀ hq₁_sub (by linarith)).symm
    ext n
    have hn := congrFun hc n
    omega

/-- Expanding branch $T_i(x) = q_i x - i$ ($i \in \{0, 1\}$), inverse to $y \mapsto (i + y) / q_i$.
-/
def expandingBranch (q₀ q₁ : ℝ) (i : Fin 2) (x : ℝ) : ℝ :=
  baseVal q₀ q₁ i * x - (i.val : ℝ)

theorem expandingBranch_def (q₀ q₁ : ℝ) (i : Fin 2) (x : ℝ) :
    expandingBranch q₀ q₁ i x = baseVal q₀ q₁ i * x - (i.val : ℝ) := rfl

@[simp, grind =]
theorem expandingBranch_zero (q₀ q₁ x : ℝ) :
    expandingBranch q₀ q₁ 0 x = q₀ * x := by
  simp [expandingBranch_def]

@[simp, grind =]
theorem expandingBranch_one (q₀ q₁ x : ℝ) :
    expandingBranch q₀ q₁ 1 x = q₁ * x - 1 := by
  simp [expandingBranch_def]

/-- `expandingBranch q₀ q₁ (u 0)` sends `doubleBaseEval q₀ q₁ u` to
`doubleBaseEval q₀ q₁ (shift 1 u)`. -/
theorem doubleBaseEval_shift_one_eq_expandingBranch {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) (hq₁ : 1 < q₁)
    (u : ℕ → Fin 2) :
    doubleBaseEval q₀ q₁ (shift 1 u) =
      expandingBranch q₀ q₁ (u 0) (doubleBaseEval q₀ q₁ u) := by
  have hb : baseVal q₀ q₁ (u 0) ≠ 0 :=
    (baseVal_pos (zero_lt_one.trans hq₀) (zero_lt_one.trans hq₁) (u 0)).ne'
  rw [expandingBranch_def, doubleBaseEval_eq_step hq₀ hq₁ u]
  field_simp
  ring

/-- Equivalence `q₁ ≤ q₀ / (q₀ - 1) ↔ q₀ * q₁ ≤ q₀ + q₁` for `1 < q₀`. -/
theorem base_overlap_iff {q₀ q₁ : ℝ} (hq₀ : 1 < q₀) :
    q₁ ≤ q₀ / (q₀ - 1) ↔ q₀ * q₁ ≤ q₀ + q₁ := by
  rw [le_div_iff₀ (sub_pos.mpr hq₀)]
  constructor <;> intro h <;> linarith

theorem toLex_one_sub_lt_iff {u v : ℕ → Fin 2} :
    toLex (fun n ↦ 1 - u n) < toLex (fun n ↦ 1 - v n) ↔ toLex v < toLex u := by
  refine ⟨fun ⟨i, hj, hi⟩ ↦ ⟨i, fun j hji ↦ ?_, ?_⟩, fun ⟨i, hj, hi⟩ ↦ ⟨i, fun j hji ↦ ?_, ?_⟩⟩
  · have h := hj j hji; dsimp at h ⊢; omega
  · dsimp at hi ⊢; omega
  · have h := hj j hji; dsimp at h ⊢; omega
  · dsimp at hi ⊢; omega

theorem toLex_one_sub_le_iff {u v : ℕ → Fin 2} :
    toLex (fun n ↦ 1 - u n) ≤ toLex (fun n ↦ 1 - v n) ↔ toLex v ≤ toLex u := by
  have h1 : ((toLex (fun n ↦ 1 - u n) ≤ toLex (fun n ↦ 1 - v n)) ↔
      (toLex (fun n ↦ 1 - u n) < toLex (fun n ↦ 1 - v n) ∨
        toLex (fun n ↦ 1 - u n) = toLex (fun n ↦ 1 - v n))) := le_iff_lt_or_eq
  have h2 : (toLex v ≤ toLex u ↔ toLex v < toLex u ∨ toLex v = toLex u) := le_iff_lt_or_eq
  rw [h1, h2, toLex_one_sub_lt_iff, toLex_inj, toLex_inj]
  refine or_congr_right ⟨fun h ↦ funext fun n ↦ ?_, fun h ↦ funext fun n ↦ ?_⟩
  · have hn := congrFun h n; omega
  · have hn := congrFun h n; omega

end Papers.arxiv_2509_04227
