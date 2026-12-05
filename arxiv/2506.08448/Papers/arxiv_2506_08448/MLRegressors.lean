/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyakka Nakada, Shu Tanaka, "Systematic and
   Efficient Construction of Quadratic Unconstrained Binary Optimization Forms for High-order
   and Dense Interactions", arXiv:2506.08448, https://arxiv.org/abs/2506.08448, DOI:
   https://doi.org/10.7566/JPSJ.94.094801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08448.CalculusAndAppendices
public import Papers.arxiv_2506_08448.Discretization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications to Machine Learning Regressors and Cost Comparisons
(Section 4, Eqs. (16)–(19), Table 2)

Formalization of Section 4 of `arXiv:2506.08448` (`main.tex:352-446`): QUBO encodings, variable
and penalty counts, cost comparisons, and non-vacuity witnesses for Gaussian Mixture Models
(Section 4.1), Kernel Regressors (Section 4.2), and tri-layer ReLU Neural Networks (Section 4.3).

## Main definitions

- `Papers.arxiv_2506_08448.binarySqDist` and `Papers.arxiv_2506_08448.binarySqDistInt`:
  squared Euclidean (Hamming) distance on `{0, 1}^N`.
- `Papers.arxiv_2506_08448.gmmDensity` and `Papers.arxiv_2506_08448.gmmObj`: Gaussian
  Mixture Model objectives (Eqs. (16)–(17)).
- `Papers.arxiv_2506_08448.krObj` and `Papers.arxiv_2506_08448.krMixedQuboObj`: RBF Kernel
  Regressor objective (Eq. (18)) and mixed ReLU/discretization QUBO (Table 2).
- `Papers.arxiv_2506_08448.nnObj` and `Papers.arxiv_2506_08448.nnPosQuboObj`: tri-layer
  ReLU neural network objective (Eq. (19)) and QUBO reformulations.

## Main results

- `Papers.arxiv_2506_08448.binarySqDist_eq_affine` and
  `Papers.arxiv_2506_08448.binarySqDist_mem_lowDegree_one`: exact linearization
  `|x - μ|^2 = ∑ ((1 - 2 μ_i) x_i + μ_i)` (`main.tex:394`).
- `Papers.arxiv_2506_08448.gmm_discretization_exact`,
  `Papers.arxiv_2506_08448.card_gmm_discretization_aux`,
  `Papers.arxiv_2506_08448.gmm_reluExpansion_exact_iff`,
  `Papers.arxiv_2506_08448.gmm_reluExpansion_mem_lowDegree_two`, and
  `Papers.arxiv_2506_08448.card_gmm_reluExpansion_aux`: exact QUBO encodings for GMMs with
  `(N + 1) K` vs. `M K` auxiliary binary variables and `2 K` vs. `0` penalties.
- `Papers.arxiv_2506_08448.kr_discretization_exact`,
  `Papers.arxiv_2506_08448.kr_reluExpansion_exact_iff`,
  `Papers.arxiv_2506_08448.kr_reluExpansion_counts`,
  `Papers.arxiv_2506_08448.kr_mixed_exact_fixed`,
  `Papers.arxiv_2506_08448.kr_mixed_mem_lowDegree_two`, and
  `Papers.arxiv_2506_08448.card_kr_mixed_aux`: exact QUBO encodings and Table 2 variable /
  penalty counts for Kernel Regressors (including the exact `D + 1` bit count per negative term).
- `Papers.arxiv_2506_08448.nn_positive_exact_qubo`,
  `Papers.arxiv_2506_08448.nnPosQuboObj_mem_lowDegree_two`,
  `Papers.arxiv_2506_08448.nn_qubo_exact_on_grid`,
  `Papers.arxiv_2506_08448.nnQuboObj_mem_lowDegree_two`, and
  `Papers.arxiv_2506_08448.card_nn_qubo_aux`: exact zero-error positive-weight NN QUBO and
  general mixed-sign NN QUBO via Appendix B binarization.
- `Papers.arxiv_2506_08448.gmm_relu_fewer_aux_iff`,
  `Papers.arxiv_2506_08448.kr_half_neg_crossover_exact`, and
  `Papers.arxiv_2506_08448.kr_half_neg_threshold_counterexample`: Section 4.4 cost comparisons.
- `Papers.arxiv_2506_08448.witness_gmm_nonvacuous`,
  `Papers.arxiv_2506_08448.witness_kr_nonvacuous`, and
  `Papers.arxiv_2506_08448.witness_nn_nonvacuous`: concrete non-degenerate joint non-vacuity
  witnesses.
-/

public section

namespace Papers.arxiv_2506_08448

open Cslib.BitString

/-! ### Binary squared Euclidean distance = affine Hamming distance (`main.tex:390,394`) -/

/-- Squared Euclidean distance `|x - μ|^2 = ∑_{i=1}^N (x_i - μ_i)^2` on `{0, 1}^N`. -/
def binarySqDist {N : ℕ} (x μ : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, (bitVal ℝ (x i) - bitVal ℝ (μ i)) ^ 2

/-- Integer Hamming distance `|x - μ|^2 ∈ {0, 1, ..., N}` on `{0, 1}^N`. -/
def binarySqDistInt {N : ℕ} (x μ : Fin N → Bool) : ℤ :=
  ∑ i : Fin N, if x i = μ i then 0 else 1

/-- Exact linearization of squared Euclidean distance on `{0, 1}^N` (Section 4.1,
`main.tex:394`): `|x - μ|^2 = ∑_i ((1 - 2 μ_i) x_i + μ_i)`. -/
theorem binarySqDist_eq_affine {N : ℕ} (x μ : Fin N → Bool) :
    binarySqDist x μ =
      ∑ i : Fin N, ((1 - 2 * bitVal ℝ (μ i)) * bitVal ℝ (x i) + bitVal ℝ (μ i)) := by
  unfold binarySqDist
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases μ i <;> norm_num [bitVal]

/-- Ising-sign form of `binarySqDist`: `|x - μ|^2 = ∑_i (signVal(μ_i) x_i + μ_i)`. -/
theorem binarySqDist_eq_signVal_affine {N : ℕ} (x μ : Fin N → Bool) :
    binarySqDist x μ = ∑ i : Fin N, (signVal (μ i) * bitVal ℝ (x i) + bitVal ℝ (μ i)) := by
  rw [binarySqDist_eq_affine]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signVal_eq_one_sub_two_mul_bitVal]

/-- `binarySqDist x μ` equals the cast integer Hamming distance `binarySqDistInt x μ`. -/
theorem binarySqDist_eq_int {N : ℕ} (x μ : Fin N → Bool) :
    binarySqDist x μ = (binarySqDistInt x μ : ℝ) := by
  unfold binarySqDist binarySqDistInt
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases μ i <;> norm_num [bitVal]

/-- `binarySqDist · μ` is an affine (`lowDegree 1`) function on `{0, 1}^N` (`main.tex:394`). -/
theorem binarySqDist_mem_lowDegree_one {N : ℕ} (μ : Fin N → Bool) :
    (fun x : Fin N → Bool ↦ binarySqDist x μ) ∈ lowDegree ℝ (Fin N) 1 := by
  have heq : (fun x : Fin N → Bool ↦ binarySqDist x μ) =
      fun x : Fin N → Bool ↦
        ∑ i : Fin N, (1 - 2 * bitVal ℝ (μ i)) * bitVal ℝ (x i) +
          ∑ i : Fin N, bitVal ℝ (μ i) := by
    ext x
    rw [binarySqDist_eq_affine, Finset.sum_add_distrib]
  rw [heq]
  exact affine_mem_lowDegree_one (fun i ↦ 1 - 2 * bitVal ℝ (μ i)) (∑ i : Fin N, bitVal ℝ (μ i))

/-- Cast integer Hamming distance `x ↦ (binarySqDistInt x μ : ℝ)` lies in `lowDegree 1`. -/
theorem binarySqDistInt_mem_lowDegree_one {N : ℕ} (μ : Fin N → Bool) :
    (fun x : Fin N → Bool ↦ (binarySqDistInt x μ : ℝ)) ∈ lowDegree ℝ (Fin N) 1 := by
  have heq : (fun x : Fin N → Bool ↦ (binarySqDistInt x μ : ℝ)) =
      fun x : Fin N → Bool ↦ binarySqDist x μ := by
    ext x
    exact (binarySqDist_eq_int x μ).symm
  rw [heq]
  exact binarySqDist_mem_lowDegree_one μ

/-- Range of the integer Hamming distance: `0 ≤ binarySqDistInt x μ ≤ N` (`main.tex:390,504`). -/
theorem binarySqDistInt_bounds {N : ℕ} (x μ : Fin N → Bool) :
    0 ≤ binarySqDistInt x μ ∧ binarySqDistInt x μ ≤ (N : ℤ) := by
  unfold binarySqDistInt
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  · calc ∑ i : Fin N, (if x i = μ i then (0 : ℤ) else 1)
        ≤ ∑ _i : Fin N, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
      _ = (N : ℤ) := by simp

/-- Discrete level set of `q_k(x) = |x - μ|^2 / (2 σ^2)`: takes values in the `N + 1` levels
`l / (2 σ^2)` for `l ∈ Fin (N + 1)` (`main.tex:390`). -/
theorem exists_level_binarySqDist {N : ℕ} (σ : ℝ) (x μ : Fin N → Bool) :
    ∃ l : Fin (N + 1), binarySqDist x μ / (2 * σ ^ 2) = (l.1 : ℝ) / (2 * σ ^ 2) := by
  obtain ⟨h0, hN⟩ := binarySqDistInt_bounds x μ
  let m : ℕ := (binarySqDistInt x μ).toNat
  have hm_cast : (m : ℤ) = binarySqDistInt x μ := Int.toNat_of_nonneg h0
  have hm_lt : m < N + 1 := by
    have : (m : ℤ) ≤ (N : ℤ) := hm_cast ▸ hN
    omega
  refine ⟨⟨m, hm_lt⟩, ?_⟩
  rw [binarySqDist_eq_int, ← hm_cast, Int.cast_natCast]

/-! ### Section 4.1: Gaussian Mixture Model (Eqs. (16)–(17), `main.tex:375-396`) -/

/-- Gaussian Mixture Model density on `{0, 1}^N` from Eq. (16) (`main.tex:378-381`):
`F_GMM(x) = ∑_{k=1}^K p_k (π / σ_k^2)^(-N/2) exp(-|x - μ_k|^2 / (2 σ_k^2))`. -/
noncomputable def gmmDensity {N K : ℕ} (p σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool)
    (x : Fin N → Bool) : ℝ :=
  ∑ k : Fin K, p k * (Real.pi / σ k ^ 2) ^ (-(N : ℝ) / 2) *
    Real.exp (-binarySqDist x (μ k) / (2 * σ k ^ 2))

/-- Generalized Gaussian Mixture Model objective from Eq. (17) (`main.tex:385-388`):
`F_GMM(x) = ∑_{k=1}^K c_k exp(-|x - μ_k|^2 / (2 σ_k^2))`. -/
noncomputable def gmmObj {N K : ℕ} (c σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool)
    (x : Fin N → Bool) : ℝ :=
  ∑ k : Fin K, c k * Real.exp (-binarySqDist x (μ k) / (2 * σ k ^ 2))

/-- Eq. (16) is a positive-coefficient instance of Eq. (17) (`main.tex:384-389`). -/
theorem gmmDensity_eq_gmmObj {N K : ℕ} (p σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool) :
    gmmDensity p σ μ =
      gmmObj (fun k ↦ p k * (Real.pi / σ k ^ 2) ^ (-(N : ℝ) / 2)) σ μ := by rfl

/-- Positivity of the effective GMM weights `c_k = p_k (π / σ_k^2)^(-N/2)` when `p_k > 0` and
`σ_k > 0` (`main.tex:383-389`). -/
theorem gmm_effective_coeff_pos {N : ℕ} {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ) :
    0 < p * (Real.pi / σ ^ 2) ^ (-(N : ℝ) / 2) := by
  have hbase : 0 < Real.pi / σ ^ 2 := div_pos Real.pi_pos (sq_pos_of_pos hσ)
  exact mul_pos hp (Real.rpow_pos_of_pos hbase _)

/-- GMM expressed as an instance of the general target objective Eq. (1) with `f(q) = exp(-q)`
and `q_k(x) = |x - μ_k|^2 / (2 σ_k^2)`. -/
theorem gmmObj_eq_targetObjective {N K : ℕ} (c σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool)
    (x : Fin N → Bool) :
    gmmObj c σ μ x =
      targetObjective c (fun q ↦ Real.exp (-q))
        (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) x := by
  unfold gmmObj
  rw [targetObjective_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_div]

/-- Discrete level table `d_{k,l} = l / (2 σ_k^2)` (`l = 0, ..., N`) for GMM discretization
(`main.tex:390`). -/
noncomputable def gmmLevels {N K : ℕ} (σ : Fin K → ℝ) (k : Fin K) (l : Fin (N + 1)) : ℝ :=
  (l.1 : ℝ) / (2 * σ k ^ 2)

/-- Exactness of the discretization method for GMMs (`main.tex:390`): maximizing Eq. (5) over
`(x, s)` with `L = N + 1` levels equals maximizing `gmmObj`. -/
theorem gmm_discretization_exact {N K : ℕ} (c σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool)
    {lam lam' : Fin K → ℝ}
    (hlam0 : ∀ k : Fin K, 0 ≤ lam k)
    (hlam : ∀ k : Fin K, ∀ l₀ l : Fin (N + 1), gmmLevels σ k l ≠ gmmLevels σ k l₀ →
      c k * Real.exp (-gmmLevels σ k l) - c k * Real.exp (-gmmLevels σ k l₀) ≤
        lam k * (gmmLevels σ k l - gmmLevels σ k l₀) ^ 2)
    (hlam' : ∀ k : Fin K, ∀ l₀ : Fin (N + 1),
      (∑ l : Fin (N + 1), max (c k * Real.exp (-gmmLevels σ k l)) 0) -
        c k * Real.exp (-gmmLevels σ k l₀) ≤ lam' k)
    (v : ℝ) :
    IsGreatest (Set.range (gmmObj c σ μ)) v ↔
      IsGreatest
        (Set.range fun p : (Fin N → Bool) × (Fin K → Fin (N + 1) → Bool) ↦
          multiDiscretizationObj c (fun q ↦ Real.exp (-q)) (gmmLevels σ)
            (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) lam lam' p.1 p.2) v := by
  have heq : gmmObj c σ μ = targetObjective c (fun q ↦ Real.exp (-q))
      (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) := by
    ext x; exact gmmObj_eq_targetObjective c σ μ x
  rw [heq]
  exact isGreatest_multiDiscretizationObj_iff c (fun q ↦ Real.exp (-q)) (gmmLevels σ)
    (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2))
    (fun x k ↦ exists_level_binarySqDist (σ k) x (μ k)) hlam0 hlam hlam' v

/-- Discretized GMM objective is a genuine QUBO (`lowDegree 2`) with `(N + 1) * K` auxiliary
binary variables (`main.tex:390`, Table 2). -/
theorem gmm_discretization_mem_lowDegree_two {N K : ℕ}
    (c σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool) (lam lam' : Fin K → ℝ) :
    (fun p : (Fin N ⊕ (Fin K × Fin (N + 1))) → Bool ↦
      multiDiscretizationObj c (fun q ↦ Real.exp (-q)) (gmmLevels σ)
        (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) lam lam'
        (p ∘ Sum.inl) (fun k l ↦ p (Sum.inr (k, l)))) ∈
      lowDegree ℝ (Fin N ⊕ (Fin K × Fin (N + 1))) 2 := by
  refine multiDiscretizationObj_mem_lowDegree_two c (fun q ↦ Real.exp (-q)) (gmmLevels σ)
    (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) lam lam' fun k ↦ ?_
  have heq : (fun y : Fin N → Bool ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) =
      (1 / (2 * σ k ^ 2)) • (fun y : Fin N → Bool ↦ binarySqDist y (μ k)) := by
    ext y
    simp [div_eq_inv_mul]
  rw [heq]
  exact (lowDegree ℝ (Fin N) 1).smul_mem _ (binarySqDist_mem_lowDegree_one (μ k))

/-- Auxiliary binary variable count for GMM discretization is `(N + 1) * K` (`main.tex:390`,
Table 2). -/
theorem card_gmm_discretization_aux (N K : ℕ) :
    Fintype.card (Fin K × Fin (N + 1)) = (N + 1) * K := by
  simp [mul_comm]

/-- Penalty-free ReLU-expansion QUBO objective for GMMs (`main.tex:392-395`):
uses `M * K` binary dual variables `t_{k,m}` and `0` penalty terms when `c_k (a_m - a_{m-1}) ≥ 0`.
-/
noncomputable def gmmReluQuboObj {N K M : ℕ} (hM : 0 < M)
    (c σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool)
    (a : Fin M → ℝ) (α : Fin (M + 1) → ℝ)
    (x : Fin N → Bool) (t : Fin K → Fin M → Bool) : ℝ :=
  ∑ k : Fin K, c k * a ⟨0, hM⟩ * (binarySqDist x (μ k) / (2 * σ k ^ 2)) +
    ∑ p : Fin K × Fin M,
      reluCoeff c a p.1 p.2 * bitVal ℝ (t p.1 p.2) *
        (binarySqDist x (μ p.1) / (2 * σ p.1 ^ 2) - α p.2.succ)

/-- Exactness of the penalty-free ReLU-expansion QUBO for GMMs (`main.tex:392-395`):
whenever `c_k ≥ 0` and `a_m - a_{m-1} ≥ 0`, maximizing `gmmReluQuboObj` over
`t : Fin K → Fin M → Bool` equals `reluApproxTarget x - ∑ k, c_k b_0` with zero penalties. -/
theorem gmm_reluExpansion_exact_fixed {N K M : ℕ} (hM : 0 < M)
    (c σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool)
    (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (hc : ∀ k : Fin K, 0 ≤ c k)
    (ha : ∀ m : Fin M, 0 ≤ extSlope a m.succ - extSlope a m.castSucc)
    (x : Fin N → Bool) :
    IsGreatest (Set.range (gmmReluQuboObj hM c σ μ a α x))
      (reluApproxTarget hM c a b₀ α
        (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) x - ∑ k : Fin K, c k * b₀) := by
  rw [reluApproxTarget_eq_sum_relu]
  constructor
  · let tStar : Fin K → Fin M → Bool :=
      fun k m ↦ decide (0 ≤ binarySqDist x (μ k) / (2 * σ k ^ 2) - α m.succ)
    refine ⟨tStar, ?_⟩
    unfold gmmReluQuboObj
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [tStar]
    by_cases hq : 0 ≤ binarySqDist x (μ p.1) / (2 * σ p.1 ^ 2) - α p.2.succ
    · simp [hq, bitVal, relu_of_nonneg hq]
    · simp [hq, bitVal, relu_of_nonpos (le_of_not_ge hq)]
  · rintro _ ⟨t, rfl⟩
    unfold gmmReluQuboObj
    refine add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ ?_)
    have hcoeff : 0 ≤ reluCoeff c a p.1 p.2 := by
      rw [reluCoeff_eq]
      exact mul_nonneg (hc p.1) (ha p.2)
    have hle : bitVal ℝ (t p.1 p.2) * (binarySqDist x (μ p.1) / (2 * σ p.1 ^ 2) - α p.2.succ) ≤
        relu (binarySqDist x (μ p.1) / (2 * σ p.1 ^ 2) - α p.2.succ) :=
      (isGreatest_bool_mul_relu _).2 ⟨t p.1 p.2, rfl⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle hcoeff

/-- Global maximization equivalence for the penalty-free GMM ReLU-expansion QUBO. -/
theorem gmm_reluExpansion_exact_iff {N K M : ℕ} (hM : 0 < M)
    (c σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool)
    (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (hc : ∀ k : Fin K, 0 ≤ c k)
    (ha : ∀ m : Fin M, 0 ≤ extSlope a m.succ - extSlope a m.castSucc) (v : ℝ) :
    IsGreatest
      (Set.range fun x : Fin N → Bool ↦
        reluApproxTarget hM c a b₀ α
          (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) x - ∑ k : Fin K, c k * b₀) v ↔
    IsGreatest
      (Set.range fun p : (Fin N → Bool) × (Fin K → Fin M → Bool) ↦
        gmmReluQuboObj hM c σ μ a α p.1 p.2) v := by
  have hinner := fun x ↦ gmm_reluExpansion_exact_fixed hM c σ μ a b₀ α hc ha x
  constructor
  · rintro ⟨⟨x₀, rfl⟩, hupper⟩
    obtain ⟨t₀, ht₀⟩ := (hinner x₀).1
    refine ⟨⟨(x₀, t₀), ht₀⟩, ?_⟩
    rintro _ ⟨⟨x, t⟩, rfl⟩
    exact ((hinner x).2 ⟨t, rfl⟩).trans (hupper ⟨x, rfl⟩)
  · rintro ⟨⟨⟨x₀, t₀⟩, rfl⟩, hupper⟩
    have hle := (hinner x₀).2 ⟨t₀, rfl⟩
    obtain ⟨t₁, ht₁⟩ := (hinner x₀).1
    have hge :
        reluApproxTarget hM c a b₀ α
          (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) x₀ - ∑ k : Fin K, c k * b₀ ≤
        gmmReluQuboObj hM c σ μ a α x₀ t₀ := by
      rw [← ht₁]
      exact hupper ⟨(x₀, t₁), rfl⟩
    refine ⟨⟨x₀, le_antisymm hge hle⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    obtain ⟨t, ht⟩ := (hinner x).1
    rw [← ht]
    exact hupper ⟨(x, t), rfl⟩

/-- Penalty-free GMM ReLU-expansion objective is a genuine QUBO (`lowDegree 2`) with `M * K`
auxiliary binary variables (`main.tex:394-395`, Table 2). -/
theorem gmm_reluExpansion_mem_lowDegree_two {N K M : ℕ} (hM : 0 < M)
    (c σ : Fin K → ℝ) (μ : Fin K → Fin N → Bool)
    (a : Fin M → ℝ) (α : Fin (M + 1) → ℝ) :
    (fun s : (Fin N ⊕ (Fin K × Fin M)) → Bool ↦
      gmmReluQuboObj hM c σ μ a α (fun i ↦ s (Sum.inl i)) (fun k m ↦ s (Sum.inr (k, m)))) ∈
      lowDegree ℝ (Fin N ⊕ (Fin K × Fin M)) 2 := by
  let V := Fin N ⊕ (Fin K × Fin M)
  have hqPull : ∀ k : Fin K,
      (fun s : V → Bool ↦ binarySqDist (fun i ↦ s (Sum.inl i)) (μ k) / (2 * σ k ^ 2)) ∈
      lowDegree ℝ V 1 := by
    intro k
    have haff : (fun y : Fin N → Bool ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) ∈
        lowDegree ℝ (Fin N) 1 := by
      have heq : (fun y : Fin N → Bool ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) =
          (1 / (2 * σ k ^ 2)) • (fun y : Fin N → Bool ↦ binarySqDist y (μ k)) := by
        ext y; simp [div_eq_inv_mul]
      rw [heq]
      exact (lowDegree ℝ (Fin N) 1).smul_mem _ (binarySqDist_mem_lowDegree_one (μ k))
    exact comp_reindex_mem_lowDegree haff Sum.inl
  have hpart1 : (fun s : V → Bool ↦
      ∑ k : Fin K,
        c k * a ⟨0, hM⟩ * (binarySqDist (fun i ↦ s (Sum.inl i)) (μ k) / (2 * σ k ^ 2))) ∈
      lowDegree ℝ V 2 := by
    refine lowDegree_mono (by decide : 1 ≤ 2) ?_
    refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin K)) _ fun k _ ↦ ?_
    exact (lowDegree ℝ V 1).smul_mem (c k * a ⟨0, hM⟩) (hqPull k)
  have hpart2 : (fun s : V → Bool ↦
      ∑ p : Fin K × Fin M,
        reluCoeff c a p.1 p.2 * bitVal ℝ (s (Sum.inr p)) *
          (binarySqDist (fun i ↦ s (Sum.inl i)) (μ p.1) / (2 * σ p.1 ^ 2) - α p.2.succ)) ∈
      lowDegree ℝ V 2 := by
    refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin K × Fin M)) _ fun p _ ↦ ?_
    have hdiff : (fun s : V → Bool ↦
        binarySqDist (fun i ↦ s (Sum.inl i)) (μ p.1) / (2 * σ p.1 ^ 2) - α p.2.succ) ∈
        lowDegree ℝ V 1 :=
      (lowDegree ℝ V 1).sub_mem (hqPull p.1) (const_mem_lowDegree (R := ℝ) 1 (α p.2.succ))
    have ht : (fun s : V → Bool ↦ bitVal ℝ (s (Sum.inr p))) ∈ lowDegree ℝ V 1 :=
      bitVal_mem_lowDegree (R := ℝ) (Sum.inr p)
    have hsmul := (lowDegree ℝ V 2).smul_mem (reluCoeff c a p.1 p.2)
      (mul_mem_lowDegree_two ht hdiff)
    have heq : (fun s : V → Bool ↦
        reluCoeff c a p.1 p.2 * bitVal ℝ (s (Sum.inr p)) *
          (binarySqDist (fun i ↦ s (Sum.inl i)) (μ p.1) / (2 * σ p.1 ^ 2) - α p.2.succ)) =
        reluCoeff c a p.1 p.2 •
          (fun s : V → Bool ↦ bitVal ℝ (s (Sum.inr p)) *
            (binarySqDist (fun i ↦ s (Sum.inl i)) (μ p.1) / (2 * σ p.1 ^ 2) - α p.2.succ)) := by
      ext s; simp [mul_assoc]
    rw [heq]
    exact hsmul
  exact (lowDegree ℝ V 2).add_mem hpart1 hpart2

/-- Auxiliary binary variable count for GMM ReLU-expansion is `M * K` (`main.tex:395`, Table 2). -/
theorem card_gmm_reluExpansion_aux (K M : ℕ) :
    Fintype.card (Fin K × Fin M) = M * K := by
  simp [mul_comm]

/-! ### Section 4.2: RBF Kernel Regressor (Eq. (18), `main.tex:397-416`, Table 2) -/

/-- RBF Kernel Regressor objective from Eq. (18) (`main.tex:400-403`):
`F_KR(x) = ∑_{k=1}^{K'} c_k exp(-|x - x_k|^2 / (2 σ^2))`. -/
noncomputable def krObj {N K' : ℕ} (c : Fin K' → ℝ) (σ : ℝ) (xData : Fin K' → Fin N → Bool)
    (x : Fin N → Bool) : ℝ :=
  gmmObj c (fun _ ↦ σ) xData x

/-- Exactness of one-hot discretization for RBF Kernel Regressors (`main.tex:406`, Table 2),
using `(N + 1) * K'` auxiliary binary variables and `2 * K'` penalty terms. -/
theorem kr_discretization_exact {N K' : ℕ} (c : Fin K' → ℝ) (σ : ℝ)
    (xData : Fin K' → Fin N → Bool) {lam lam' : Fin K' → ℝ}
    (hlam0 : ∀ k : Fin K', 0 ≤ lam k)
    (hlam : ∀ k : Fin K', ∀ l₀ l : Fin (N + 1),
      (l.1 : ℝ) / (2 * σ ^ 2) ≠ (l₀.1 : ℝ) / (2 * σ ^ 2) →
      c k * Real.exp (-((l.1 : ℝ) / (2 * σ ^ 2))) -
        c k * Real.exp (-((l₀.1 : ℝ) / (2 * σ ^ 2))) ≤
        lam k * ((l.1 : ℝ) / (2 * σ ^ 2) - (l₀.1 : ℝ) / (2 * σ ^ 2)) ^ 2)
    (hlam' : ∀ k : Fin K', ∀ l₀ : Fin (N + 1),
      (∑ l : Fin (N + 1), max (c k * Real.exp (-((l.1 : ℝ) / (2 * σ ^ 2)))) 0) -
        c k * Real.exp (-((l₀.1 : ℝ) / (2 * σ ^ 2))) ≤ lam' k)
    (v : ℝ) :
    IsGreatest (Set.range (krObj c σ xData)) v ↔
      IsGreatest
        (Set.range fun p : (Fin N → Bool) × (Fin K' → Fin (N + 1) → Bool) ↦
          multiDiscretizationObj c (fun q ↦ Real.exp (-q)) (gmmLevels (fun _ ↦ σ))
            (fun k y ↦ binarySqDist y (xData k) / (2 * σ ^ 2)) lam lam' p.1 p.2) v :=
  gmm_discretization_exact c (fun _ ↦ σ) xData hlam0 hlam hlam' v

/-- Discretized RBF Kernel Regressor objective is a genuine QUBO (`lowDegree 2`) with
`(N + 1) * K'` auxiliary binary variables (`main.tex:406`, Table 2). -/
theorem kr_discretization_mem_lowDegree_two {N K' : ℕ} (c : Fin K' → ℝ) (σ : ℝ)
    (xData : Fin K' → Fin N → Bool) (lam lam' : Fin K' → ℝ) :
    (fun p : (Fin N ⊕ (Fin K' × Fin (N + 1))) → Bool ↦
      multiDiscretizationObj c (fun q ↦ Real.exp (-q)) (gmmLevels (fun _ ↦ σ))
        (fun k y ↦ binarySqDist y (xData k) / (2 * σ ^ 2)) lam lam'
        (p ∘ Sum.inl) (fun k l ↦ p (Sum.inr (k, l)))) ∈
      lowDegree ℝ (Fin N ⊕ (Fin K' × Fin (N + 1))) 2 :=
  gmm_discretization_mem_lowDegree_two c (fun _ ↦ σ) xData lam lam'

/-- Exact global equivalence of the ReLU-expansion QUBO for an RBF Kernel Regressor
(`main.tex:408-412`), instantiating Eq. (14) with `A = 1 / (2 σ^2)`, integer Hamming distance
`binarySqDistInt`, and bit width `D = Nat.clog 2 N` from Appendix C. -/
theorem kr_reluExpansion_exact_iff {N K' M : ℕ} (hM : 0 < M)
    (c : Fin K' → ℝ) {σ : ℝ} (hσ : 0 < σ) (xData : Fin K' → Fin N → Bool)
    (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (lam : Fin K' → Fin M → ℝ)
    (hαRange : ∀ m : Fin M, 0 < 2 * σ ^ 2 * α m.succ ∧ 2 * σ ^ 2 * α m.succ < (N : ℝ))
    (hlam : ∀ x : Fin N → Bool, ∀ k : Fin K', ∀ m : Fin M, reluCoeff c a k m ≤ 0 →
      |reluCoeff c a k m * (binarySqDist x (xData k) / (2 * σ ^ 2) - α m.succ)| ≤ lam k m)
    (v : ℝ) :
    IsGreatest
      (Set.range fun x : Fin N → Bool ↦
        reluApproxTarget hM c a b₀ α
          (fun k y ↦ binarySqDist y (xData k) / (2 * σ ^ 2)) x - ∑ k : Fin K', c k * b₀) v ↔
    IsGreatest
      (Set.range fun p :
        (Fin N → Bool) ×
        ({ p : Fin K' × Fin M // 0 < reluCoeff c a p.1 p.2 } → Bool) ×
        ({ p : Fin K' × Fin M // reluCoeff c a p.1 p.2 ≤ 0 } → Fin (Nat.clog 2 N + 1) → Bool) ↦
        reluQuboObjScaled hM c a α (fun _ ↦ 1 / (2 * σ ^ 2))
          (fun k y ↦ binarySqDistInt y (xData k)) lam p.1 p.2.1 p.2.2) v := by
  have hA : ∀ _k : Fin K', (0 : ℝ) < 1 / (2 * σ ^ 2) := fun _ ↦ by positivity
  have hqEq : (fun k (y : Fin N → Bool) ↦ (1 / (2 * σ ^ 2)) * (binarySqDistInt y (xData k) : ℝ)) =
      fun k y ↦ binarySqDist y (xData k) / (2 * σ ^ 2) := by
    ext k y
    rw [binarySqDist_eq_int, one_div_mul_eq_div]
  rw [← hqEq]
  refine isGreatest_reluQuboObjScaled_iff hM c a b₀ α (fun _ ↦ 1 / (2 * σ ^ 2))
    (fun k y ↦ binarySqDistInt y (xData k)) lam hA ?_ ?_ v
  · intro x k m _
    have hdiv : α m.succ / (1 / (2 * σ ^ 2)) = 2 * σ ^ 2 * α m.succ := by
      field_simp [hσ.ne']
    rw [hdiv]
    obtain ⟨h0, hN⟩ := kr_clog_covers (hαRange m).1 (hαRange m).2
    obtain ⟨hb0, hbN⟩ := binarySqDistInt_bounds x (xData k)
    exact ⟨by linarith, by linarith⟩
  · intro x k m hneg
    have hrew : (1 / (2 * σ ^ 2)) * (binarySqDistInt x (xData k) : ℝ) =
        binarySqDist x (xData k) / (2 * σ ^ 2) := by
      rw [binarySqDist_eq_int, one_div_mul_eq_div]
    rw [hrew]
    exact hlam x k m hneg

/-- The ReLU-expansion KR objective is a genuine QUBO (`lowDegree 2`) on the combined variables
`(x, t, z)` (`main.tex:408-412`). -/
theorem kr_reluExpansion_mem_lowDegree_two {N K' M D : ℕ} (hM : 0 < M)
    (c : Fin K' → ℝ) (σ : ℝ) (xData : Fin K' → Fin N → Bool)
    (a : Fin M → ℝ) (α : Fin (M + 1) → ℝ) (lam : Fin K' → Fin M → ℝ) :
    let Δp := { p : Fin K' × Fin M // 0 < reluCoeff c a p.1 p.2 }
    let Δn := { p : Fin K' × Fin M // reluCoeff c a p.1 p.2 ≤ 0 }
    (fun s : (Fin N ⊕ Δp ⊕ (Δn × Fin (D + 1))) → Bool ↦
      reluQuboObjScaled hM c a α (fun _ ↦ 1 / (2 * σ ^ 2))
        (fun k y ↦ binarySqDistInt y (xData k)) lam
        (fun i ↦ s (Sum.inl i))
        (fun p ↦ s (Sum.inr (Sum.inl p)))
        (fun p j ↦ s (Sum.inr (Sum.inr (p, j))))) ∈
      lowDegree ℝ (Fin N ⊕ Δp ⊕ (Δn × Fin (D + 1))) 2 :=
  reluQuboObjScaled_mem_lowDegree_two hM c a α (fun _ ↦ 1 / (2 * σ ^ 2))
    (fun k y ↦ binarySqDistInt y (xData k)) lam fun k ↦ binarySqDistInt_mem_lowDegree_one (xData k)

/-- Exact auxiliary variable and penalty counts for the KR ReLU-expansion method when every slope
jump `a_m - a_{m-1} > 0` (`main.tex:409-411`, Table 2, reflecting the exact `D + 1` binary
variables `j = 0, ..., D` per negative term in Eq. (11)). -/
theorem kr_reluExpansion_counts {K' M D : ℕ}
    (c : Fin K' → ℝ) (a : Fin M → ℝ)
    (ha : ∀ m : Fin M, 0 < extSlope a m.succ - extSlope a m.castSucc) :
    let Kp := Fintype.card { k : Fin K' // 0 < c k }
    let Kn := Fintype.card { k : Fin K' // c k ≤ 0 }
    let Δp := { p : Fin K' × Fin M // 0 < reluCoeff c a p.1 p.2 }
    let Δn := { p : Fin K' × Fin M // reluCoeff c a p.1 p.2 ≤ 0 }
    Kp + Kn = K' ∧
      Fintype.card Δp = M * Kp ∧
      Fintype.card Δn = M * Kn ∧
      Fintype.card (Δp ⊕ (Δn × Fin (D + 1))) = M * Kp + M * Kn * (D + 1) := by
  intro Kp Kn Δp Δn
  have hsumK : Kp + Kn = K' := by
    have heq : Fintype.card ({ k : Fin K' // 0 < c k } ⊕ { k : Fin K' // c k ≤ 0 }) = K' := by
      have e : ({ k : Fin K' // 0 < c k } ⊕ { k : Fin K' // c k ≤ 0 }) ≃ Fin K' :=
        { toFun := fun s ↦ s.elim Subtype.val Subtype.val
          invFun := fun k ↦ if h : 0 < c k then Sum.inl ⟨k, h⟩ else Sum.inr ⟨k, le_of_not_gt h⟩
          left_inv := fun s ↦ by
            cases s with
            | inl x => simp [x.2]
            | inr x =>
              have hnot : ¬ (0 < c x.1) := not_lt.mpr x.2
              simp [hnot]
          right_inv := fun k ↦ by by_cases h : 0 < c k <;> simp [h] }
      simpa using Fintype.card_congr e
    simpa [Fintype.card_sum, Kp, Kn] using heq
  have hpos_iff : ∀ k : Fin K', ∀ m : Fin M, 0 < reluCoeff c a k m ↔ 0 < c k := by
    intro k m
    rw [reluCoeff_eq]
    exact mul_pos_iff_of_pos_right (ha m)
  have hneg_iff : ∀ k : Fin K', ∀ m : Fin M, reluCoeff c a k m ≤ 0 ↔ c k ≤ 0 := by
    intro k m
    rw [← not_lt, ← not_lt]
    exact not_congr (hpos_iff k m)
  have hcardP : Fintype.card Δp = M * Kp := by
    have e : Δp ≃ ({ k : Fin K' // 0 < c k } × Fin M) :=
      { toFun := fun p ↦ (⟨p.1.1, (hpos_iff p.1.1 p.1.2).mp p.2⟩, p.1.2)
        invFun := fun p ↦ ⟨(p.1.1, p.2), (hpos_iff p.1.1 p.2).mpr p.1.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hcardN : Fintype.card Δn = M * Kn := by
    have e : Δn ≃ ({ k : Fin K' // c k ≤ 0 } × Fin M) :=
      { toFun := fun p ↦ (⟨p.1.1, (hneg_iff p.1.1 p.1.2).mp p.2⟩, p.1.2)
        invFun := fun p ↦ ⟨(p.1.1, p.2), (hneg_iff p.1.1 p.2).mpr p.1.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, mul_comm]
  refine ⟨hsumK, hcardP, hcardN, ?_⟩
  simp [Fintype.card_sum, Fintype.card_prod, hcardP, hcardN]

/-- Mixed method QUBO objective for Kernel Regressors (Table 2 Mixed column,
`main.tex:366-367,438`): ReLU-expansion (with `M * K'_p` binary dual variables `t`, zero penalties)
on positive terms `c_k > 0`, and one-hot discretization (with `(N + 1) * K'_n` binary variables `s`,
`2 K'_n` penalties) on non-positive terms `c_k ≤ 0`. -/
noncomputable def krMixedQuboObj {N K' M : ℕ} (hM : 0 < M)
    (c : Fin K' → ℝ) (σ : ℝ) (xData : Fin K' → Fin N → Bool)
    (a : Fin M → ℝ) (α : Fin (M + 1) → ℝ)
    (lam lam' : { k : Fin K' // c k ≤ 0 } → ℝ)
    (x : Fin N → Bool)
    (t : { k : Fin K' // 0 < c k } → Fin M → Bool)
    (s : { k : Fin K' // c k ≤ 0 } → Fin (N + 1) → Bool) : ℝ :=
  ∑ k : { k : Fin K' // 0 < c k },
      (c k.1 * a ⟨0, hM⟩ * (binarySqDist x (xData k.1) / (2 * σ ^ 2)) +
        ∑ m : Fin M,
          reluCoeff c a k.1 m * bitVal ℝ (t k m) *
            (binarySqDist x (xData k.1) / (2 * σ ^ 2) - α m.succ)) +
    ∑ k : { k : Fin K' // c k ≤ 0 },
      discretizationObj (fun q ↦ c k.1 * Real.exp (-q))
        (fun l : Fin (N + 1) ↦ (l.1 : ℝ) / (2 * σ ^ 2))
        (lam k) (lam' k) (binarySqDist x (xData k.1) / (2 * σ ^ 2)) (s k)

/-- Exact inner maximization of the KR Mixed method (`main.tex:438`, Table 2). -/
theorem kr_mixed_exact_fixed {N K' M : ℕ} (hM : 0 < M)
    (c : Fin K' → ℝ) (σ : ℝ) (xData : Fin K' → Fin N → Bool)
    (a : Fin M → ℝ) (b₀ : ℝ) (α : Fin (M + 1) → ℝ)
    (lam lam' : { k : Fin K' // c k ≤ 0 } → ℝ)
    (ha : ∀ m : Fin M, 0 ≤ extSlope a m.succ - extSlope a m.castSucc)
    (hlam0 : ∀ k, 0 ≤ lam k)
    (hlam : ∀ k, ∀ l₀ l : Fin (N + 1),
      (l.1 : ℝ) / (2 * σ ^ 2) ≠ (l₀.1 : ℝ) / (2 * σ ^ 2) →
      c k.1 * Real.exp (-((l.1 : ℝ) / (2 * σ ^ 2))) -
        c k.1 * Real.exp (-((l₀.1 : ℝ) / (2 * σ ^ 2))) ≤
        lam k * ((l.1 : ℝ) / (2 * σ ^ 2) - (l₀.1 : ℝ) / (2 * σ ^ 2)) ^ 2)
    (hlam' : ∀ k, ∀ l₀ : Fin (N + 1),
      (∑ l : Fin (N + 1), max (c k.1 * Real.exp (-((l.1 : ℝ) / (2 * σ ^ 2)))) 0) -
        c k.1 * Real.exp (-((l₀.1 : ℝ) / (2 * σ ^ 2))) ≤ lam' k)
    (x : Fin N → Bool) :
    IsGreatest
      (Set.range fun p :
        ({ k : Fin K' // 0 < c k } → Fin M → Bool) ×
        ({ k : Fin K' // c k ≤ 0 } → Fin (N + 1) → Bool) ↦
        krMixedQuboObj hM c σ xData a α lam lam' x p.1 p.2)
      (∑ k : { k : Fin K' // 0 < c k },
          (c k.1 * reluExpansionEval hM a b₀ α (binarySqDist x (xData k.1) / (2 * σ ^ 2)) -
            c k.1 * b₀) +
        ∑ k : { k : Fin K' // c k ≤ 0 },
          c k.1 * Real.exp (-(binarySqDist x (xData k.1) / (2 * σ ^ 2)))) := by
  have hposTerm : ∀ k : { k : Fin K' // 0 < c k },
      c k.1 * reluExpansionEval hM a b₀ α (binarySqDist x (xData k.1) / (2 * σ ^ 2)) -
        c k.1 * b₀ =
      c k.1 * a ⟨0, hM⟩ * (binarySqDist x (xData k.1) / (2 * σ ^ 2)) +
        ∑ m : Fin M,
          reluCoeff c a k.1 m * relu (binarySqDist x (xData k.1) / (2 * σ ^ 2) - α m.succ) := by
    intro k
    rw [reluExpansionEval_eq]
    simp only [reluCoeff_eq]
    rw [mul_add, mul_add, Finset.mul_sum]
    have hm : ∀ m : Fin M,
        c k.1 * ((extSlope a m.succ - extSlope a m.castSucc) *
          relu (binarySqDist x (xData k.1) / (2 * σ ^ 2) - α m.succ)) =
        c k.1 * (extSlope a m.succ - extSlope a m.castSucc) *
          relu (binarySqDist x (xData k.1) / (2 * σ ^ 2) - α m.succ) := fun m ↦ by ring
    simp only [hm]
    ring
  choose l₀ hl₀ using fun k : { k : Fin K' // c k ≤ 0 } ↦
    exists_level_binarySqDist σ x (xData k.1)
  constructor
  · let tStar : { k : Fin K' // 0 < c k } → Fin M → Bool :=
      fun k m ↦ decide (0 ≤ binarySqDist x (xData k.1) / (2 * σ ^ 2) - α m.succ)
    let sStar : { k : Fin K' // c k ≤ 0 } → Fin (N + 1) → Bool := fun k ↦ oneHot (l₀ k)
    refine ⟨(tStar, sStar), ?_⟩
    dsimp only
    unfold krMixedQuboObj
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hposTerm k]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [tStar]
      by_cases hq : 0 ≤ binarySqDist x (xData k.1) / (2 * σ ^ 2) - α m.succ
      · simp [hq, bitVal, relu_of_nonneg hq]
      · simp [hq, bitVal, relu_of_nonpos (le_of_not_ge hq)]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [sStar]
      rw [hl₀ k, discretizationObj_oneHot]
  · rintro _ ⟨⟨t, s⟩, rfl⟩
    dsimp only
    unfold krMixedQuboObj
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
    · rw [hposTerm k]
      refine add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ ?_)
      have hcoeff : 0 ≤ reluCoeff c a k.1 m := by
        rw [reluCoeff_eq]
        exact mul_nonneg k.2.le (ha m)
      have hle := (isGreatest_bool_mul_relu
        (binarySqDist x (xData k.1) / (2 * σ ^ 2) - α m.succ)).2 ⟨t k m, rfl⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hle hcoeff
    · rw [hl₀ k]
      exact (isGreatest_discretizationObj (fun q ↦ c k.1 * Real.exp (-q))
        (fun l : Fin (N + 1) ↦ (l.1 : ℝ) / (2 * σ ^ 2)) (l₀ k)
        (hlam0 k) (hlam k (l₀ k)) (hlam' k (l₀ k))).2 ⟨s k, rfl⟩

/-- The KR Mixed method objective is a genuine QUBO (`lowDegree 2`) on the combined variables
`(x, t, s)` (Table 2 Mixed column, `main.tex:366-367,438`). -/
theorem kr_mixed_mem_lowDegree_two {N K' M : ℕ} (hM : 0 < M)
    (c : Fin K' → ℝ) (σ : ℝ) (xData : Fin K' → Fin N → Bool)
    (a : Fin M → ℝ) (α : Fin (M + 1) → ℝ)
    (lam lam' : { k : Fin K' // c k ≤ 0 } → ℝ) :
    let PosK := { k : Fin K' // 0 < c k }
    let NegK := { k : Fin K' // c k ≤ 0 }
    (fun p : (Fin N ⊕ (PosK × Fin M) ⊕ (NegK × Fin (N + 1))) → Bool ↦
      krMixedQuboObj hM c σ xData a α lam lam'
        (fun i ↦ p (Sum.inl i))
        (fun k m ↦ p (Sum.inr (Sum.inl (k, m))))
        (fun k l ↦ p (Sum.inr (Sum.inr (k, l))))) ∈
      lowDegree ℝ (Fin N ⊕ (PosK × Fin M) ⊕ (NegK × Fin (N + 1))) 2 := by
  intro PosK NegK
  let V := Fin N ⊕ (PosK × Fin M) ⊕ (NegK × Fin (N + 1))
  have hqAff : ∀ k : Fin K',
      (fun y : Fin N → Bool ↦ binarySqDist y (xData k) / (2 * σ ^ 2)) ∈
      lowDegree ℝ (Fin N) 1 := by
    intro k
    have heq : (fun y : Fin N → Bool ↦ binarySqDist y (xData k) / (2 * σ ^ 2)) =
        (1 / (2 * σ ^ 2)) • (fun y : Fin N → Bool ↦ binarySqDist y (xData k)) := by
      ext y; simp [div_eq_inv_mul]
    rw [heq]
    exact (lowDegree ℝ (Fin N) 1).smul_mem _ (binarySqDist_mem_lowDegree_one (xData k))
  have hqPull : ∀ k : Fin K',
      (fun p : V → Bool ↦ binarySqDist (fun i ↦ p (Sum.inl i)) (xData k) / (2 * σ ^ 2)) ∈
      lowDegree ℝ V 1 :=
    fun k ↦ comp_reindex_mem_lowDegree (hqAff k) Sum.inl
  have hpart1 : (fun p : V → Bool ↦
      ∑ k : PosK,
        (c k.1 * a ⟨0, hM⟩ * (binarySqDist (fun i ↦ p (Sum.inl i)) (xData k.1) / (2 * σ ^ 2)) +
          ∑ m : Fin M,
            reluCoeff c a k.1 m * bitVal ℝ (p (Sum.inr (Sum.inl (k, m)))) *
              (binarySqDist (fun i ↦ p (Sum.inl i)) (xData k.1) / (2 * σ ^ 2) - α m.succ))) ∈
      lowDegree ℝ V 2 := by
    refine finset_sum_mem_lowDegree (Finset.univ : Finset PosK) _ fun k _ ↦ ?_
    have hlin : (fun p : V → Bool ↦
        c k.1 * a ⟨0, hM⟩ *
          (binarySqDist (fun i ↦ p (Sum.inl i)) (xData k.1) / (2 * σ ^ 2))) ∈
        lowDegree ℝ V 2 :=
      lowDegree_mono (by decide : 1 ≤ 2)
        ((lowDegree ℝ V 1).smul_mem (c k.1 * a ⟨0, hM⟩) (hqPull k.1))
    have hrelu : (fun p : V → Bool ↦
        ∑ m : Fin M,
          reluCoeff c a k.1 m * bitVal ℝ (p (Sum.inr (Sum.inl (k, m)))) *
            (binarySqDist (fun i ↦ p (Sum.inl i)) (xData k.1) / (2 * σ ^ 2) - α m.succ)) ∈
        lowDegree ℝ V 2 := by
      refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin M)) _ fun m _ ↦ ?_
      have hdiff := (lowDegree ℝ V 1).sub_mem (hqPull k.1)
        (const_mem_lowDegree (R := ℝ) 1 (α m.succ))
      have ht := bitVal_mem_lowDegree (R := ℝ) (Sum.inr (Sum.inl (k, m)) : V)
      have hsmul := (lowDegree ℝ V 2).smul_mem (reluCoeff c a k.1 m)
        (mul_mem_lowDegree_two ht hdiff)
      have heq : (fun p : V → Bool ↦
          reluCoeff c a k.1 m * bitVal ℝ (p (Sum.inr (Sum.inl (k, m)))) *
            (binarySqDist (fun i ↦ p (Sum.inl i)) (xData k.1) / (2 * σ ^ 2) - α m.succ)) =
          reluCoeff c a k.1 m •
            (fun p : V → Bool ↦ bitVal ℝ (p (Sum.inr (Sum.inl (k, m)))) *
              (binarySqDist (fun i ↦ p (Sum.inl i)) (xData k.1) / (2 * σ ^ 2) - α m.succ)) := by
        ext p; simp [mul_assoc]
      rw [heq]
      exact hsmul
    exact (lowDegree ℝ V 2).add_mem hlin hrelu
  have hpart2 : (fun p : V → Bool ↦
      ∑ k : NegK,
        discretizationObj (fun q ↦ c k.1 * Real.exp (-q))
          (fun l : Fin (N + 1) ↦ (l.1 : ℝ) / (2 * σ ^ 2))
          (lam k) (lam' k) (binarySqDist (fun i ↦ p (Sum.inl i)) (xData k.1) / (2 * σ ^ 2))
          (fun l ↦ p (Sum.inr (Sum.inr (k, l))))) ∈
      lowDegree ℝ V 2 := by
    refine finset_sum_mem_lowDegree (Finset.univ : Finset NegK) _ fun k _ ↦ ?_
    have hd := discretizationObj_mem_lowDegree_two (fun q ↦ c k.1 * Real.exp (-q))
      (fun l : Fin (N + 1) ↦ (l.1 : ℝ) / (2 * σ ^ 2)) (lam k) (lam' k) (hqAff k.1)
    let e : Fin N ⊕ Fin (N + 1) → V := Sum.map id (fun l ↦ Sum.inr (k, l))
    exact comp_reindex_mem_lowDegree hd e
  exact (lowDegree ℝ V 2).add_mem hpart1 hpart2

/-- Auxiliary binary variable count for the KR Mixed method is `M * K'_p + (N + 1) * K'_n`
(Table 2 Mixed column, `main.tex:366`). -/
theorem card_kr_mixed_aux {K' : ℕ} (N M : ℕ) (c : Fin K' → ℝ) :
    Fintype.card
      (({ k : Fin K' // 0 < c k } × Fin M) ⊕ ({ k : Fin K' // c k ≤ 0 } × Fin (N + 1))) =
      M * Fintype.card { k : Fin K' // 0 < c k } +
        (N + 1) * Fintype.card { k : Fin K' // c k ≤ 0 } := by
  simp [Fintype.card_sum, Fintype.card_prod, mul_comm]

/-! ### Section 4.3: Tri-layer ReLU Neural Network (Eq. (19), `main.tex:417-435`, Table 2) -/

/-- Tri-layer ReLU neural network objective on `{0, 1}^N` from Eq. (19) (`main.tex:420-424`):
`F_NN(x) = ∑_{k=1}^{K''} c_k R(∑_{i=1}^N w_{ki} x_i + θ_k) + c_0`. -/
def nnObj {N K'' : ℕ} (c : Fin K'' → ℝ) (w : Fin K'' → Fin N → ℝ) (θ : Fin K'' → ℝ)
    (c₀ : ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ k : Fin K'', c k * relu (∑ i : Fin N, w k i * bitVal ℝ (x i) + θ k) + c₀

/-- Exact zero-penalty QUBO objective for a positive-output-weight ReLU neural network (`c_k ≥ 0`),
using `K''` binary dual variables `t_k` and zero residual error (`main.tex:429,434`). -/
def nnPosQuboObj {N K'' : ℕ} (c : Fin K'' → ℝ) (w : Fin K'' → Fin N → ℝ) (θ : Fin K'' → ℝ)
    (x : Fin N → Bool) (t : Fin K'' → Bool) : ℝ :=
  ∑ k : Fin K'', c k * bitVal ℝ (t k) * (∑ i : Fin N, w k i * bitVal ℝ (x i) + θ k)

/-- Exact zero-error QUBO equivalence for a positive-weight ReLU neural network
(Section 4.3, `main.tex:429,434`). -/
theorem nn_positive_exact_qubo {N K'' : ℕ}
    (c : Fin K'' → ℝ) (w : Fin K'' → Fin N → ℝ) (θ : Fin K'' → ℝ) (c₀ : ℝ)
    (hc : ∀ k : Fin K'', 0 ≤ c k) (x : Fin N → Bool) :
    IsGreatest (Set.range (nnPosQuboObj c w θ x)) (nnObj c w θ c₀ x - c₀) := by
  have hobj : nnObj c w θ c₀ x - c₀ =
      ∑ k : Fin K'', c k * relu (∑ i : Fin N, w k i * bitVal ℝ (x i) + θ k) := by
    unfold nnObj; ring
  rw [hobj]
  constructor
  · let tStar : Fin K'' → Bool :=
      fun k ↦ decide (0 ≤ ∑ i : Fin N, w k i * bitVal ℝ (x i) + θ k)
    refine ⟨tStar, ?_⟩
    unfold nnPosQuboObj
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [tStar]
    by_cases hq : 0 ≤ ∑ i : Fin N, w k i * bitVal ℝ (x i) + θ k
    · rw [decide_eq_true_iff.mpr hq, bitVal_true, mul_one, relu_of_nonneg hq]
    · rw [decide_eq_false_iff_not.mpr hq, bitVal_false, mul_zero, zero_mul,
        relu_of_nonpos (le_of_not_ge hq), mul_zero]
  · rintro _ ⟨t, rfl⟩
    unfold nnPosQuboObj
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hle := (isGreatest_bool_mul_relu (∑ i : Fin N, w k i * bitVal ℝ (x i) + θ k)).2
      ⟨t k, rfl⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (hc k)

/-- The positive-weight ReLU neural network objective `nnPosQuboObj` is a genuine QUBO
(`lowDegree ℝ (Fin N ⊕ Fin K'') 2`) with `K''` auxiliary binary variables (`main.tex:429,434`). -/
theorem nnPosQuboObj_mem_lowDegree_two {N K'' : ℕ}
    (c : Fin K'' → ℝ) (w : Fin K'' → Fin N → ℝ) (θ : Fin K'' → ℝ) :
    (fun s : (Fin N ⊕ Fin K'') → Bool ↦
      nnPosQuboObj c w θ (fun i ↦ s (Sum.inl i)) (fun k ↦ s (Sum.inr k))) ∈
      lowDegree ℝ (Fin N ⊕ Fin K'') 2 := by
  let V := Fin N ⊕ Fin K''
  unfold nnPosQuboObj
  refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin K'')) _ fun k _ ↦ ?_
  have hqPull := comp_reindex_mem_lowDegree (affine_mem_lowDegree_one (w k) (θ k))
    (Sum.inl : Fin N → V)
  have ht := bitVal_mem_lowDegree (R := ℝ) (Sum.inr k : V)
  have hsmul := (lowDegree ℝ V 2).smul_mem (c k) (mul_mem_lowDegree_two ht hqPull)
  have heq : (fun s : V → Bool ↦
      c k * bitVal ℝ (s (Sum.inr k)) * (∑ i : Fin N, w k i * bitVal ℝ (s (Sum.inl i)) + θ k)) =
      c k • (fun s : V → Bool ↦
        bitVal ℝ (s (Sum.inr k)) * (∑ i : Fin N, w k i * bitVal ℝ (s (Sum.inl i)) + θ k)) := by
    ext s; simp [mul_assoc]
  rw [heq]
  exact hsmul

/-- General mixed-sign ReLU neural network QUBO objective combining Eq. (15) on positive nodes
(`c_k > 0`) and Appendix B Eq. (22) non-integer binarization on non-positive nodes (`c_k ≤ 0`)
(`main.tex:430-434`). -/
noncomputable def nnQuboObj {N K'' D : ℕ}
    (c : Fin K'' → ℝ) (w : Fin K'' → Fin N → ℝ) (θ : Fin K'' → ℝ)
    (qMin qMax : { k : Fin K'' // c k ≤ 0 } → ℝ)
    (lam : { k : Fin K'' // c k ≤ 0 } → ℝ)
    (x : Fin N → Bool)
    (t : { k : Fin K'' // 0 < c k } → Bool)
    (z : { k : Fin K'' // c k ≤ 0 } → Fin (D + 1) → Bool) : ℝ :=
  ∑ k : { k : Fin K'' // 0 < c k },
      c k.1 * bitVal ℝ (t k) * (∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1) +
    ∑ k : { k : Fin K'' // c k ≤ 0 },
      (c k.1 * bitVal ℝ (z k (Fin.last D)) *
          (∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1) -
        lam k *
          (∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1 -
            nonIntGridVal (qMin k) (qMax k) D (z k)) ^ 2)

/-- Exactness of the mixed-sign ReLU neural network QUBO `nnQuboObj` whenever each negative
node's pre-activation coincides with an Eq. (22) grid point and its penalty satisfies
`|c_k * q_k(x)| ≤ λ_k * Δ_k^2` (Section 4.3 & Appendix B, `main.tex:430-434,494`). -/
theorem nn_qubo_exact_on_grid {N K'' D : ℕ}
    (c : Fin K'' → ℝ) (w : Fin K'' → Fin N → ℝ) (θ : Fin K'' → ℝ) (c₀ : ℝ)
    (qMin qMax lam : { k : Fin K'' // c k ≤ 0 } → ℝ)
    (x : Fin N → Bool)
    (hmaxPos : ∀ k, 0 < qMax k)
    (zStar : { k : Fin K'' // c k ≤ 0 } → Fin (D + 1) → Bool)
    (hgrid : ∀ k, ∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1 =
      nonIntGridVal (qMin k) (qMax k) D (zStar k))
    (hlam : ∀ k,
      |c k.1 * (∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1)| ≤
        lam k * nonIntScale (qMin k) (qMax k) D ^ 2) :
    IsGreatest
      (Set.range fun p :
        ({ k : Fin K'' // 0 < c k } → Bool) ×
        ({ k : Fin K'' // c k ≤ 0 } → Fin (D + 1) → Bool) ↦
        nnQuboObj c w θ qMin qMax lam x p.1 p.2)
      (nnObj c w θ c₀ x - c₀) := by
  have hpart : nnObj c w θ c₀ x - c₀ =
      ∑ k : { k : Fin K'' // 0 < c k },
        c k.1 * relu (∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1) +
      ∑ k : { k : Fin K'' // c k ≤ 0 },
        c k.1 * relu (∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1) := by
    classical
    unfold nnObj
    rw [add_sub_cancel_right, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin K'' ↦ 0 < c k)]
    congr 1
    · exact Finset.sum_subtype (Finset.univ.filter fun k : Fin K'' ↦ 0 < c k)
        (p := fun k : Fin K'' ↦ 0 < c k) (fun k ↦ by simp) _
    · have hnot : Finset.univ.filter (fun k : Fin K'' ↦ ¬ 0 < c k) =
          Finset.univ.filter (fun k : Fin K'' ↦ c k ≤ 0) := by
        ext k; simp [not_lt]
      rw [hnot]
      exact Finset.sum_subtype (Finset.univ.filter fun k : Fin K'' ↦ c k ≤ 0)
        (p := fun k : Fin K'' ↦ c k ≤ 0) (fun k ↦ by simp) _
  rw [hpart]
  constructor
  · let tStar : { k : Fin K'' // 0 < c k } → Bool :=
      fun k ↦ decide (0 ≤ ∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1)
    refine ⟨(tStar, zStar), ?_⟩
    dsimp only
    unfold nnQuboObj
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [tStar]
      by_cases hq : 0 ≤ ∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1
      · rw [decide_eq_true_iff.mpr hq, bitVal_true, mul_one, relu_of_nonneg hq]
      · rw [decide_eq_false_iff_not.mpr hq, bitVal_false, mul_zero, zero_mul,
          relu_of_nonpos (le_of_not_ge hq), mul_zero]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hgrid k, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
        relu_nonIntGridVal_eq_msb_mul (hmaxPos k) (zStar k)]
      ring
  · rintro _ ⟨⟨t, z⟩, rfl⟩
    dsimp only
    unfold nnQuboObj
    refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
    · have hle := (isGreatest_bool_mul_relu (∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1)).2
        ⟨t k, rfl⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hle k.2.le
    · set qk := ∑ i : Fin N, w k.1 i * bitVal ℝ (x i) + θ k.1
      set Δ := nonIntScale (qMin k) (qMax k) D
      have hΔ : 0 < Δ := nonIntScale_pos (hmaxPos k)
      have hqk : qk = nonIntGridVal (qMin k) (qMax k) D (zStar k) := hgrid k
      by_cases hbin : signedBinaryVal D (z k) = signedBinaryVal D (zStar k)
      · have hgridEq : nonIntGridVal (qMin k) (qMax k) D (z k) = qk := by
          rw [hqk, nonIntGridVal_eq, nonIntGridVal_eq, hbin]
        rw [hgridEq, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
          ← hgridEq, relu_nonIntGridVal_eq_msb_mul (hmaxPos k) (z k)]
        ring_nf
        exact le_rfl
      · have hne : signedBinaryVal D (zStar k) - signedBinaryVal D (z k) ≠ 0 :=
          sub_ne_zero.mpr (Ne.symm hbin)
        have h1int : (1 : ℤ) ≤ |signedBinaryVal D (zStar k) - signedBinaryVal D (z k)| :=
          Int.one_le_abs hne
        have h1R : (1 : ℝ) ≤
            (((signedBinaryVal D (zStar k) - signedBinaryVal D (z k) : ℤ) : ℝ)) ^ 2 := by
          have ha : (1 : ℝ) ≤
              |((signedBinaryVal D (zStar k) - signedBinaryVal D (z k) : ℤ) : ℝ)| := by
            exact_mod_cast h1int
          nlinarith [sq_abs ((signedBinaryVal D (zStar k) - signedBinaryVal D (z k) : ℤ) : ℝ)]
        have hdiffSq : Δ ^ 2 ≤ (qk - nonIntGridVal (qMin k) (qMax k) D (z k)) ^ 2 := by
          have hfac : qk - nonIntGridVal (qMin k) (qMax k) D (z k) =
              Δ * ((signedBinaryVal D (zStar k) - signedBinaryVal D (z k) : ℤ) : ℝ) := by
            rw [hqk, nonIntGridVal_eq, nonIntGridVal_eq]
            push_cast
            ring
          rw [hfac, mul_pow]
          have hΔsq : 0 ≤ Δ ^ 2 := sq_nonneg Δ
          nlinarith [hΔsq, h1R]
        have hlam0 : 0 ≤ lam k := by
          have hpos : 0 < Δ ^ 2 := by positivity
          have hle := (abs_nonneg _).trans (hlam k)
          exact nonneg_of_mul_nonneg_left hle hpos
        have hpen : |c k.1 * qk| ≤ lam k * (qk - nonIntGridVal (qMin k) (qMax k) D (z k)) ^ 2 :=
          (hlam k).trans (mul_le_mul_of_nonneg_left hdiffSq hlam0)
        have hgain :
            c k.1 * bitVal ℝ (z k (Fin.last D)) * qk - c k.1 * relu qk ≤ |c k.1 * qk| := by
          by_cases hq : 0 ≤ qk
          · rw [relu_of_nonneg hq]
            cases z k (Fin.last D)
            · simp only [bitVal_false, mul_zero, zero_mul, zero_sub]
              exact neg_le_abs _
            · simp only [bitVal_true, mul_one, sub_self]
              exact abs_nonneg _
          · rw [relu_of_nonpos (le_of_not_ge hq)]
            cases z k (Fin.last D)
            · simp only [bitVal_false, mul_zero, zero_mul, sub_self]
              exact abs_nonneg _
            · simp only [bitVal_true, mul_one, mul_zero, sub_zero]
              exact le_abs_self _
        linarith

/-- The general mixed-sign ReLU neural network QUBO objective lies in `lowDegree 2`
(genuine QUBO, Section 4.3, `main.tex:430-434`). -/
theorem nnQuboObj_mem_lowDegree_two {N K'' D : ℕ}
    (c : Fin K'' → ℝ) (w : Fin K'' → Fin N → ℝ) (θ : Fin K'' → ℝ)
    (qMin qMax lam : { k : Fin K'' // c k ≤ 0 } → ℝ) :
    let PosK := { k : Fin K'' // 0 < c k }
    let NegK := { k : Fin K'' // c k ≤ 0 }
    (fun s : (Fin N ⊕ PosK ⊕ (NegK × Fin (D + 1))) → Bool ↦
      nnQuboObj c w θ qMin qMax lam
        (fun i ↦ s (Sum.inl i))
        (fun k ↦ s (Sum.inr (Sum.inl k)))
        (fun k j ↦ s (Sum.inr (Sum.inr (k, j))))) ∈
      lowDegree ℝ (Fin N ⊕ PosK ⊕ (NegK × Fin (D + 1))) 2 := by
  intro PosK NegK
  let V := Fin N ⊕ PosK ⊕ (NegK × Fin (D + 1))
  have hqPull : ∀ k : Fin K'',
      (fun s : V → Bool ↦ ∑ i : Fin N, w k i * bitVal ℝ (s (Sum.inl i)) + θ k) ∈
      lowDegree ℝ V 1 :=
    fun k ↦ comp_reindex_mem_lowDegree (affine_mem_lowDegree_one (w k) (θ k)) Sum.inl
  have hpart1 : (fun s : V → Bool ↦
      ∑ k : PosK,
        c k.1 * bitVal ℝ (s (Sum.inr (Sum.inl k))) *
          (∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1)) ∈
      lowDegree ℝ V 2 := by
    refine finset_sum_mem_lowDegree (Finset.univ : Finset PosK) _ fun k _ ↦ ?_
    have ht : (fun s : V → Bool ↦ bitVal ℝ (s (Sum.inr (Sum.inl k)))) ∈ lowDegree ℝ V 1 :=
      bitVal_mem_lowDegree (R := ℝ) (Sum.inr (Sum.inl k))
    have hsmul := (lowDegree ℝ V 2).smul_mem (c k.1) (mul_mem_lowDegree_two ht (hqPull k.1))
    have heq : (fun s : V → Bool ↦
        c k.1 * bitVal ℝ (s (Sum.inr (Sum.inl k))) *
          (∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1)) =
        c k.1 • (fun s : V → Bool ↦
          bitVal ℝ (s (Sum.inr (Sum.inl k))) *
            (∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1)) := by
      ext s; simp [mul_assoc]
    rw [heq]
    exact hsmul
  have hpart2 : (fun s : V → Bool ↦
      ∑ k : NegK,
        (c k.1 * bitVal ℝ (s (Sum.inr (Sum.inr (k, Fin.last D)))) *
            (∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1) -
          lam k *
            (∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1 -
              nonIntGridVal (qMin k) (qMax k) D
                (fun j ↦ s (Sum.inr (Sum.inr (k, j))))) ^ 2)) ∈
      lowDegree ℝ V 2 := by
    refine finset_sum_mem_lowDegree (Finset.univ : Finset NegK) _ fun k _ ↦ ?_
    have hmsb : (fun s : V → Bool ↦ bitVal ℝ (s (Sum.inr (Sum.inr (k, Fin.last D))))) ∈
        lowDegree ℝ V 1 :=
      bitVal_mem_lowDegree (R := ℝ) (Sum.inr (Sum.inr (k, Fin.last D)))
    have hterm1 : (fun s : V → Bool ↦
        c k.1 * bitVal ℝ (s (Sum.inr (Sum.inr (k, Fin.last D)))) *
          (∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1)) ∈
        lowDegree ℝ V 2 := by
      have hsmul := (lowDegree ℝ V 2).smul_mem (c k.1) (mul_mem_lowDegree_two hmsb (hqPull k.1))
      have heq : (fun s : V → Bool ↦
          c k.1 * bitVal ℝ (s (Sum.inr (Sum.inr (k, Fin.last D)))) *
            (∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1)) =
          c k.1 • (fun s : V → Bool ↦
            bitVal ℝ (s (Sum.inr (Sum.inr (k, Fin.last D)))) *
              (∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1)) := by
        ext s; simp [mul_assoc]
      rw [heq]
      exact hsmul
    have hgridAff : (fun s : V → Bool ↦
        nonIntGridVal (qMin k) (qMax k) D (fun j ↦ s (Sum.inr (Sum.inr (k, j))))) ∈
        lowDegree ℝ V 1 := by
      have hsum : (fun s : V → Bool ↦
          ∑ j : Fin (D + 1), (2 : ℝ) ^ j.1 * bitVal ℝ (s (Sum.inr (Sum.inr (k, j))))) ∈
          lowDegree ℝ V 1 := by
        refine finset_sum_mem_lowDegree (Finset.univ : Finset (Fin (D + 1))) _ fun j _ ↦ ?_
        exact (lowDegree ℝ V 1).smul_mem ((2 : ℝ) ^ j.1)
          (bitVal_mem_lowDegree (R := ℝ) (Sum.inr (Sum.inr (k, j))))
      have hbin := (lowDegree ℝ V 1).add_mem
        (const_mem_lowDegree (R := ℝ) 1 (1 - (2 : ℝ) ^ D)) hsum
      have hscaled := (lowDegree ℝ V 1).smul_mem (nonIntScale (qMin k) (qMax k) D) hbin
      have heq : (fun s : V → Bool ↦
          nonIntGridVal (qMin k) (qMax k) D (fun j ↦ s (Sum.inr (Sum.inr (k, j))))) =
          nonIntScale (qMin k) (qMax k) D •
            ((fun _ : V → Bool ↦ 1 - (2 : ℝ) ^ D) +
              fun s : V → Bool ↦
                ∑ j : Fin (D + 1), (2 : ℝ) ^ j.1 * bitVal ℝ (s (Sum.inr (Sum.inr (k, j))))) := by
        ext s
        rw [nonIntGridVal_eq, signedBinaryVal_eq]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply,
          Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
          Int.cast_mul]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases s (Sum.inr (Sum.inr (k, j))) <;> simp [bitVal]
      rw [heq]
      exact hscaled
    have hdiff : (fun s : V → Bool ↦
        ∑ i : Fin N, w k.1 i * bitVal ℝ (s (Sum.inl i)) + θ k.1 -
          nonIntGridVal (qMin k) (qMax k) D (fun j ↦ s (Sum.inr (Sum.inr (k, j))))) ∈
        lowDegree ℝ V 1 := (lowDegree ℝ V 1).sub_mem (hqPull k.1) hgridAff
    have hterm2 := (lowDegree ℝ V 2).smul_mem (lam k) (sq_mem_lowDegree_two hdiff)
    exact (lowDegree ℝ V 2).sub_mem hterm1 hterm2
  exact (lowDegree ℝ V 2).add_mem hpart1 hpart2

/-- Auxiliary binary variable count for the general NN QUBO is `K''_p + K''_n * (D + 1)`
(exact bit count for `j = 0, ..., D` in Eq. (22); compare Table 2 `K''_p + K''_n D`). -/
theorem card_nn_qubo_aux {K'' : ℕ} (D : ℕ) (c : Fin K'' → ℝ) :
    Fintype.card
      ({ k : Fin K'' // 0 < c k } ⊕ ({ k : Fin K'' // c k ≤ 0 } × Fin (D + 1))) =
      Fintype.card { k : Fin K'' // 0 < c k } +
        Fintype.card { k : Fin K'' // c k ≤ 0 } * (D + 1) := by
  simp [Fintype.card_sum, Fintype.card_prod]

/-! ### Section 4.4: Comparison between Discretization and ReLU-Expansion (`main.tex:436-446`) -/

/-- GMM efficiency criterion (`main.tex:440`): ReLU-expansion uses strictly fewer auxiliary
variables than discretization iff `M < N + 1` (for `K > 0`). -/
theorem gmm_relu_fewer_aux_iff {N K M : ℕ} (hK : 0 < K) :
    M * K < (N + 1) * K ↔ M < N + 1 :=
  Nat.mul_lt_mul_right hK

/-- Exact KR auxiliary-variable crossover in the half-negative case `K'_p = K'_n` (`K' = 2 K'_p`),
for both the paper's `D`-bit formula (`M (1 + D) > 2 (N + 1)`) and the exact `(D + 1)`-bit count
(`M (2 + D) > 2 (N + 1)`) (`main.tex:441`). -/
theorem kr_half_neg_crossover_exact {N M D Kp : ℕ} (hKp : 0 < Kp) :
    ((N + 1) * (Kp + Kp) < M * Kp + M * Kp * D ↔ 2 * (N + 1) < M * (1 + D)) ∧
    ((N + 1) * (Kp + Kp) < M * Kp + M * Kp * (D + 1) ↔ 2 * (N + 1) < M * (2 + D)) := by
  have h1 : (N + 1) * (Kp + Kp) = 2 * (N + 1) * Kp := by ring
  have h2 : M * Kp + M * Kp * D = M * (1 + D) * Kp := by ring
  have h3 : M * Kp + M * Kp * (D + 1) = M * (2 + D) * Kp := by ring
  rw [h1, h2, h3]
  exact ⟨Nat.mul_lt_mul_right hKp, Nat.mul_lt_mul_right hKp⟩

/-- In the all-negative case `K'_p = 0`, `K'_n = K'`, using `D = log₂ N`, the threshold where
`M K' log₂ N > (N + 1) K'` is literally `M > (N + 1) / log₂ N`. -/
theorem kr_all_neg_crossover_logb {N M K' : ℕ} (hN : 2 ≤ N) (hK' : 0 < K') :
    ((N + 1 : ℕ) : ℝ) * (K' : ℝ) < (M : ℝ) * (K' : ℝ) * Real.logb 2 (N : ℝ) ↔
      ((N + 1 : ℕ) : ℝ) / Real.logb 2 (N : ℝ) < (M : ℝ) := by
  have hKpos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast hK'
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogPos : 0 < Real.logb 2 (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hNge2
    linarith
  rw [div_lt_iff₀ hlogPos]
  constructor <;> intro h <;> nlinarith

/-- Concrete counterexample to the literal `main.tex:441` half-negative crossover threshold
`M > (N + 1) / log₂ N`: at `N = 8, M = 4, K'_p = K'_n = 1` (`K' = 2`, `D = log₂ 8 = 3`),
we have `4 > 9 / 3 = (N + 1) / log₂ N`, yet the ReLU-expansion formula `M K'_p + M K'_n D = 16`
is still strictly smaller than discretization `(N + 1) K' = 18` (and similarly at `N = 16, M = 5`
even with the exact `D + 1` bit count: `5 > 17 / 4`, yet `5 + 5 * 5 = 30 < 34 = 17 * 2`). -/
theorem kr_half_neg_threshold_counterexample :
    ((8 + 1 : ℕ) : ℝ) / Real.logb 2 (8 : ℝ) < (4 : ℝ) ∧
      4 * 1 + 4 * 1 * 3 < (8 + 1) * (1 + 1) ∧
    ((16 + 1 : ℕ) : ℝ) / Real.logb 2 (16 : ℝ) < (5 : ℝ) ∧
      5 * 1 + 5 * 1 * (4 + 1) < (16 + 1) * (1 + 1) := by
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hlog16 : Real.logb 2 (16 : ℝ) = 4 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  refine ⟨?_, by decide, ?_, by decide⟩
  · rw [hlog8]; norm_num
  · rw [hlog16]; norm_num

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for GMM discretization and penalty-free ReLU-expansion QUBOs
(`N = 2, K = 2, M = 2`, distinct binary centers, positive weights and variances, strictly
increasing knots, positive slope jumps). -/
theorem witness_gmm_nonvacuous :
    ∃ (c σ : Fin 2 → ℝ) (μ : Fin 2 → Fin 2 → Bool)
      (a b : Fin 2 → ℝ) (α : Fin 3 → ℝ) (v : ℝ),
      (∀ k, 0 < c k) ∧ (∀ k, 0 < σ k) ∧ μ 0 ≠ μ 1 ∧
      StrictMono α ∧ IsContinuousPolyline a b α ∧
      (∀ m : Fin 2, 0 < extSlope a m.succ - extSlope a m.castSucc) ∧
      IsGreatest
        (Set.range fun p : (Fin 2 → Bool) × (Fin 2 → Fin 2 → Bool) ↦
          gmmReluQuboObj (by decide : 0 < 2) c σ μ a α p.1 p.2) v := by
  let c : Fin 2 → ℝ := ![2, 3]
  let σ : Fin 2 → ℝ := ![1, 2]
  let μ : Fin 2 → Fin 2 → Bool := ![fun _ ↦ false, fun _ ↦ true]
  let a : Fin 2 → ℝ := ![-1, -1 / 10]
  let b : Fin 2 → ℝ := ![1, 1 / 4]
  let α : Fin 3 → ℝ := ![0, 5 / 6, 5 / 2]
  let fObj : (Fin 2 → Bool) → ℝ := fun x ↦
    reluApproxTarget (by decide : 0 < 2) c a (b 0) α
      (fun k y ↦ binarySqDist y (μ k) / (2 * σ k ^ 2)) x - ∑ k : Fin 2, c k * b 0
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 2 → Bool)) fObj Finset.univ_nonempty
  have hv : IsGreatest (Set.range fObj) (fObj x₀) :=
    ⟨⟨x₀, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hx₀ x (Finset.mem_univ x)⟩
  have hcPos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  have haPos : ∀ m : Fin 2, 0 < extSlope a m.succ - extSlope a m.castSucc := by
    intro m
    have hs0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
    have hs1 : (1 : Fin 2).succ = Fin.last 2 := rfl
    fin_cases m
    · change 0 < extSlope a (0 : Fin 2).succ - extSlope a (0 : Fin 2).castSucc
      rw [hs0, extSlope_castSucc, extSlope_castSucc]
      norm_num [a]
    · change 0 < extSlope a (1 : Fin 2).succ - extSlope a (1 : Fin 2).castSucc
      rw [hs1, extSlope_last, extSlope_castSucc]
      norm_num [a]
  refine ⟨c, σ, μ, a, b, α, fObj x₀, hcPos,
    (fun k ↦ by fin_cases k <;> norm_num [σ]), ?_, ?_, ?_, haPos, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [μ] at h0
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [α]; norm_num
  · rw [isContinuousPolyline_iff]
    intro m hm
    fin_cases m
    · norm_num [a, b, α]
    · simp at hm
  · exact (gmm_reluExpansion_exact_iff (by decide : 0 < 2) c σ μ a (b 0) α
      (fun k ↦ (hcPos k).le) (fun m ↦ (haPos m).le) (fObj x₀)).mp hv

/-- Joint non-vacuity witness for mixed-sign Kernel Regressor ReLU-expansion QUBO
(`N = 3, K' = 2` with `c = ![2, -1]`, `M = 2`, `σ = 1`, `D = Nat.clog 2 3 = 2`, explicit
sufficient penalty `λ = 10`). -/
theorem witness_kr_nonvacuous :
    ∃ (c : Fin 2 → ℝ) (xData : Fin 2 → Fin 3 → Bool)
      (a : Fin 2 → ℝ) (α : Fin 3 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) (v : ℝ),
      0 < c 0 ∧ c 1 < 0 ∧
      IsGreatest
        (Set.range fun p :
          (Fin 3 → Bool) ×
          ({ p : Fin 2 × Fin 2 // 0 < reluCoeff c a p.1 p.2 } → Bool) ×
          ({ p : Fin 2 × Fin 2 // reluCoeff c a p.1 p.2 ≤ 0 } → Fin (Nat.clog 2 3 + 1) → Bool) ↦
          reluQuboObjScaled (by decide : 0 < 2) c a α (fun _ ↦ 1 / (2 * (1 : ℝ) ^ 2))
            (fun k y ↦ binarySqDistInt y (xData k)) lam p.1 p.2.1 p.2.2) v := by
  let c : Fin 2 → ℝ := ![2, -1]
  let xData : Fin 2 → Fin 3 → Bool := ![fun _ ↦ false, fun _ ↦ true]
  let a : Fin 2 → ℝ := ![-1, -1 / 10]
  let α : Fin 3 → ℝ := ![0, 1 / 2, 1]
  let lam : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 10
  let fObj : (Fin 3 → Bool) → ℝ := fun x ↦
    reluApproxTarget (by decide : 0 < 2) c a 1 α
      (fun k y ↦ binarySqDist y (xData k) / (2 * (1 : ℝ) ^ 2)) x - ∑ k : Fin 2, c k * 1
  obtain ⟨x₀, _, hx₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 3 → Bool)) fObj Finset.univ_nonempty
  have hv : IsGreatest (Set.range fObj) (fObj x₀) :=
    ⟨⟨x₀, rfl⟩, by rintro _ ⟨x, rfl⟩; exact hx₀ x (Finset.mem_univ x)⟩
  refine ⟨c, xData, a, α, lam, fObj x₀, by norm_num [c], by norm_num [c], ?_⟩
  refine (kr_reluExpansion_exact_iff (by decide : 0 < 2) c (by norm_num : (0 : ℝ) < 1) xData
    a 1 α lam ?_ ?_ (fObj x₀)).mp hv
  · intro m
    fin_cases m <;> norm_num [α]
  · intro x k m _
    obtain ⟨hb0, hbN⟩ := binarySqDistInt_bounds x (xData k)
    have hdist0 : 0 ≤ binarySqDist x (xData k) := by
      rw [binarySqDist_eq_int]; exact_mod_cast hb0
    have hdist3 : binarySqDist x (xData k) ≤ 3 := by
      rw [binarySqDist_eq_int]; exact_mod_cast hbN
    have hcoeff : |reluCoeff c a k m| ≤ 2 := by
      have hs0 : (0 : Fin 2).succ = (1 : Fin 2).castSucc := rfl
      have hs1 : (1 : Fin 2).succ = Fin.last 2 := rfl
      fin_cases k <;> fin_cases m
      · change |reluCoeff c a 0 0| ≤ 2
        rw [reluCoeff_eq, hs0, extSlope_castSucc, extSlope_castSucc]; norm_num [c, a]
      · change |reluCoeff c a 0 1| ≤ 2
        rw [reluCoeff_eq, hs1, extSlope_last, extSlope_castSucc]; norm_num [c, a]
      · change |reluCoeff c a 1 0| ≤ 2
        rw [reluCoeff_eq, hs0, extSlope_castSucc, extSlope_castSucc]; norm_num [c, a]
      · change |reluCoeff c a 1 1| ≤ 2
        rw [reluCoeff_eq, hs1, extSlope_last, extSlope_castSucc]; norm_num [c, a]
    have hqabs : |binarySqDist x (xData k) / (2 * (1 : ℝ) ^ 2) - α m.succ| ≤ 3 := by
      fin_cases m <;> rw [abs_le] <;> norm_num [α] <;> constructor <;> linarith
    calc |reluCoeff c a k m * (binarySqDist x (xData k) / (2 * (1 : ℝ) ^ 2) - α m.succ)|
        = |reluCoeff c a k m| * |binarySqDist x (xData k) / (2 * (1 : ℝ) ^ 2) - α m.succ| :=
          abs_mul _ _
      _ ≤ 2 * 3 := mul_le_mul hcoeff hqabs (abs_nonneg _) (by norm_num)
      _ ≤ lam k m := by norm_num [lam]

/-- Joint non-vacuity witness for positive-weight tri-layer ReLU Neural Network QUBO
(`N = 2, K'' = 2`, non-zero weights and biases, mixed-sign pre-activations). -/
theorem witness_nn_nonvacuous :
    ∃ (c : Fin 2 → ℝ) (w : Fin 2 → Fin 2 → ℝ) (θ : Fin 2 → ℝ) (c₀ : ℝ),
      (∀ k, 0 < c k) ∧
      (∀ x : Fin 2 → Bool,
        IsGreatest (Set.range (nnPosQuboObj c w θ x)) (nnObj c w θ c₀ x - c₀)) ∧
      nnObj c w θ c₀ (fun _ ↦ true) ≠ nnObj c w θ c₀ (fun _ ↦ false) := by
  let c : Fin 2 → ℝ := ![3, 2]
  let w : Fin 2 → Fin 2 → ℝ := ![fun _ ↦ 2, fun i ↦ if i = 0 then -3 else 1]
  let θ : Fin 2 → ℝ := ![-1, 1]
  let c₀ : ℝ := 5
  have hcPos : ∀ k : Fin 2, 0 < c k := fun k ↦ by fin_cases k <;> norm_num [c]
  refine ⟨c, w, θ, c₀, hcPos,
    fun x ↦ nn_positive_exact_qubo c w θ c₀ (fun k ↦ (hcPos k).le) x, ?_⟩
  simp only [nnObj, bitVal, Fin.sum_univ_two, c, w, θ, c₀, Matrix.cons_val_zero,
    Matrix.cons_val_one, ↓reduceIte, Fin.one_eq_zero_iff]
  norm_num
  rw [relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
    relu_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
    relu_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

end Papers.arxiv_2506_08448
