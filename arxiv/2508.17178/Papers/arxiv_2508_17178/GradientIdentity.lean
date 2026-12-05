module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shipeng Li, Hengfei Ding, "A Relaxed
   Step-Ratio Constraint for Time-Fractional Cahn--Hilliard Equations: Analysis and
   Computation", arXiv:2508.17178, https://arxiv.org/abs/2508.17178v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17178.CaputoIdentities
public import Papers.arxiv_2508_17178.StepRatioConstraint
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Discrete Gradient Identity and Integral Bounds for L2 Caputo Kernels

This module establishes the general discrete gradient summation-by-parts identity and positive
definiteness of discrete convolution kernels (`arXiv:2508.17178v1`, Section 2), proves exact
interval-integral and quadratic-bubble representations and two-sided bounds for the L2 Caputo
kernels $c_{n-k}^{(n)}, d_{n-k}^{(n)}$, and deduces strict positivity of $d_{n-k}^{(n)}$,
$J_{n-k}^{(n)}$, and $\widetilde{c}_{n-k}^{(n)}$ together with interior column dominance of
$J_{n-k}^{(n)}$, all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17178.auxGradKernelA`,
  `Papers.arxiv_2508_17178.gradQuadY_nonneg`,
  `Papers.arxiv_2508_17178.gradQuadYR_nonneg`,
  `Papers.arxiv_2508_17178.discrete_gradient_identity`,
  `Papers.arxiv_2508_17178.discrete_gradient_pos_def`: general auxiliary gradient kernel
  $\mathbf{a}_m^{(n)}$, nonnegativity of the quadratic functionals $Y$ and $Y_R$, discrete
  gradient decomposition identity, and positive-definiteness lower bound.
* `Papers.arxiv_2508_17178.one_sub_splittingTheta_lower`,
  `Papers.arxiv_2508_17178.one_sub_splittingTheta_pos`,
  `Papers.arxiv_2508_17178.kernelC_eq_integral`,
  `Papers.arxiv_2508_17178.kernelD_eq_bubble_integral`,
  `Papers.arxiv_2508_17178.kernelD_interior_bounds`,
  `Papers.arxiv_2508_17178.kernelD_pos`: bounds on $1 - \theta(\alpha)$, interval-integral
  representations of $c_{n-k}^{(n)}$ and $d_{n-k}^{(n)}$, two-sided quadratic-bubble estimates,
  and strict positivity of $d_{n-k}^{(n)}$.
* `Papers.arxiv_2508_17178.kernelD_dominance_step`,
  `Papers.arxiv_2508_17178.auxKernelJ_pos`,
  `Papers.arxiv_2508_17178.kernelCTilde_pos`,
  `Papers.arxiv_2508_17178.auxKernelJ_dominance_interior`: strict positivity of $J_{n-k}^{(n)}$
  and $\widetilde{c}_{n-k}^{(n)}$, and interior column dominance of $d_{n-k}^{(n)}$ and
  $J_{n-k}^{(n)}$.

## Source correspondence

* `JCP.tex` (`arXiv:2508.17178v1`):
  * `\label{Le.2.4}` (L503--529): general discrete gradient structure, nonnegativity of $Y$ and
    $Y_R$, and positive definiteness of $\chi_{n-j}^{(n)}$.
  * `\label{Th.2.5}` (L533--549): positivity and interior column dominance of the auxiliary
    kernels $J_{n-k}^{(n)}$.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2508_17178

open MeasureTheory Set

/-! ### 1. General Discrete Gradient Structure and Positive Definiteness -/

/-- Auxiliary discrete gradient kernel $\mathbf{a}_0^{(n)} := (2 - \sigma_{\min}) \chi_0^{(n)}$
and $\mathbf{a}_m^{(n)} := \chi_m^{(n)}$ for $m \ge 1$. -/
def auxGradKernelA (σ_min : ℝ) (χ : ℕ → ℕ → ℝ) (n m : ℕ) : ℝ :=
  if m = 0 then (2 - σ_min) * χ n 0 else χ n m

/-- Definitional unfolding of `auxGradKernelA`. -/
theorem auxGradKernelA_def (σ_min : ℝ) (χ : ℕ → ℕ → ℝ) (n m : ℕ) :
    auxGradKernelA σ_min χ n m = if m = 0 then (2 - σ_min) * χ n 0 else χ n m := by
  rfl

@[simp, grind =]
theorem auxGradKernelA_zero (σ_min : ℝ) (χ : ℕ → ℕ → ℝ) (n : ℕ) :
    auxGradKernelA σ_min χ n 0 = (2 - σ_min) * χ n 0 := by
  rfl

@[simp]
theorem auxGradKernelA_of_pos (σ_min : ℝ) (χ : ℕ → ℕ → ℝ) (n : ℕ) {m : ℕ} (hm : 0 < m) :
    auxGradKernelA σ_min χ n m = χ n m := by
  have hm0 : m ≠ 0 := by omega
  simp [auxGradKernelA, hm0]

/-- Nonnegativity of the quadratic history functional $Y[\vec{\phi}_n] \ge 0$ under row
monotonicity $\mathbf{a}_{n-j-1}^{(n)} \ge \mathbf{a}_{n-j}^{(n)}$ ($1 \le j \le n - 1$) and
terminal nonnegativity $\mathbf{a}_{n-1}^{(n)} \ge 0$. -/
theorem gradQuadY_nonneg {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hmono : ∀ j, 1 ≤ j → j ≤ n - 1 → a n (n - j) ≤ a n (n - j - 1))
    (hpos : 1 ≤ n → 0 ≤ a n (n - 1)) (φ : ℕ → ℝ) :
    0 ≤ gradQuadY a φ n := by
  rw [gradQuadY_def]
  split_ifs with hn0
  · exact le_rfl
  · have hn1 : 1 ≤ n := by omega
    refine add_nonneg (Finset.sum_nonneg fun j hj ↦ ?_)
      (mul_nonneg (hpos hn1) (sq_nonneg _))
    rw [Finset.mem_Icc] at hj
    exact mul_nonneg (sub_nonneg.mpr (hmono j hj.1 hj.2)) (sq_nonneg _)

/-- Nonnegativity of the residual quadratic dissipation functional $Y_R[\vec{\phi}_n] \ge 0$ under
column dominance $\mathbf{a}_{n-2}^{(n-1)} \ge \mathbf{a}_{n-1}^{(n)}$ and discrete convexity
$\mathbf{a}_{n-j-2}^{(n-1)} - \mathbf{a}_{n-j-1}^{(n-1)} \ge
\mathbf{a}_{n-j-1}^{(n)} - \mathbf{a}_{n-j}^{(n)}$ ($1 \le j \le n - 2$). -/
theorem gradQuadYR_nonneg {a : ℕ → ℕ → ℝ} {n : ℕ}
    (hdom : 2 ≤ n → a n (n - 1) ≤ a (n - 1) (n - 2))
    (hconv : ∀ j, 1 ≤ j → j ≤ n - 2 →
      a n (n - j - 1) - a n (n - j) ≤ a (n - 1) (n - j - 2) - a (n - 1) (n - j - 1))
    (φ : ℕ → ℝ) :
    0 ≤ gradQuadYR a φ n := by
  rw [gradQuadYR_def]
  split_ifs with hn2
  · exact le_rfl
  · have hn_ge : 2 ≤ n := by omega
    refine add_nonneg (Finset.sum_nonneg fun j hj ↦ ?_)
      (mul_nonneg (sub_nonneg.mpr (hdom hn_ge)) (sq_nonneg _))
    rw [Finset.mem_Icc] at hj
    have hge := hconv j hj.1 hj.2
    exact mul_nonneg (by linarith) (sq_nonneg _)

private lemma sum_sub_telescope_aux (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 m, (f (m + 1 - j - 1) - f (m + 1 - j))) + f m = f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hreidx : (∑ j ∈ Finset.Icc 2 (k + 1), (f (k + 2 - j - 1) - f (k + 2 - j))) =
        ∑ i ∈ Finset.Icc 1 k, (f (k + 1 - i - 1) - f (k + 1 - i)) := by
      refine Finset.sum_nbij (· - 1) (fun j hj ↦ ?_) (fun i hi j hj hij ↦ ?_)
        (fun i hi ↦ ⟨i + 1, ?_, by dsimp⟩) (fun j hj ↦ ?_)
      · rw [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj; dsimp at hij; omega
      · simp only [Finset.mem_coe, Finset.mem_Icc] at hi ⊢; omega
      · rw [Finset.mem_Icc] at hj
        congr 2 <;> omega
    have h1 : k + 2 - 1 - 1 = k := by omega
    have h2 : k + 2 - 1 = k + 1 := by omega
    rw [h1, h2, hreidx]
    linarith [ih]

private lemma abel_sum_grad_aux (g φ : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 1 (n - 1),
        (g (n - j - 1) - g (n - j)) * (∑ l ∈ Finset.Icc (j + 1) n, φ l)) +
      g (n - 1) * (∑ l ∈ Finset.Icc 1 n, φ l) =
      ∑ j ∈ Finset.Icc 1 n, g (n - j) * φ j := by
  set S : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.Icc k n, φ l
  have hS_step : ∀ j, 1 ≤ j → j ≤ n → S j - S (j + 1) = φ j := fun j _ hjn ↦ by
    simp only [S]
    have hsplit : Finset.Icc j n = insert j (Finset.Icc (j + 1) n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring
  have hS_end : S (n + 1) = 0 := by
    simp only [S]
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have h1 : (∑ j ∈ Finset.Icc 1 (n - 1), g (n - j - 1) * S (j + 1)) + g (n - 1) * S 1 =
      ∑ j ∈ Finset.Icc 1 n, g (n - j) * S j := by
    have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
    congr 1
    refine Finset.sum_nbij (· + 1) (fun j hj ↦ ?_) (fun i _ j _ hij ↦ by dsimp at hij; omega)
      (fun k hk ↦ ⟨k - 1, ?_, ?_⟩) (fun j hj ↦ ?_)
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega
    · rw [Finset.mem_Icc] at hj
      have hidx : n - j - 1 = n - (j + 1) := by omega
      rw [hidx]
  have h2 : (∑ j ∈ Finset.Icc 1 (n - 1), g (n - j) * S (j + 1)) =
      ∑ j ∈ Finset.Icc 1 n, g (n - j) * S (j + 1) := by
    have heq : n = (n - 1) + 1 := by omega
    conv_rhs => rw [heq, Finset.sum_Icc_succ_top (by omega)]
    rw [← heq, hS_end, mul_zero, add_zero]
  have hsub : (∑ j ∈ Finset.Icc 1 (n - 1), (g (n - j - 1) - g (n - j)) * S (j + 1)) +
      g (n - 1) * S 1 =
      (∑ j ∈ Finset.Icc 1 n, g (n - j) * S j) -
        ∑ j ∈ Finset.Icc 1 n, g (n - j) * S (j + 1) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith [h1, h2]
  rw [hsub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  rw [← mul_sub, hS_step j hj.1 hj.2]

/-- General discrete gradient decomposition identity for any real parameter $\sigma_{\min}$,
kernel $\chi$, and sequence $\phi$ at step $n \ge 1$. -/
theorem discrete_gradient_identity (σ_min : ℝ) (χ : ℕ → ℕ → ℝ) (φ : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    2 * φ n * (∑ j ∈ Finset.Icc 1 n, χ n (n - j) * φ j) =
      gradQuadY (auxGradKernelA σ_min χ) φ n -
        gradQuadY (auxGradKernelA σ_min χ) φ (n - 1) +
        σ_min * χ n 0 * (φ n) ^ 2 +
        gradQuadYR (auxGradKernelA σ_min χ) φ n := by
  set a := auxGradKernelA σ_min χ
  rcases eq_or_lt_of_le hn with rfl | hn_gt
  · simp [gradQuadY_def, gradQuadYR_def, a, auxGradKernelA_def]
    ring
  · have hn2 : 2 ≤ n := by omega
    have hn0 : n ≠ 0 := by omega
    have hnm1_0 : n - 1 ≠ 0 := by omega
    have hn_lt2 : ¬ n < 2 := by omega
    set S : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.Icc k n, φ l
    set T_sum : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.Icc k (n - 1), φ l
    have hST : ∀ k, 1 ≤ k → k ≤ n → S k = T_sum k + φ n := fun k _ hkn ↦ by
      simp only [S, T_sum]
      rcases eq_or_lt_of_le hkn with rfl | hlt
      · rw [Finset.Icc_self, Finset.Icc_eq_empty (by omega), Finset.sum_singleton,
          Finset.sum_empty, zero_add]
      · have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn_eq, Finset.sum_Icc_succ_top (by omega)]
        rw [← hn_eq]
    have hsq_diff : ∀ k, 1 ≤ k → k ≤ n →
        S k ^ 2 - T_sum k ^ 2 = 2 * φ n * S k - (φ n) ^ 2 := fun k hk1 hkn ↦ by
      have hk := hST k hk1 hkn
      have hTk : T_sum k = S k - φ n := by linarith
      rw [hTk]; ring
    have hTn : T_sum n = 0 := by
      simp only [T_sum]
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hY_n : gradQuadY a φ n =
        (∑ j ∈ Finset.Icc 1 (n - 1), (a n (n - j - 1) - a n (n - j)) * S (j + 1) ^ 2) +
          a n (n - 1) * S 1 ^ 2 := by
      rw [gradQuadY_def]; simp only [hn0, ↓reduceIte]; rfl
    have hY_prev : gradQuadY a φ (n - 1) - gradQuadYR a φ n =
        (∑ j ∈ Finset.Icc 1 (n - 1), (a n (n - j - 1) - a n (n - j)) * T_sum (j + 1) ^ 2) +
          a n (n - 1) * T_sum 1 ^ 2 := by
      rw [gradQuadY_def, gradQuadYR_def]
      simp only [hnm1_0, hn_lt2, ↓reduceIte]
      have hidx_sum : (∑ j ∈ Finset.Icc 1 (n - 1 - 1),
            (a (n - 1) (n - 1 - j - 1) - a (n - 1) (n - 1 - j)) *
              (∑ l ∈ Finset.Icc (j + 1) (n - 1), φ l) ^ 2) =
          ∑ j ∈ Finset.Icc 1 (n - 2),
            (a (n - 1) (n - j - 2) - a (n - 1) (n - j - 1)) * T_sum (j + 1) ^ 2 := by
        have hsub : n - 1 - 1 = n - 2 := by omega
        rw [hsub]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1 : n - 1 - j - 1 = n - j - 2 := by omega
        have h2 : n - 1 - j = n - j - 1 := by omega
        rw [h1, h2]
      have hnm1_sub : n - 1 - 1 = n - 2 := by omega
      rw [hidx_sum]
      conv_lhs =>
        arg 1; arg 2; rw [hnm1_sub]
      change ((∑ j ∈ Finset.Icc 1 (n - 2),
            (a (n - 1) (n - j - 2) - a (n - 1) (n - j - 1)) * T_sum (j + 1) ^ 2) +
          a (n - 1) (n - 2) * T_sum 1 ^ 2) -
        ((∑ j ∈ Finset.Icc 1 (n - 2),
            (a (n - 1) (n - j - 2) - a (n - 1) (n - j - 1) - a n (n - j - 1) + a n (n - j)) *
              T_sum (j + 1) ^ 2) +
          (a (n - 1) (n - 2) - a n (n - 1)) * T_sum 1 ^ 2) = _
      have hcomb : (∑ j ∈ Finset.Icc 1 (n - 2),
            (a (n - 1) (n - j - 2) - a (n - 1) (n - j - 1)) * T_sum (j + 1) ^ 2) -
          (∑ j ∈ Finset.Icc 1 (n - 2),
            (a (n - 1) (n - j - 2) - a (n - 1) (n - j - 1) - a n (n - j - 1) + a n (n - j)) *
              T_sum (j + 1) ^ 2) =
          ∑ j ∈ Finset.Icc 1 (n - 2),
            (a n (n - j - 1) - a n (n - j)) * T_sum (j + 1) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hext : (∑ j ∈ Finset.Icc 1 (n - 1),
            (a n (n - j - 1) - a n (n - j)) * T_sum (j + 1) ^ 2) =
          ∑ j ∈ Finset.Icc 1 (n - 2),
            (a n (n - j - 1) - a n (n - j)) * T_sum (j + 1) ^ 2 := by
        have heq : n - 1 = (n - 2) + 1 := by omega
        conv_lhs => rw [heq, Finset.sum_Icc_succ_top (by omega)]
        have htop : (n - 2) + 1 + 1 = n := by omega
        rw [htop, hTn, sq, mul_zero, mul_zero, add_zero]
      rw [hext]
      linarith [hcomb]
    have hdiff_all : gradQuadY a φ n - gradQuadY a φ (n - 1) + gradQuadYR a φ n =
        2 * φ n * ((∑ j ∈ Finset.Icc 1 (n - 1),
            (a n (n - j - 1) - a n (n - j)) * S (j + 1)) + a n (n - 1) * S 1) -
          ((∑ j ∈ Finset.Icc 1 (n - 1), (a n (n - j - 1) - a n (n - j))) + a n (n - 1)) *
            (φ n) ^ 2 := by
      have hsub_main : gradQuadY a φ n - (gradQuadY a φ (n - 1) - gradQuadYR a φ n) =
          (∑ j ∈ Finset.Icc 1 (n - 1),
              (a n (n - j - 1) - a n (n - j)) * (S (j + 1) ^ 2 - T_sum (j + 1) ^ 2)) +
            a n (n - 1) * (S 1 ^ 2 - T_sum 1 ^ 2) := by
        rw [hY_n, hY_prev]
        have hsum_sub : (∑ j ∈ Finset.Icc 1 (n - 1),
              (a n (n - j - 1) - a n (n - j)) * S (j + 1) ^ 2) -
            (∑ j ∈ Finset.Icc 1 (n - 1),
              (a n (n - j - 1) - a n (n - j)) * T_sum (j + 1) ^ 2) =
            ∑ j ∈ Finset.Icc 1 (n - 1),
              (a n (n - j - 1) - a n (n - j)) * (S (j + 1) ^ 2 - T_sum (j + 1) ^ 2) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        linarith [hsum_sub]
      have h1_sq := hsq_diff 1 le_rfl (by omega)
      have hj_sq : (∑ j ∈ Finset.Icc 1 (n - 1),
            (a n (n - j - 1) - a n (n - j)) * (S (j + 1) ^ 2 - T_sum (j + 1) ^ 2)) =
          2 * φ n * (∑ j ∈ Finset.Icc 1 (n - 1),
              (a n (n - j - 1) - a n (n - j)) * S (j + 1)) -
            (∑ j ∈ Finset.Icc 1 (n - 1), (a n (n - j - 1) - a n (n - j))) * (φ n) ^ 2 := by
        trans ∑ j ∈ Finset.Icc 1 (n - 1),
            ((a n (n - j - 1) - a n (n - j)) * (2 * φ n * S (j + 1)) -
              (a n (n - j - 1) - a n (n - j)) * (φ n) ^ 2)
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [hsq_diff (j + 1) (by omega) (by omega)]
          ring
        · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      calc
        gradQuadY a φ n - gradQuadY a φ (n - 1) + gradQuadYR a φ n
            = gradQuadY a φ n - (gradQuadY a φ (n - 1) - gradQuadYR a φ n) := by ring
        _ = (∑ j ∈ Finset.Icc 1 (n - 1),
              (a n (n - j - 1) - a n (n - j)) * (S (j + 1) ^ 2 - T_sum (j + 1) ^ 2)) +
              a n (n - 1) * (S 1 ^ 2 - T_sum 1 ^ 2) := hsub_main
        _ = _ := by rw [hj_sq, h1_sq]; ring
    have htele : (∑ j ∈ Finset.Icc 1 (n - 1), (a n (n - j - 1) - a n (n - j))) +
        a n (n - 1) = a n 0 := by
      have hm := sum_sub_telescope_aux (a n) (n - 1)
      have hnp : n - 1 + 1 = n := by omega
      rwa [hnp] at hm
    have habel := abel_sum_grad_aux (a n) φ hn2
    rw [htele, habel] at hdiff_all
    have hsplit_a : (∑ j ∈ Finset.Icc 1 n, a n (n - j) * φ j) =
        (∑ j ∈ Finset.Icc 1 (n - 1), χ n (n - j) * φ j) + (2 - σ_min) * χ n 0 * φ n := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, Finset.sum_Icc_succ_top (by omega)]
      rw [← hn_eq, Nat.sub_self]
      have ha0 : a n 0 = (2 - σ_min) * χ n 0 := by simp [a]
      rw [ha0]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hpos : 0 < n - j := by omega
      simp [a, auxGradKernelA_of_pos _ _ _ hpos]
    have hsplit_chi : (∑ j ∈ Finset.Icc 1 n, χ n (n - j) * φ j) =
        (∑ j ∈ Finset.Icc 1 (n - 1), χ n (n - j) * φ j) + χ n 0 * φ n := by
      have hn_eq : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn_eq, Finset.sum_Icc_succ_top (by omega)]
      rw [← hn_eq, Nat.sub_self]
    have ha0 : a n 0 = (2 - σ_min) * χ n 0 := by simp [a]
    rw [hsplit_a, ha0] at hdiff_all
    rw [hsplit_chi]
    linarith [hdiff_all, show 2 * φ n * ((∑ j ∈ Finset.Icc 1 (n - 1), χ n (n - j) * φ j) +
        (2 - σ_min) * χ n 0 * φ n) - (2 - σ_min) * χ n 0 * (φ n) ^ 2 +
        σ_min * χ n 0 * (φ n) ^ 2 =
        2 * φ n * ((∑ j ∈ Finset.Icc 1 (n - 1), χ n (n - j) * φ j) + χ n 0 * φ n) by ring]

/-- Positive-definiteness lower bound for discrete convolution kernels satisfying column
dominance and discrete convexity across steps $1 \le k \le n$. -/
theorem discrete_gradient_pos_def {σ_min : ℝ} {χ : ℕ → ℕ → ℝ} {n : ℕ}
    (hdom : ∀ k j, 2 ≤ k → k ≤ n → 1 ≤ j → j ≤ k - 1 →
      auxGradKernelA σ_min χ k (k - j) ≤ auxGradKernelA σ_min χ (k - 1) (k - j - 1))
    (hconv : ∀ k j, 3 ≤ k → k ≤ n → 1 ≤ j → j ≤ k - 2 →
      auxGradKernelA σ_min χ k (k - j - 1) - auxGradKernelA σ_min χ k (k - j) ≤
        auxGradKernelA σ_min χ (k - 1) (k - j - 2) -
          auxGradKernelA σ_min χ (k - 1) (k - j - 1))
    (φ : ℕ → ℝ) :
    2 * ∑ k ∈ Finset.Icc 1 n, φ k * (∑ j ∈ Finset.Icc 1 k, χ k (k - j) * φ j) ≥
      gradQuadY (auxGradKernelA σ_min χ) φ n +
        σ_min * ∑ k ∈ Finset.Icc 1 n, χ k 0 * (φ k) ^ 2 := by
  set a := auxGradKernelA σ_min χ
  have hsum_id : 2 * (∑ k ∈ Finset.Icc 1 n, φ k * (∑ j ∈ Finset.Icc 1 k, χ k (k - j) * φ j)) =
      (∑ k ∈ Finset.Icc 1 n, (gradQuadY a φ k - gradQuadY a φ (k - 1))) +
        σ_min * (∑ k ∈ Finset.Icc 1 n, χ k 0 * (φ k) ^ 2) +
        ∑ k ∈ Finset.Icc 1 n, gradQuadYR a φ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hid := discrete_gradient_identity σ_min χ φ hk.1
    dsimp only [a]
    linarith
  have htele : (∑ k ∈ Finset.Icc 1 n, (gradQuadY a φ k - gradQuadY a φ (k - 1))) =
      gradQuadY a φ n := by
    clear hsum_id hdom hconv
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
      simp only [Nat.add_sub_cancel]
      rcases m with _ | m'
      · simp
      · linarith [ih]
  have hYR_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 n, gradQuadYR a φ k := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    refine gradQuadYR_nonneg (fun hk2 ↦ ?_) (fun j hj1 hj2 ↦ ?_) φ
    · have h1 := hdom k 1 hk2 hk.2 le_rfl (by omega)
      have hs : k - 1 - 1 = k - 2 := by omega
      rwa [hs] at h1
    · exact hconv k j (by omega) hk.2 hj1 hj2
  linarith

/-! ### 2. Integral Representations, Bounds, and Positivity of L2 Kernels -/

section KernelIntegrals

variable {N : ℕ} {T : ℝ}

private lemma integral_eq_sub_of_hasDerivAt_Icc {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt F (f x) x) (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) = F b - F a := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [hu])
    (hf.intervalIntegrable_of_Icc hab)

private lemma gamma_two_sub_eq {α : ℝ} (hα1 : α < 1) :
    Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
  have h1 : 0 < 1 - α := by linarith
  rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1.ne']

private lemma gamma_three_sub_eq {α : ℝ} (hα1 : α < 1) :
    Real.Gamma (3 - α) = (2 - α) * (1 - α) * Real.Gamma (1 - α) := by
  have h2 : 0 < 2 - α := by linarith
  rw [show (3 : ℝ) - α = (2 - α) + 1 by ring, Real.Gamma_add_one h2.ne',
    gamma_two_sub_eq hα1, mul_assoc]

private lemma two_rpow_one_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (2 : ℝ) ^ (1 - α) ≤ 2 - α := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := α) (w₂ := 1 - α) (p₁ := 1) (p₂ := 2)
    hα0.le (by linarith) (by positivity) (by positivity) (by ring)
  rw [Real.one_rpow, one_mul] at h
  linarith

/-- Lower bound $(2 - \alpha)(1 - \alpha) < 2(2 - \alpha)(1 - \theta(\alpha))$ for
$\alpha \in (0, 1)$. -/
theorem one_sub_splittingTheta_lower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (2 - α) * (1 - α) < 2 * (2 - α) * (1 - splittingTheta α) := by
  have h2pow := two_rpow_one_sub_le hα0 hα1
  have hnum_le : (2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2 ≤ α * (1 + α) * (1 - α) := by
    have hmul := mul_le_mul_of_nonneg_right h2pow (sq_nonneg α)
    linarith
  have hnum_pos : 0 < (2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2 :=
    splittingTheta_num_pos hα0 hα1
  have hrb : (5 : ℝ) < 1 + rhoBar := by rw [rhoBar_def]; norm_num
  have hdiv_lt : ((2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) / (1 + rhoBar) <
      (2 / 5 : ℝ) * α * (1 - α) := by
    calc
      ((2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) / (1 + rhoBar)
          < ((2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) / 5 :=
            div_lt_div_of_pos_left hnum_pos (by positivity) hrb
      _ ≤ (α * (1 + α) * (1 - α)) / 5 := by gcongr
      _ < ((2 / 5 : ℝ) * α * (1 - α)) := by nlinarith
  have htheta : 2 * (2 - α) * (1 - splittingTheta α) =
      2 * (1 - α) - ((2 : ℝ) ^ (1 - α) * α ^ 2 + α - 2 * α ^ 2) / (1 + rhoBar) := by
    rw [splittingTheta_def]
    have h2α : 2 - α ≠ 0 := by linarith
    have h1rb : 1 + rhoBar ≠ 0 := by linarith
    field_simp [h2α, h1rb]
    ring
  rw [htheta]
  nlinarith

/-- Strict positivity $1 - \theta(\alpha) > 0$ for $\alpha \in (0, 1)$. -/
theorem one_sub_splittingTheta_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < 1 - splittingTheta α := by
  have h := one_sub_splittingTheta_lower hα0 hα1
  have hpos : 0 < (2 - α) * (1 - α) := mul_pos (by linarith) (by linarith)
  exact pos_of_mul_pos_right (hpos.trans h) (by linarith)

private lemma hasDerivAt_sub_rpow {T_val p s : ℝ} (hs : s < T_val) :
    HasDerivAt (fun x ↦ (T_val - x) ^ p) (-p * (T_val - s) ^ (p - 1)) s := by
  have hpos : 0 < T_val - s := sub_pos.mpr hs
  have hsub : HasDerivAt (fun x ↦ T_val - x) (-1) s :=
    ((hasDerivAt_const s T_val).fun_sub (hasDerivAt_id' s)).congr_deriv (by ring)
  exact (hsub.rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)

private lemma continuousOn_sub_rpow_Icc {T_val a b : ℝ} (p : ℝ) (hb : b < T_val) :
    ContinuousOn (fun x ↦ (T_val - x) ^ p) (Icc a b) :=
  fun _ hx ↦ (hasDerivAt_sub_rpow (hx.2.trans_lt hb)).continuousAt.continuousWithinAt

private lemma integral_sub_rpow_eq {T_val a b α : ℝ} (hab : a ≤ b) (hb : b < T_val)
    (hα1 : α < 1) :
    (∫ s in a..b, (T_val - s) ^ (-α)) =
      ((T_val - a) ^ (1 - α) - (T_val - b) ^ (1 - α)) / (1 - α) := by
  have h1α : 1 - α ≠ 0 := by linarith
  let F : ℝ → ℝ := fun s ↦ -(T_val - s) ^ (1 - α) / (1 - α)
  have hd : ∀ s ∈ Icc a b, HasDerivAt F ((T_val - s) ^ (-α)) s := fun s hs ↦ by
    have hr := hasDerivAt_sub_rpow (p := 1 - α) (hs.2.trans_lt hb)
    have hexp : 1 - α - 1 = -α := by ring
    rw [hexp] at hr
    exact (hr.fun_neg.div_const (1 - α)).congr_deriv (by field_simp [h1α])
  rw [integral_eq_sub_of_hasDerivAt_Icc hab hd (continuousOn_sub_rpow_Icc (-α) hb)]
  simp only [F]; ring

/-- Interval-integral representation of $c_{n-k}^{(n)}$ on $[t_{k-1}, t_k]$ for interior indices
$1 \le k \le n - 1$ and $\alpha < 1$. -/
theorem kernelC_eq_integral (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    kernelC M α n (n - k) =
      (1 / (M.step k * Real.Gamma (1 - α))) *
        ∫ s in (M.t (k - 1))..(M.t k), (M.t n - s) ^ (-α) := by
  have hab : M.t (k - 1) ≤ M.t k := M.strictMono_t.monotone (by omega)
  have hb : M.t k < M.t n := M.strictMono_t (by omega)
  rw [kernelC_sub_apply M α hk1 (by omega), integral_sub_rpow_eq hab hb hα1,
    gamma_two_sub_eq hα1]
  have h1α : 1 - α ≠ 0 := by linarith
  have hstep : M.step k ≠ 0 := M.step_ne_zero hk1
  have hgam : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [h1α, hstep, hgam]

private lemma integral_linear_sub_rpow_eq {T_val a b α : ℝ} (hab : a ≤ b) (hb : b < T_val)
    (hα1 : α < 1) :
    (∫ s in a..b, (2 * s - a - b) * (T_val - s) ^ (-α)) =
      2 * ((T_val - a) ^ (2 - α) - (T_val - b) ^ (2 - α)) / ((2 - α) * (1 - α)) -
        (b - a) * ((T_val - a) ^ (1 - α) + (T_val - b) ^ (1 - α)) / (1 - α) := by
  have h1α : 1 - α ≠ 0 := by linarith
  have h2α : 2 - α ≠ 0 := by linarith
  let F : ℝ → ℝ := fun s ↦
    -2 * (T_val - s) ^ (2 - α) / ((2 - α) * (1 - α)) -
      (2 * s - a - b) * (T_val - s) ^ (1 - α) / (1 - α)
  have hd : ∀ s ∈ Icc a b, HasDerivAt F ((2 * s - a - b) * (T_val - s) ^ (-α)) s := fun s hs ↦ by
    have hlt : s < T_val := hs.2.trans_lt hb
    have hr2 := hasDerivAt_sub_rpow (p := 2 - α) hlt
    have hr1 := hasDerivAt_sub_rpow (p := 1 - α) hlt
    rw [show 2 - α - 1 = 1 - α by ring] at hr2
    rw [show 1 - α - 1 = -α by ring] at hr1
    have hlin : HasDerivAt (fun x ↦ 2 * x - a - b) 2 s :=
      ((((hasDerivAt_id' s).const_mul 2).fun_sub (hasDerivAt_const s a)).fun_sub
        (hasDerivAt_const s b)).congr_deriv (by ring)
    have ht1 := (hr2.const_mul (-2)).div_const ((2 - α) * (1 - α))
    have ht2 := (hlin.fun_mul hr1).div_const (1 - α)
    exact (ht1.fun_sub ht2).congr_deriv (by field_simp [h1α, h2α]; ring)
  have hcont : ContinuousOn (fun s ↦ (2 * s - a - b) * (T_val - s) ^ (-α)) (Icc a b) :=
    (((continuousOn_id.const_mul 2).sub continuousOn_const).sub continuousOn_const).mul
      (continuousOn_sub_rpow_Icc (-α) hb)
  rw [integral_eq_sub_of_hasDerivAt_Icc hab hd hcont]
  simp only [F]; ring

private lemma integral_bubble_sub_rpow_eq {T_val a b α : ℝ} (hab : a ≤ b) (hb : b < T_val)
    (hα1 : α < 1) :
    α * (∫ s in a..b, (s - a) * (b - s) * (T_val - s) ^ (-α - 1)) =
      2 * ((T_val - a) ^ (2 - α) - (T_val - b) ^ (2 - α)) / ((2 - α) * (1 - α)) -
        (b - a) * ((T_val - a) ^ (1 - α) + (T_val - b) ^ (1 - α)) / (1 - α) := by
  let B : ℝ → ℝ := fun s ↦ (s - a) * (b - s) * (T_val - s) ^ (-α)
  have hd : ∀ s ∈ Icc a b, HasDerivAt B
      (-(2 * s - a - b) * (T_val - s) ^ (-α) +
        α * ((s - a) * (b - s) * (T_val - s) ^ (-α - 1))) s := fun s hs ↦ by
    have hlt : s < T_val := hs.2.trans_lt hb
    have hquad : HasDerivAt (fun x ↦ (x - a) * (b - x)) (-(2 * s - a - b)) s :=
      (((hasDerivAt_id' s).fun_sub (hasDerivAt_const s a)).fun_mul
        ((hasDerivAt_const s b).fun_sub (hasDerivAt_id' s))).congr_deriv (by ring)
    have hr := hasDerivAt_sub_rpow (p := -α) hlt
    exact (hquad.fun_mul hr).congr_deriv (by ring)
  have hc1 : ContinuousOn (fun s ↦ -(2 * s - a - b) * (T_val - s) ^ (-α)) (Icc a b) :=
    ((((continuousOn_id.const_mul 2).sub continuousOn_const).sub continuousOn_const).neg).mul
      (continuousOn_sub_rpow_Icc (-α) hb)
  have hc2 : ContinuousOn (fun s ↦ α * ((s - a) * (b - s) * (T_val - s) ^ (-α - 1)))
      (Icc a b) :=
    continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).mul (continuousOn_sub_rpow_Icc (-α - 1) hb))
  have hint := integral_eq_sub_of_hasDerivAt_Icc hab hd (hc1.add hc2)
  have hB : B b - B a = 0 := by simp [B]
  rw [hB, intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc hab)
    (hc2.intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul] at hint
  have hneg : (∫ s in a..b, -(2 * s - a - b) * (T_val - s) ^ (-α)) =
      -(∫ s in a..b, (2 * s - a - b) * (T_val - s) ^ (-α)) := by
    simp_rw [neg_mul, intervalIntegral.integral_neg]
  rw [hneg, integral_linear_sub_rpow_eq hab hb hα1] at hint
  linarith

private lemma kernelD_eq_linear_integral (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    kernelD M α n (n - k) =
      (1 / (M.step k ^ 2 * Real.Gamma (1 - α))) *
        ∫ s in (M.t (k - 1))..(M.t k), (2 * s - M.t (k - 1) - M.t k) * (M.t n - s) ^ (-α) := by
  have hab : M.t (k - 1) ≤ M.t k := M.strictMono_t.monotone (by omega)
  have hb : M.t k < M.t n := M.strictMono_t (by omega)
  rw [kernelD_sub_apply M α hk1 (by omega), integral_linear_sub_rpow_eq hab hb hα1,
    gamma_two_sub_eq hα1, gamma_three_sub_eq hα1, ← M.step_of_one_le hk1]
  have h1α : 1 - α ≠ 0 := by linarith
  have h2α : 2 - α ≠ 0 := by linarith
  have hstep : M.step k ≠ 0 := M.step_ne_zero hk1
  have hgam : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [h1α, h2α, hstep, hgam]

/-- Quadratic-bubble interval-integral representation of $d_{n-k}^{(n)}$ on $[t_{k-1}, t_k]$ for
interior indices $1 \le k \le n - 1$ and $\alpha < 1$. -/
theorem kernelD_eq_bubble_integral (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    kernelD M α n (n - k) =
      (α / (M.step k ^ 2 * Real.Gamma (1 - α))) *
        ∫ s in (M.t (k - 1))..(M.t k),
          (s - M.t (k - 1)) * (M.t k - s) * (M.t n - s) ^ (-α - 1) := by
  have hab : M.t (k - 1) ≤ M.t k := M.strictMono_t.monotone (by omega)
  have hb : M.t k < M.t n := M.strictMono_t (by omega)
  have h_eq : (∫ s in (M.t (k - 1))..(M.t k),
        (2 * s - M.t (k - 1) - M.t k) * (M.t n - s) ^ (-α)) =
      α * ∫ s in (M.t (k - 1))..(M.t k),
        (s - M.t (k - 1)) * (M.t k - s) * (M.t n - s) ^ (-α - 1) :=
    (integral_linear_sub_rpow_eq hab hb hα1).trans (integral_bubble_sub_rpow_eq hab hb hα1).symm
  rw [kernelD_eq_linear_integral M hα1 hk1 hkn, h_eq]
  ring

private lemma integral_bubble_eq_cube_div_six {a b : ℝ} (hab : a ≤ b) :
    (∫ s in a..b, (s - a) * (b - s)) = (b - a) ^ 3 / 6 := by
  let F : ℝ → ℝ := fun s ↦ -(s - a) ^ 3 / 3 + (b - a) * (s - a) ^ 2 / 2
  have hd : ∀ s ∈ Icc a b, HasDerivAt F ((s - a) * (b - s)) s := fun s _ ↦ by
    have hsub : HasDerivAt (fun x ↦ x - a) 1 s :=
      ((hasDerivAt_id' s).fun_sub (hasDerivAt_const s a)).congr_deriv (by ring)
    exact (((hsub.pow 3).fun_neg.div_const 3).fun_add
      (((hsub.pow 2).const_mul (b - a)).div_const 2)).congr_deriv (by ring)
  have hc : ContinuousOn (fun s ↦ (s - a) * (b - s)) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)
  rw [integral_eq_sub_of_hasDerivAt_Icc hab hd hc]
  simp only [F]; ring

/-- Two-sided quadratic-bubble integral bounds on $d_{n-k}^{(n)}$ for interior indices
$1 \le k \le n - 1$ and $\alpha \in (0, 1)$. -/
theorem kernelD_interior_bounds (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (α * M.step k / (6 * Real.Gamma (1 - α))) * (M.t n - M.t (k - 1)) ^ (-α - 1) ≤
        kernelD M α n (n - k) ∧
      kernelD M α n (n - k) ≤
        (α * M.step k / (6 * Real.Gamma (1 - α))) * (M.t n - M.t k) ^ (-α - 1) := by
  rw [kernelD_eq_bubble_integral M hα1 hk1 hkn]
  set a := M.t (k - 1)
  set b := M.t k
  have hab : a ≤ b := M.strictMono_t.monotone (by omega)
  have hb : b < M.t n := M.strictMono_t (by omega)
  have hstep_eq : b - a = M.step k := (M.step_of_one_le hk1).symm
  have hstep_pos : 0 < M.step k := M.step_pos hk1
  have hgam_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpref_nonneg : 0 ≤ α / (M.step k ^ 2 * Real.Gamma (1 - α)) := by positivity
  have hc_mid : ContinuousOn (fun s ↦ (s - a) * (b - s) * (M.t n - s) ^ (-α - 1)) (Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).mul
      (continuousOn_sub_rpow_Icc (-α - 1) hb)
  have hc_bub : ContinuousOn (fun s ↦ (s - a) * (b - s)) (Icc a b) :=
    (continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)
  have hlo : (M.t n - a) ^ (-α - 1) * (∫ s in a..b, (s - a) * (b - s)) ≤
      ∫ s in a..b, (s - a) * (b - s) * (M.t n - s) ^ (-α - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab
      ((hc_bub.const_mul _).intervalIntegrable_of_Icc hab)
      (hc_mid.intervalIntegrable_of_Icc hab) fun s hs ↦ ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2))
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hs.2.trans_lt hb)) (by linarith [hs.1])
      (by linarith)
  have hhi : (∫ s in a..b, (s - a) * (b - s) * (M.t n - s) ^ (-α - 1)) ≤
      (M.t n - b) ^ (-α - 1) * ∫ s in a..b, (s - a) * (b - s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hab (hc_mid.intervalIntegrable_of_Icc hab)
      ((hc_bub.const_mul _).intervalIntegrable_of_Icc hab) fun s hs ↦ ?_
    rw [mul_comm ((M.t n - b) ^ (-α - 1))]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2))
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hb) (by linarith [hs.2]) (by linarith)
  rw [integral_bubble_eq_cube_div_six hab, hstep_eq] at hlo hhi
  constructor
  · have hm := mul_le_mul_of_nonneg_left hlo hpref_nonneg
    calc
      (α * M.step k / (6 * Real.Gamma (1 - α))) * (M.t n - a) ^ (-α - 1)
          = (α / (M.step k ^ 2 * Real.Gamma (1 - α))) *
              ((M.t n - a) ^ (-α - 1) * (M.step k ^ 3 / 6)) := by
            field_simp [hstep_pos.ne', hgam_pos.ne']
      _ ≤ _ := hm
  · have hm := mul_le_mul_of_nonneg_left hhi hpref_nonneg
    refine hm.trans_eq ?_
    field_simp [hstep_pos.ne', hgam_pos.ne']

/-- Strict positivity $d_{n-k}^{(n)} > 0$ for all $1 \le k \le n$ and $\alpha \in (0, 1)$. -/
theorem kernelD_pos (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < kernelD M α n (n - k) := by
  rcases eq_or_lt_of_le hkn with hkn_eq | hlt
  · subst hkn_eq
    rw [Nat.sub_self, kernelD_zero_apply M hn hα1]
    have hstep : 0 < M.step k := M.step_pos hk1
    have hgam : 0 < Real.Gamma (3 - α) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  · have hlo := (kernelD_interior_bounds M hα0 hα1 (n := n) hk1 (by omega)).1
    have hstep : 0 < M.step k := M.step_pos hk1
    have hgam : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hdiff : 0 < M.t n - M.t (k - 1) := sub_pos.mpr (M.strictMono_t (by omega))
    exact lt_of_lt_of_le (by positivity) hlo

/-- Columnwise monotonicity $d_{n-k}^{(n)} \le d_{n-1-k}^{(n-1)}$ of the quadratic correction
kernel for $1 \le k \le n - 2$ ($n \ge 3$) and $\alpha \in (0, 1)$. -/
theorem kernelD_dominance_step (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    kernelD M α n (n - k) ≤ kernelD M α (n - 1) (n - 1 - k) := by
  rw [kernelD_eq_bubble_integral M hα1 (n := n) hk1 (by omega),
    kernelD_eq_bubble_integral M hα1 (n := n - 1) hk1 (by omega)]
  set a := M.t (k - 1)
  set b := M.t k
  have hab : a ≤ b := M.strictMono_t.monotone (by omega)
  have hb1 : b < M.t (n - 1) := M.strictMono_t (by omega)
  have hb2 : b < M.t n := M.strictMono_t (by omega)
  have htn : M.t (n - 1) ≤ M.t n := M.strictMono_t.monotone (by omega)
  have hstep : 0 < M.step k := M.step_pos hk1
  have hgam : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hc_lhs : ContinuousOn (fun s ↦ (s - a) * (b - s) * (M.t n - s) ^ (-α - 1)) (Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).mul
      (continuousOn_sub_rpow_Icc (-α - 1) hb2)
  have hc_rhs : ContinuousOn (fun s ↦ (s - a) * (b - s) * (M.t (n - 1) - s) ^ (-α - 1))
      (Icc a b) :=
    ((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).mul
      (continuousOn_sub_rpow_Icc (-α - 1) hb1)
  refine intervalIntegral.integral_mono_on hab (hc_lhs.intervalIntegrable_of_Icc hab)
    (hc_rhs.intervalIntegrable_of_Icc hab) fun s hs ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2))
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hs.2.trans_lt hb1)) (by linarith) (by linarith)

private lemma kernelC_sub_div_kernelD_eq (M : TemporalMesh N T) {α : ℝ} (hα1 : α < 1)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    kernelC M α n (n - k) - kernelD M α n (n - k) / (1 + M.ratio (k + 1)) =
      (1 / (M.step k * Real.Gamma (1 - α))) *
        ∫ s in (M.t (k - 1))..(M.t k),
          ((M.t (k + 1) + M.t k - 2 * s) / (M.t (k + 1) - M.t (k - 1))) *
            (M.t n - s) ^ (-α) := by
  rw [kernelC_eq_integral M hα1 hk1 hkn, kernelD_eq_linear_integral M hα1 hk1 hkn]
  have hab : M.t (k - 1) ≤ M.t k := M.strictMono_t.monotone (by omega)
  have hb : M.t k < M.t n := M.strictMono_t (by omega)
  have hstep : 0 < M.step k := M.step_pos hk1
  have hgam : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hrat : 1 + M.ratio (k + 1) = (M.t (k + 1) - M.t (k - 1)) / M.step k := by
    rw [M.ratio_of_two_le (by omega)]
    have hk_sub : k + 1 - 1 = k := by omega
    rw [hk_sub, M.step_of_one_le hk1, M.step_of_one_le (by omega)]
    rw [hk_sub]
    have hne : M.t k - M.t (k - 1) ≠ 0 := by rw [← M.step_of_one_le hk1]; exact hstep.ne'
    field_simp [hne]; ring
  have hspan_pos : 0 < M.t (k + 1) - M.t (k - 1) := sub_pos.mpr (M.strictMono_t (by omega))
  rw [hrat]
  have hc1 : ContinuousOn (fun s ↦ (M.t n - s) ^ (-α)) (Icc (M.t (k - 1)) (M.t k)) :=
    continuousOn_sub_rpow_Icc (-α) hb
  have hc2 : ContinuousOn
      (fun s ↦ ((2 * s - M.t (k - 1) - M.t k) / (M.t (k + 1) - M.t (k - 1))) *
        (M.t n - s) ^ (-α)) (Icc (M.t (k - 1)) (M.t k)) :=
    ((((continuousOn_id.const_mul 2).sub continuousOn_const).sub continuousOn_const).div_const
      _).mul hc1
  have hdiv_eq : ((1 / (M.step k ^ 2 * Real.Gamma (1 - α))) *
        ∫ s in (M.t (k - 1))..(M.t k), (2 * s - M.t (k - 1) - M.t k) * (M.t n - s) ^ (-α)) /
        ((M.t (k + 1) - M.t (k - 1)) / M.step k) =
      (1 / (M.step k * Real.Gamma (1 - α))) *
        ∫ s in (M.t (k - 1))..(M.t k),
          ((2 * s - M.t (k - 1) - M.t k) / (M.t (k + 1) - M.t (k - 1))) *
            (M.t n - s) ^ (-α) := by
    have hmul_int : (∫ s in (M.t (k - 1))..(M.t k),
          ((2 * s - M.t (k - 1) - M.t k) / (M.t (k + 1) - M.t (k - 1))) * (M.t n - s) ^ (-α)) =
        (1 / (M.t (k + 1) - M.t (k - 1))) *
          ∫ s in (M.t (k - 1))..(M.t k), (2 * s - M.t (k - 1) - M.t k) * (M.t n - s) ^ (-α) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hmul_int]
    field_simp [hstep.ne', hgam.ne', hspan_pos.ne']
  rw [hdiv_eq, ← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hab)
    (hc2.intervalIntegrable_of_Icc hab)]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  field_simp [hspan_pos.ne']; ring

private lemma kernelC_sub_div_kernelD_pos (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    0 < kernelC M α n (n - k) - kernelD M α n (n - k) / (1 + M.ratio (k + 1)) := by
  rw [kernelC_sub_div_kernelD_eq M hα1 hk1 hkn]
  set a := M.t (k - 1)
  set b := M.t k
  set c := M.t (k + 1)
  have hab : a ≤ b := M.strictMono_t.monotone (by omega)
  have hab_lt : a < b := M.strictMono_t (by omega)
  have hbc_lt : b < c := M.strictMono_t (by omega)
  have hb_n : b < M.t n := M.strictMono_t (by omega)
  have hstep : 0 < M.step k := M.step_pos hk1
  have hgam : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hspan : 0 < c - a := by linarith
  have h1 : 0 < c - b := by linarith
  have h2 : 0 < M.t n - a := by linarith
  have hmin_wt : 0 < ((c - b) / (c - a)) * (M.t n - a) ^ (-α) := by positivity
  have hc_int : ContinuousOn (fun s ↦ ((c + b - 2 * s) / (c - a)) * (M.t n - s) ^ (-α))
      (Icc a b) :=
    (((continuousOn_const.sub (continuousOn_id.const_mul 2)).div_const _).mul
      (continuousOn_sub_rpow_Icc (-α) hb_n))
  have hlo : (b - a) * (((c - b) / (c - a)) * (M.t n - a) ^ (-α)) ≤
      ∫ s in a..b, ((c + b - 2 * s) / (c - a)) * (M.t n - s) ^ (-α) := by
    have hconst : (∫ _ in a..b, ((c - b) / (c - a)) * (M.t n - a) ^ (-α)) =
        (b - a) * (((c - b) / (c - a)) * (M.t n - a) ^ (-α)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hab
      (continuousOn_const.intervalIntegrable_of_Icc hab)
      (hc_int.intervalIntegrable_of_Icc hab) fun s hs ↦ ?_
    have hw : (c - b) / (c - a) ≤ (c + b - 2 * s) / (c - a) :=
      div_le_div_of_nonneg_right (by linarith [hs.2]) hspan.le
    have hp : (M.t n - a) ^ (-α) ≤ (M.t n - s) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hs.2]) (by linarith [hs.1]) (by linarith)
    exact mul_le_mul hw hp (by positivity) (div_nonneg (by linarith [hs.2]) hspan.le)
  have hba : 0 < b - a := by linarith
  exact mul_pos (by positivity) (lt_of_lt_of_le (mul_pos hba hmin_wt) hlo)

/-- Strict positivity $J_{n-k}^{(n)} > 0$ for all $1 \le k \le n$ and $\alpha \in (0, 1)$. -/
theorem auxKernelJ_pos (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < auxKernelJ M α n (n - k) := by
  have h1θ : 0 < 1 - splittingTheta α := one_sub_splittingTheta_pos hα0 hα1
  rcases eq_or_lt_of_le hkn with hkn_eq | hk_lt
  · subst hkn_eq
    rw [Nat.sub_self, auxKernelJ_zero, kernelCTilde_def]
    have hn0 : 0 < k := by omega
    simp only [hn0, ↓reduceIte, Nat.sub_zero]
    have hc0 : 0 < kernelC M α k 0 := by
      rw [kernelC_zero_apply M hk1 hα1]
      have hstep : 0 < M.step k := M.step_pos hk1
      have hgam : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
      positivity
    split_ifs with hk_eq1
    · rw [hk_eq1] at hc0; positivity
    · have hk2 : 2 ≤ k := by omega
      have hd1 : 0 < kernelD M α k 1 := by
        have h1 : 1 = k - (k - 1) := by omega
        rw [h1]
        exact kernelD_pos M hα0 hα1 (n := k) hn (by omega) (by omega)
      have hrn : 0 < M.ratio k := M.ratio_pos hk2
      have h1rn : 0 < 1 + M.ratio k := M.one_add_ratio_pos k
      positivity
  · have hpos_m : 0 < n - k := by omega
    have hlt_n : n - k < n := by omega
    have hsub : n - (n - k) = k := by omega
    have hn1_ne : n ≠ 1 := by omega
    have hkn_ne : k ≠ n := by omega
    rw [auxKernelJ_of_pos M α n hpos_m, kernelCTilde_def]
    simp only [hlt_n, ↓reduceIte, hsub, hn1_ne, hkn_ne]
    split_ifs with hk_eq1
    · subst hk_eq1
      exact kernelC_sub_div_kernelD_pos M hα0 hα1 (n := n) le_rfl (by omega)
    · have hk2 : 2 ≤ k := by omega
      have hmain := kernelC_sub_div_kernelD_pos M hα0 hα1 (n := n) hk1 (by omega)
      have hd_prev : 0 < kernelD M α n (n - k + 1) := by
        have hidx : n - k + 1 = n - (k - 1) := by omega
        rw [hidx]
        exact kernelD_pos M hα0 hα1 (n := n) hn (by omega) (by omega)
      have hrk : 0 < M.ratio k := M.ratio_pos hk2
      have h1rk : 0 < 1 + M.ratio k := M.one_add_ratio_pos k
      have hd_div : 0 < kernelD M α n (n - k + 1) / (M.ratio k * (1 + M.ratio k)) := by positivity
      linarith

/-- Strict positivity $\widetilde{c}_{n-k}^{(n)} > 0$ for all $1 \le k \le n$ and
$\alpha \in (0, 1)$. -/
theorem kernelCTilde_pos (M : TemporalMesh N T) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 < kernelCTilde M α n (n - k) := by
  have hj := auxKernelJ_pos M hα0 hα1 hn hk1 hkn
  rcases eq_or_lt_of_le hkn with hkn_eq | hlt
  · subst hkn_eq
    rw [Nat.sub_self] at hj ⊢
    rw [auxKernelJ_zero] at hj
    linarith
  · rwa [auxKernelJ_of_pos M α n (by omega)] at hj

/-! ### 3. Interior Column Dominance of $J_{n-k}^{(n)}$ -/

private lemma kernelCTilde_interior_eq (M : TemporalMesh N T) (α : ℝ)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (hn2 : 2 ≤ n) :
    kernelCTilde M α n (n - k) =
      if k = 1 then
        kernelC M α n (n - 1) - kernelD M α n (n - 1) / (1 + M.ratio 2)
      else
        kernelC M α n (n - k) + kernelD M α n (n - (k - 1)) / (M.ratio k * (1 + M.ratio k)) -
          kernelD M α n (n - k) / (1 + M.ratio (k + 1)) := by
  have hlt_n : n - k < n := by omega
  have hsub : n - (n - k) = k := by omega
  have hn1_ne : n ≠ 1 := by omega
  have hkn_ne : k ≠ n := by omega
  rw [kernelCTilde_def]
  simp only [hlt_n, ↓reduceIte, hsub, hn1_ne, hkn_ne]
  split_ifs with hk_eq1
  · rfl
  · have hidx : n - k + 1 = n - (k - 1) := by omega
    rw [hidx]

/-- Interior column dominance $J_{n-k}^{(n)} \le J_{n-k-1}^{(n-1)}$ for $1 \le k \le n - 2$
($n \ge 3$) and $\alpha \in (0, 1)$. -/
theorem auxKernelJ_dominance_interior (M : TemporalMesh N T) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) :
    auxKernelJ M α n (n - k) ≤ auxKernelJ M α (n - 1) (n - k - 1) := by
  have hm1 : 0 < n - k := by omega
  have hm2 : 0 < n - k - 1 := by omega
  have hsub_nm1 : n - k - 1 = (n - 1) - k := by omega
  rw [auxKernelJ_of_pos M α n hm1, auxKernelJ_of_pos M α (n - 1) hm2, hsub_nm1,
    kernelCTilde_interior_eq M α (n := n) hk1 (by omega) (by omega),
    kernelCTilde_interior_eq M α (n := n - 1) hk1 (by omega) (by omega)]
  have hmain_le : kernelC M α n (n - k) - kernelD M α n (n - k) / (1 + M.ratio (k + 1)) ≤
      kernelC M α (n - 1) ((n - 1) - k) -
        kernelD M α (n - 1) ((n - 1) - k) / (1 + M.ratio (k + 1)) := by
    rw [kernelC_sub_div_kernelD_eq M hα1 (n := n) hk1 (by omega),
      kernelC_sub_div_kernelD_eq M hα1 (n := n - 1) hk1 (by omega)]
    set a := M.t (k - 1)
    set b := M.t k
    set c := M.t (k + 1)
    have hab : a ≤ b := M.strictMono_t.monotone (by omega)
    have hb1 : b < M.t (n - 1) := M.strictMono_t (by omega)
    have hb2 : b < M.t n := M.strictMono_t (by omega)
    have htn : M.t (n - 1) ≤ M.t n := M.strictMono_t.monotone (by omega)
    have hspan : 0 < c - a := sub_pos.mpr (M.strictMono_t (by omega))
    have hstep : 0 < M.step k := M.step_pos hk1
    have hgam : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hc_lhs : ContinuousOn (fun s ↦ ((c + b - 2 * s) / (c - a)) * (M.t n - s) ^ (-α))
        (Icc a b) :=
      (((continuousOn_const.sub (continuousOn_id.const_mul 2)).div_const _).mul
        (continuousOn_sub_rpow_Icc (-α) hb2))
    have hc_rhs : ContinuousOn (fun s ↦ ((c + b - 2 * s) / (c - a)) * (M.t (n - 1) - s) ^ (-α))
        (Icc a b) :=
      (((continuousOn_const.sub (continuousOn_id.const_mul 2)).div_const _).mul
        (continuousOn_sub_rpow_Icc (-α) hb1))
    refine intervalIntegral.integral_mono_on hab (hc_lhs.intervalIntegrable_of_Icc hab)
      (hc_rhs.intervalIntegrable_of_Icc hab) fun s hs ↦ ?_
    have hbc : b < c := M.strictMono_t (by omega)
    have hw_nn : 0 ≤ (c + b - 2 * s) / (c - a) := div_nonneg (by linarith [hs.2]) hspan.le
    refine mul_le_mul_of_nonneg_left ?_ hw_nn
    exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr (hs.2.trans_lt hb1)) (by linarith)
      (by linarith)
  split_ifs with hk_eq1
  · subst hk_eq1; exact hmain_le
  · have hk2 : 2 ≤ k := by omega
    have hd_le := kernelD_dominance_step M hα0 hα1 hn (k := k - 1) (by omega) (by omega)
    have hrk : 0 < M.ratio k := M.ratio_pos hk2
    have h1rk : 0 < 1 + M.ratio k := M.one_add_ratio_pos k
    have hdiv_le : kernelD M α n (n - (k - 1)) / (M.ratio k * (1 + M.ratio k)) ≤
        kernelD M α (n - 1) ((n - 1) - (k - 1)) / (M.ratio k * (1 + M.ratio k)) :=
      div_le_div_of_nonneg_right hd_le (by positivity)
    linarith

end KernelIntegrals

end Papers.arxiv_2508_17178
