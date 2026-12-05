module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, Rihui Lan,
   Shusen Xie, "Energy dissipation law and maximum bound principle-preserving linear BDF2
   schemes with variable steps for the Allen-Cahn equation", arXiv:2502.04616,
   https://arxiv.org/abs/2502.04616, DOI: https://doi.org/10.1007/s10915-025-03077-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04616.TruncationEstimates

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-Step Discrete Grönwall Lemmas and Stepwise $H^1$ Error Estimate

This module formalizes the maximum temporal stepsize $\tau = \max_{1 \le k \le N} \tau_k$,
the variable-step explicit and implicit discrete Grönwall inequalities for \eqref{ErrR_15}, the
stepsize threshold $\hat{\tau}$ from Appendix \ref{App:C}, discrete $L^2$ grid helper bounds, and
the stepwise phase-field energy estimate \eqref{ErrR_5}--\eqref{ErrR_8} for `arXiv:2502.04616`.

## Main declarations

- `TemporalPartition.maxTau`: $\tau := \max_{1 \le k \le N} \tau_k$.
- `variable_step_explicit_gronwall`, `variable_step_implicit_gronwall`.
- `thm_ErrR_threshold`, `thm_ErrR_threshold_pos`, `thm_ErrR_threshold_le_one`,
  `thm_ErrR_threshold_le_left`, `thm_ErrR_threshold_le_right`.
- `abs_discreteInner_le_young`, `f_grid_diff_l2_sq_le`, `gridSample_nablaTau_l2_le`,
  `step_energy_phi_estimate`.

## Source correspondence

- `Linear_BDF2_sESAV.AllenCahn.tex:186, 1289-1337, 1397-1422`.
-/

public section

namespace Papers.arxiv_2502_04616

open scoped BigOperators Matrix

private theorem sq_add_two_le (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]

/-! ### 1. Maximum Temporal Stepsize and Variable-Step Discrete Grönwall Lemmas -/

section MaxTauAndGronwall

/-- Maximum temporal stepsize $\tau := \max_{1 \le k \le N} \tau_k$ (and $0$ when $N = 0$),
matching Section 2.1. -/
noncomputable def TemporalPartition.maxTau (P : TemporalPartition) (N : ℕ) : ℝ :=
  if hN : 1 ≤ N then
    Finset.sup' (Finset.Icc 1 N) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ P.τ
  else 0

/-- Definitional unfolding of `TemporalPartition.maxTau`. -/
theorem TemporalPartition.maxTau_def (P : TemporalPartition) (N : ℕ) :
    P.maxTau N =
      if hN : 1 ≤ N then
        Finset.sup' (Finset.Icc 1 N) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ P.τ
      else 0 := by rfl

/-- Zero-step maximum stepsize vanishes: `P.maxTau 0 = 0`. -/
@[simp]
theorem TemporalPartition.maxTau_zero (P : TemporalPartition) : P.maxTau 0 = 0 := by
  simp [TemporalPartition.maxTau_def]

/-- Individual step upper bound $\tau_n \le \tau$ for $1 \le n \le N$. -/
theorem TemporalPartition.le_maxTau (P : TemporalPartition) {N n : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) : P.τ n ≤ P.maxTau N := by
  have hN : 1 ≤ N := hn1.trans hnN
  rw [TemporalPartition.maxTau_def]
  simp only [hN, ↓reduceDIte]
  exact Finset.le_sup' P.τ (Finset.mem_Icc.mpr ⟨hn1, hnN⟩)

/-- Upper bound for $\tau = \max_{1 \le k \le N} \tau_k$ when $1 \le N$. -/
theorem TemporalPartition.maxTau_le (P : TemporalPartition) {N : ℕ} (hN : 1 ≤ N) {c : ℝ}
    (hc : ∀ n, 1 ≤ n → n ≤ N → P.τ n ≤ c) : P.maxTau N ≤ c := by
  rw [TemporalPartition.maxTau_def]
  simp only [hN, ↓reduceDIte]
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  have hmem := Finset.mem_Icc.mp hk
  exact hc k hmem.1 hmem.2

/-- Strict positivity of `P.maxTau N` when $1 \le N$. -/
theorem TemporalPartition.maxTau_pos (P : TemporalPartition) {N : ℕ} (hN : 1 ≤ N) :
    0 < P.maxTau N :=
  (P.τ_pos 1 le_rfl).trans_le (P.le_maxTau le_rfl hN)

/-- Nonnegativity of `P.maxTau N` for every $N$. -/
theorem TemporalPartition.maxTau_nonneg (P : TemporalPartition) (N : ℕ) : 0 ≤ P.maxTau N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (P.maxTau_pos hN).le

/-- Variable-step explicit discrete Grönwall inequality for 1-indexed sequences: if
$W_n \le A_n + \sum_{k=2}^n c_k W_{k-1}$ with $c_k \ge 0$ and $A_k \ge 0$ nondecreasing, then
$W_n \le A_n \exp\big(\sum_{k=2}^n c_k\big)$ for $1 \le n \le N$. -/
theorem variable_step_explicit_gronwall {W A c : ℕ → ℝ} {N : ℕ}
    (hc : ∀ k, 2 ≤ k → k ≤ N → 0 ≤ c k)
    (hA0 : 0 ≤ A 1)
    (hA_mono : ∀ m n, 1 ≤ m → m ≤ n → n ≤ N → A m ≤ A n)
    (hW : ∀ n, 1 ≤ n → n ≤ N → W n ≤ A n + ∑ k ∈ Finset.Icc 2 n, c k * W (k - 1)) :
    ∀ n, 1 ≤ n → n ≤ N → W n ≤ A n * Real.exp (∑ k ∈ Finset.Icc 2 n, c k) := by
  intro j hj1 hjN
  let Pprod : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.Icc 2 n, (1 + c k)
  have hP_ge1 : ∀ n, n ≤ N → 1 ≤ Pprod n := fun n hnN ↦ by
    dsimp [Pprod]
    refine Finset.prod_induction _ (fun x ↦ (1 : ℝ) ≤ x)
      (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2.trans hnN
    linarith [hc k hk2 hkN]
  have hprod_id : ∀ n, 1 ≤ n →
      1 + ∑ k ∈ Finset.Icc 2 n, c k * Pprod (k - 1) = Pprod n := by
    intro n hn1
    induction n, hn1 using Nat.le_induction with
    | base => simp [Pprod]
    | succ m hm ih =>
      have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hP_succ : Pprod (m + 1) = (1 + c (m + 1)) * Pprod m := by
        dsimp [Pprod]
        rw [Finset.prod_Icc_succ_top (by omega), mul_comm]
      rw [hP_succ, Nat.add_sub_cancel]
      linarith
  have hstrong : ∀ n, 1 ≤ n → n ≤ N → W n ≤ A n * Pprod n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1 hnN
      have hAn_nn : 0 ≤ A n := hA0.trans (hA_mono 1 n le_rfl hn1 hnN)
      have hsum_le :
          ∑ k ∈ Finset.Icc 2 n, c k * W (k - 1) ≤
            A n * ∑ k ∈ Finset.Icc 2 n, c k * Pprod (k - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
        have hkN : k ≤ N := hkn.trans hnN
        have hW_prev := ih (k - 1) (by omega) (by omega) (by omega)
        have hA_prev := hA_mono (k - 1) n (by omega) (by omega) hnN
        have hP_nn : 0 ≤ Pprod (k - 1) := zero_le_one.trans (hP_ge1 (k - 1) (by omega))
        have hc_nn := hc k hk2 hkN
        calc c k * W (k - 1) ≤ c k * (A (k - 1) * Pprod (k - 1)) :=
            mul_le_mul_of_nonneg_left hW_prev hc_nn
          _ ≤ c k * (A n * Pprod (k - 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA_prev hP_nn) hc_nn
          _ = A n * (c k * Pprod (k - 1)) := by ring
      calc W n ≤ A n + ∑ k ∈ Finset.Icc 2 n, c k * W (k - 1) := hW n hn1 hnN
        _ ≤ A n + A n * ∑ k ∈ Finset.Icc 2 n, c k * Pprod (k - 1) :=
            add_le_add le_rfl hsum_le
        _ = A n * (1 + ∑ k ∈ Finset.Icc 2 n, c k * Pprod (k - 1)) := by ring
        _ = A n * Pprod n := by rw [hprod_id n hn1]
  have hexp_prod : ∀ n, 1 ≤ n → n ≤ N →
      Pprod n ≤ Real.exp (∑ k ∈ Finset.Icc 2 n, c k) := by
    intro n hn1 hnN
    induction n, hn1 using Nat.le_induction with
    | base => simp [Pprod]
    | succ m hm ih =>
      have hP_succ : Pprod (m + 1) = Pprod m * (1 + c (m + 1)) := by
        dsimp [Pprod]; rw [Finset.prod_Icc_succ_top (by omega)]
      have hS_succ :
          ∑ k ∈ Finset.Icc 2 (m + 1), c k = (∑ k ∈ Finset.Icc 2 m, c k) + c (m + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      rw [hP_succ, hS_succ, Real.exp_add]
      have h1c : 0 ≤ 1 + c (m + 1) := by linarith [hc (m + 1) (by omega) hnN]
      have hexp : 1 + c (m + 1) ≤ Real.exp (c (m + 1)) := by
        linarith [Real.add_one_le_exp (c (m + 1))]
      exact mul_le_mul (ih (by omega)) hexp h1c (Real.exp_pos _).le
  have hAj_nn : 0 ≤ A j := hA0.trans (hA_mono 1 j le_rfl hj1 hjN)
  exact (hstrong j hj1 hjN).trans (mul_le_mul_of_nonneg_left (hexp_prod j hj1 hjN) hAj_nn)

/-- Variable-step implicit discrete Grönwall lemma for \eqref{ErrR_15}:
if $W_n - W_1 \le c_0 \tau_n W_n + C \sum_{k=2}^n \tau_k (W_{k-1} + f_k)$ with
$c_0 \tau_n \le 1/2$, $W_k \ge 0$, $f_k \ge 0$, and $C \ge 0$, then
$W_n \le 2 \big(W_1 + C \sum_{k=2}^n \tau_k f_k\big) \exp(2 C t_n)$ for $1 \le n \le N$. -/
theorem variable_step_implicit_gronwall (P : TemporalPartition) {W f : ℕ → ℝ}
    {c₀ C : ℝ} {N : ℕ} (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hW_nn : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ W k)
    (hf_nn : ∀ k, 2 ≤ k → k ≤ N → 0 ≤ f k)
    (htau_half : ∀ n, 1 ≤ n → n ≤ N → c₀ * P.τ n ≤ 1 / 2)
    (hineq : ∀ n, 2 ≤ n → n ≤ N →
      W n - W 1 ≤ c₀ * P.τ n * W n +
        C * ∑ k ∈ Finset.Icc 2 n, P.τ k * (W (k - 1) + f k)) :
    ∀ n, 1 ≤ n → n ≤ N →
      W n ≤ 2 * (W 1 + C * ∑ k ∈ Finset.Icc 2 n, P.τ k * f k) *
        Real.exp (2 * C * P.time n) := by
  let A : ℕ → ℝ := fun n ↦ 2 * (W 1 + C * ∑ k ∈ Finset.Icc 2 n, P.τ k * f k)
  let c : ℕ → ℝ := fun k ↦ 2 * C * P.τ k
  have hA0 : 0 ≤ A 1 := by
    dsimp [A]
    rw [Finset.Icc_eq_empty (by omega)]
    simp only [Finset.sum_empty, mul_zero, add_zero]
    linarith [hW_nn 1 le_rfl hN]
  have hA_mono : ∀ m n, 1 ≤ m → m ≤ n → n ≤ N → A m ≤ A n := fun m n _ hmn hnN ↦ by
    dsimp [A]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC))
      (by norm_num)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn) fun k hk _ ↦
      mul_nonneg (P.τ_pos k (by have := (Finset.mem_Icc.mp hk).1; omega)).le
        (hf_nn k (Finset.mem_Icc.mp hk).1 ((Finset.mem_Icc.mp hk).2.trans hnN))
  have hc_nn : ∀ k, 2 ≤ k → k ≤ N → 0 ≤ c k := fun k hk2 _ ↦
    mul_nonneg (mul_nonneg (by norm_num) hC) (P.τ_pos k (by omega)).le
  have hW_exp : ∀ n, 1 ≤ n → n ≤ N → W n ≤ A n + ∑ k ∈ Finset.Icc 2 n, c k * W (k - 1) := by
    intro n hn1 hnN
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · dsimp [A]
      rw [Finset.Icc_eq_empty (by omega)]
      simp only [Finset.sum_empty, mul_zero, add_zero]
      linarith [hW_nn 1 le_rfl hnN]
    · have hin := hineq n hn2 hnN
      have hhalf : 1 / 2 ≤ 1 - c₀ * P.τ n := by linarith [htau_half n hn1 hnN]
      have hdiv : (1 - c₀ * P.τ n) * W n ≤
          W 1 + C * ∑ k ∈ Finset.Icc 2 n, P.τ k * (W (k - 1) + f k) := by linarith
      have hhalfW : (1 / 2 : ℝ) * W n ≤ (1 - c₀ * P.τ n) * W n :=
        mul_le_mul_of_nonneg_right hhalf (hW_nn n hn1 hnN)
      have hsum_split :
          C * ∑ k ∈ Finset.Icc 2 n, P.τ k * (W (k - 1) + f k) =
            C * ∑ k ∈ Finset.Icc 2 n, P.τ k * f k +
              (∑ k ∈ Finset.Icc 2 n, (C * P.τ k) * W (k - 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 := mul_le_mul_of_nonneg_left (hhalfW.trans hdiv) (by norm_num : (0 : ℝ) ≤ 2)
      rw [hsum_split] at h2
      have hc_eq : ∑ k ∈ Finset.Icc 2 n, c k * W (k - 1) =
          2 * ∑ k ∈ Finset.Icc 2 n, (C * P.τ k) * W (k - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; ring
      dsimp [A]; rw [hc_eq]; linarith
  have hres := variable_step_explicit_gronwall hc_nn hA0 hA_mono hW_exp
  intro n hn1 hnN
  have hsum_le : ∑ k ∈ Finset.Icc 2 n, c k ≤ 2 * C * P.time n := by
    rw [TemporalPartition.time_def, Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2)) fun k hk _ ↦ by
        dsimp [c]
        exact mul_nonneg (mul_nonneg (by norm_num) hC) (P.τ_pos k (Finset.mem_Icc.mp hk).1).le
  have hAn_nn : 0 ≤ A n := hA0.trans (hA_mono 1 n le_rfl hn1 hnN)
  calc W n ≤ A n * Real.exp (∑ k ∈ Finset.Icc 2 n, c k) := hres n hn1 hnN
    _ ≤ A n * Real.exp (2 * C * P.time n) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum_le) hAn_nn

end MaxTauAndGronwall

/-! ### 2. Stepsize Threshold $\hat{\tau}$ and Stepwise Phase-Field Energy Estimate -/

section StepPhiEstimate

/-- Maximum stepsize threshold $\hat{\tau}$ ensuring the absorption bounds in Theorem `thm:ErrR`
(Appendix `App:C`, \eqref{ErrR_16} and line 1421):
$$\hat{\tau} = \min\Big\{\frac{1}{8 \kappa L^2 M_{t,1}^2 + 1},\;
\frac{1}{2 (\hat{C} + 1)}\Big\}, \qquad
\hat{C} := (128 \overline{K}^2 + 512 \kappa^2 \beta^2) L^2 \delta^{-1}.$$ -/
noncomputable def thm_ErrR_threshold (L β κ Kbar M_t1 δ : ℝ) : ℝ :=
  min (1 / (8 * κ * (L * M_t1) ^ 2 + 1))
    (1 / (2 * ((128 * Kbar ^ 2 + 512 * κ ^ 2 * β ^ 2) * L ^ 2 / δ + 1)))

/-- Definitional unfolding of `thm_ErrR_threshold`. -/
theorem thm_ErrR_threshold_def (L β κ Kbar M_t1 δ : ℝ) :
    thm_ErrR_threshold L β κ Kbar M_t1 δ =
      min (1 / (8 * κ * (L * M_t1) ^ 2 + 1))
        (1 / (2 * ((128 * Kbar ^ 2 + 512 * κ ^ 2 * β ^ 2) * L ^ 2 / δ + 1))) := by rfl

/-- Positivity of $\hat{\tau}$ when $\kappa \ge 0$ and $\delta > 0$. -/
theorem thm_ErrR_threshold_pos {L β κ Kbar M_t1 δ : ℝ} (hκ : 0 ≤ κ) (hδ : 0 < δ) :
    0 < thm_ErrR_threshold L β κ Kbar M_t1 δ := by
  rw [thm_ErrR_threshold_def]
  have h1 : 0 < 8 * κ * (L * M_t1) ^ 2 + 1 := by positivity
  have h2 : 0 < (128 * Kbar ^ 2 + 512 * κ ^ 2 * β ^ 2) * L ^ 2 / δ + 1 := by positivity
  exact lt_min (one_div_pos.mpr h1) (one_div_pos.mpr (mul_pos two_pos h2))

/-- First branch upper bound on $\hat{\tau}$. -/
theorem thm_ErrR_threshold_le_left (L β κ Kbar M_t1 δ : ℝ) :
    thm_ErrR_threshold L β κ Kbar M_t1 δ ≤ 1 / (8 * κ * (L * M_t1) ^ 2 + 1) := by
  rw [thm_ErrR_threshold_def]; exact min_le_left _ _

/-- Second branch upper bound on $\hat{\tau}$. -/
theorem thm_ErrR_threshold_le_right (L β κ Kbar M_t1 δ : ℝ) :
    thm_ErrR_threshold L β κ Kbar M_t1 δ ≤
      1 / (2 * ((128 * Kbar ^ 2 + 512 * κ ^ 2 * β ^ 2) * L ^ 2 / δ + 1)) := by
  rw [thm_ErrR_threshold_def]; exact min_le_right _ _

/-- Upper bound $\hat{\tau} \le 1$ when $\kappa \ge 0$. -/
theorem thm_ErrR_threshold_le_one {L β κ Kbar M_t1 δ : ℝ} (hκ : 0 ≤ κ) :
    thm_ErrR_threshold L β κ Kbar M_t1 δ ≤ 1 := by
  refine (thm_ErrR_threshold_le_left L β κ Kbar M_t1 δ).trans ?_
  have hden : 1 ≤ 8 * κ * (L * M_t1) ^ 2 + 1 := by
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hκ) (sq_nonneg (L * M_t1))]
  exact div_le_one_of_le₀ hden (by linarith)

/-- Young's inequality in discrete $L^2$:
$|\langle u, v \rangle| \le a \|u\|^2 + \frac{1}{4 a} \|v\|^2$ for $a > 0$. -/
theorem abs_discreteInner_le_young (h : ℝ) {M : ℕ} [NeZero M] {a : ℝ} (ha : 0 < a)
    (u v : GridFunc M) :
    |discreteInner h u v| ≤
      a * discreteL2Norm h u ^ 2 + (1 / (4 * a)) * discreteL2Norm h v ^ 2 := by
  have hcs := abs_discreteInner_le h u v
  have hsq : 0 ≤ (Real.sqrt a * discreteL2Norm h u -
      (1 / (2 * Real.sqrt a)) * discreteL2Norm h v) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hexp :
      (Real.sqrt a * discreteL2Norm h u - (1 / (2 * Real.sqrt a)) * discreteL2Norm h v) ^ 2 =
        a * discreteL2Norm h u ^ 2 + (1 / (4 * a)) * discreteL2Norm h v ^ 2 -
          discreteL2Norm h u * discreteL2Norm h v := by
    field_simp [hrt]
    rw [Real.sq_sqrt ha.le]
    ring
  linarith

/-- Squared discrete $L^2$ Lipschitz bound $\|f(u) - f(v)\|^2 \le \overline{K}^2 \|u - v\|^2$
when $\|u\|_\infty, \|v\|_\infty \le \beta$. -/
theorem f_grid_diff_l2_sq_le {M : ℕ} [NeZero M] {h β Kbar : ℝ}
    {f f' : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc (-β) β))
    (hf_deriv : ∀ z ∈ Set.Icc (-β) β, HasDerivAt f (f' z) z)
    (hf_bound : ∀ z ∈ Set.Icc (-β) β, |f' z| ≤ Kbar) (_hKbar : 0 ≤ Kbar)
    {u v : GridFunc M} (hu : linftyNorm u ≤ β) (hv : linftyNorm v ≤ β) :
    discreteL2Norm h (f ∘ u - f ∘ v) ^ 2 ≤ Kbar ^ 2 * discreteL2Norm h (u - v) ^ 2 := by
  have hmvt : ∀ a b, a ∈ Set.Icc (-β) β → b ∈ Set.Icc (-β) β → a ≤ b →
      |f b - f a| ≤ Kbar * |b - a| := by
    intro a b ha hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope f f' hlt
        (hf_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
        fun z hz ↦ hf_deriv z ⟨ha.1.trans hz.1.le, hz.2.le.trans hb.2⟩
      have hfc := hf_bound c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩
      rw [hsl, abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at hfc
      rwa [abs_of_pos (sub_pos.mpr hlt)]
  have hpt : ∀ p, |f (u p) - f (v p)| ≤ Kbar * |u p - v p| := fun p ↦ by
    have hpu := abs_le.mp ((abs_apply_le_linftyNorm u p).trans hu)
    have hpv := abs_le.mp ((abs_apply_le_linftyNorm v p).trans hv)
    rcases le_total (v p) (u p) with hle | hle
    · exact hmvt _ _ hpv hpu hle
    · rw [abs_sub_comm (f (u p)), abs_sub_comm (u p) (v p)]
      exact hmvt _ _ hpu hpv hle
  rw [discreteL2Norm_sq, discreteL2Norm_sq, discreteInner_def, discreteInner_def]
  have hsum :
      ∑ p : ZMod M × ZMod M, (f (u p) - f (v p)) * (f (u p) - f (v p)) ≤
        ∑ p : ZMod M × ZMod M, Kbar ^ 2 * ((u p - v p) * (u p - v p)) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← sq, ← sq_abs (f (u p) - f (v p)), ← sq, ← sq_abs (u p - v p)]
    calc |f (u p) - f (v p)| ^ 2 ≤ (Kbar * |u p - v p|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hpt p) 2
      _ = Kbar ^ 2 * |u p - v p| ^ 2 := by ring
  calc h ^ 2 * ∑ p, (f ∘ u - f ∘ v) p * (f ∘ u - f ∘ v) p
      = h ^ 2 * ∑ p, (f (u p) - f (v p)) * (f (u p) - f (v p)) := rfl
    _ ≤ h ^ 2 * ∑ p, Kbar ^ 2 * ((u p - v p) * (u p - v p)) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
    _ = Kbar ^ 2 * (h ^ 2 * ∑ p, (u - v) p * (u - v) p) := by
        rw [← Finset.mul_sum]; simp only [Pi.sub_apply]; ring

/-- Discrete $L^2$ norm bound on $\nabla_\tau \phi(t_n)$ for $n \ge 1$:
$\|\nabla_\tau \phi(t_n)\| \le L M_{t,1} \tau_n$. -/
theorem gridSample_nablaTau_l2_le {L T ε : ℝ} {F f f' : ℝ → ℝ} {β Kbar : ℝ}
    (D : ContinuousAllenCahnData L T ε F f f' β Kbar)
    (P : TemporalPartition) {h : ℝ} {M N : ℕ} [NeZero M]
    (hh : 0 < h) (hLM : L = (M : ℝ) * h) (hTN : P.time N ≤ T)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    discreteL2Norm h (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ≤
      L * D.M_t1 * P.τ n := by
  have ht0 := time_mem_Icc_T P (by omega : n - 1 ≤ N) hTN
  have ht1 := time_mem_Icc_T P hnN hTN
  have hsn : (n - 1) + 1 = n := Nat.sub_add_cancel hn1
  have ht_eq : P.time n = P.time (n - 1) + P.τ n := by
    calc P.time n = P.time ((n - 1) + 1) := by rw [hsn]
      _ = P.time (n - 1) + P.τ ((n - 1) + 1) := P.time_succ (n - 1)
      _ = P.time (n - 1) + P.τ n := by rw [hsn]
  have ht_le : P.time (n - 1) ≤ P.time n := by linarith [P.τ_pos n hn1]
  have ht_diff : P.time n - P.time (n - 1) = P.τ n := by linarith
  have hlinfty :
      linftyNorm (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) ≤
        D.M_t1 * P.τ n := by
    refine linftyNorm_le_iff.mpr fun ⟨i, j⟩ ↦ ?_
    let x : ℝ := (i.val : ℝ) * h
    let y : ℝ := (j.val : ℝ) * h
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (D.hasDeriv_t x y s ⟨ht0.1.trans hs.1, hs.2.trans ht1.2⟩).hasDerivWithinAt)
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact (D.t_bounds s ⟨ht0.1.trans hs.1, hs.2.le.trans ht1.2⟩ x y).1)
      (P.time n) (Set.right_mem_Icc.mpr ht_le)
    rw [Real.norm_eq_abs, ht_diff] at hmvt
    simpa only [nablaTau_apply, Pi.sub_apply, gridSample_def] using hmvt
  calc discreteL2Norm h (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n)
      ≤ (M : ℝ) * h *
          linftyNorm (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) :=
        discreteL2Norm_le_mul_linftyNorm hh.le _
    _ = L * linftyNorm (nablaTau (fun k ↦ gridSample (M := M) h D.ϕ (P.time k)) n) := by rw [← hLM]
    _ ≤ L * (D.M_t1 * P.τ n) := mul_le_mul_of_nonneg_left hlinfty D.hL.le
    _ = L * D.M_t1 * P.τ n := by ring

/-- Pointwise inner-product estimate for $I_1 + I_4 + I_5 + I_6$ in Appendix `App:C`, keeping the
cutoff error $d_n := |V(g_h(\hat{\phi}^n, R^{n-1})) - 1|$ explicit so both the first pass
($O(\tau^2 + h^4)$) and the improved second pass ($O(\tau^4 + h^4)$) reuse this estimate. -/
theorem step_energy_phi_estimate {L T δ ε κ β Kbar : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 4.864) (hκ : 0 < κ)
    {F f f' V : ℝ → ℝ} (D : ContinuousAllenCahnData L T ε F f f' β Kbar) :
    ∃ C_phi > 0, ∀ (P : TemporalPartition) {M N : ℕ} [NeZero M] {h : ℝ},
      0 < h → L = (M : ℝ) * h → P.time N ≤ T →
      (∀ k, 2 ≤ k → k ≤ N + 1 → P.ratio k ≤ 4.864 - δ) →
      ∀ {ϕ ϕHat : ℕ → GridFunc M} {R : ℕ → ℝ},
      IsBDF2sESAV1Solution P ε h κ F f V N ϕ ϕHat R →
      (∀ k, k ≤ N → linftyNorm (ϕ k) ≤ β) →
      (∀ k, 1 ≤ k → k ≤ N → linftyNorm (ϕHat k) ≤ β) →
      ∀ n, 1 ≤ n → n ≤ N →
      (let rmax := 4.864 - δ
       let eN := ePhi P h D.ϕ ϕ n
       let ePrev := ePhi P h D.ϕ ϕ (n - 1)
       let eH := ePhiHat P h D.ϕ ϕHat n
       let T2 := truncErr2 (M := M) P ε h f D.ϕ n
       let dV := |V (gDiscrete h F (ϕHat n) (R (n - 1))) - 1|
       (if n = 1 then bdf2GridEnergyAux P rmax h (nablaTau (ePhi P h D.ϕ ϕ)) 1
         else bdf2GridEnergyAux P rmax h (nablaTau (ePhi P h D.ϕ ϕ)) n -
           bdf2GridEnergyAux P rmax h (nablaTau (ePhi P h D.ϕ ϕ)) (n - 1)) +
         (κ / 4) * (discreteL2Norm h eN ^ 2 - discreteL2Norm h ePrev ^ 2) +
         (ε ^ 2 / 2) *
           (discreteVecInner h (discreteGrad2D M h eN) (discreteGrad2D M h eN) -
             discreteVecInner h (discreteGrad2D M h ePrev) (discreteGrad2D M h ePrev)) +
         (δ / (64 * P.τ n)) * discreteL2Norm h (nablaTau (ePhi P h D.ϕ ϕ) n) ^ 2 +
         (κ / 2) * discreteL2Norm h (nablaTau (ePhi P h D.ϕ ϕ) n) ^ 2 ≤
       C_phi * P.τ n *
         (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
           dV ^ 2 + discreteL2Norm h T2 ^ 2)) := by
  have hβ_nn : 0 ≤ β := (abs_nonneg _).trans (D.mbp_bound 0 ⟨le_rfl, D.hT⟩ 0 0)
  let C_I1 : ℝ := (64 / δ) * (Kbar ^ 2 + Kbar ^ 2 * L ^ 2)
  let C_I456 : ℝ := (64 / δ) * (3 * (2 * κ ^ 2 + (1 / 2) * κ ^ 2 + κ ^ 2 * L ^ 2 * β ^ 2 + 1))
  let C_phi : ℝ := max (C_I1 + C_I456) 1
  refine ⟨C_phi, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro P M N _ h hh hLM hTN hr ϕ ϕHat R hsol _hphi_mbp hhat_mbp n hn1 hnN
  dsimp only
  have hτn : 0 < P.τ n := P.τ_pos n hn1
  have hstep := (isBDF2sESAV1Solution_def P ε h κ F f V N ϕ ϕHat R).mp hsol |>.2 n hn1 hnN
  have heq := ePhi_step_eq P F f V D.ϕ ϕ ϕHat R n hstep
  let e := ePhi P h D.ϕ ϕ
  let eN := e n
  let ePrev := e (n - 1)
  let eH := ePhiHat P h D.ϕ ϕHat n
  let T2 := truncErr2 (M := M) P ε h f D.ϕ n
  let v := V (gDiscrete h F (ϕHat n) (R (n - 1)))
  let dV := |v - 1|
  have hdot :
      discreteInner h (bdf2Diff P e n) (nablaTau e n) =
        ε ^ 2 * discreteInner h (discreteLaplacian2D M h *ᵥ eN) (nablaTau e n) +
          discreteInner h (f ∘ gridSample (M := M) h D.ϕ (P.time n) -
            v • (f ∘ ϕHat n)) (nablaTau e n) +
          κ * discreteInner h (ϕ n - v • ϕHat n) (nablaTau e n) +
          discreteInner h T2 (nablaTau e n) := by
    have hdot0 := congrArg (fun u ↦ discreteInner h u (nablaTau e n)) heq
    rw [discreteInner_add_left, discreteInner_add_left, discreteInner_add_left,
      discreteInner_smul_left, discreteInner_smul_left] at hdot0
    exact hdot0
  have hpd := discreteInner_bdf2Diff_nablaTau_ge P hδ0 hδ1 h hn1
    (fun k hk2 hk_le ↦ hr k hk2 (hk_le.trans (Nat.add_le_add_right hnN 1))) e
  have hlap : -(ε ^ 2 * discreteInner h (discreteLaplacian2D M h *ᵥ eN) (nablaTau e n)) =
      (ε ^ 2 / 2) *
        (discreteVecInner h (discreteGrad2D M h eN) (discreteGrad2D M h eN) -
          discreteVecInner h (discreteGrad2D M h ePrev) (discreteGrad2D M h ePrev) +
          discreteVecInner h (discreteGrad2D M h (eN - ePrev))
            (discreteGrad2D M h (eN - ePrev))) := by
    rw [nablaTau_apply, discreteInner_laplacian_sub M h eN ePrev]
    ring
  have hgrad_diff_nn :
      0 ≤ (ε ^ 2 / 2) * discreteVecInner h (discreteGrad2D M h (eN - ePrev))
        (discreteGrad2D M h (eN - ePrev)) :=
    mul_nonneg (by positivity) (discreteVecInner_self_nonneg h _)
  have hstab_split :
      ϕ n - v • ϕHat n =
        -(1 / 2 : ℝ) • nablaTau e n - (1 / 2 : ℝ) • eN +
          (eH - (1 / 2 : ℝ) • ePrev + (1 - v) • ϕHat n) := by
    ext p
    simp only [e, eN, ePrev, eH, ePhi_def, ePhiHat_def, nablaTau_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hstab_dot :
      κ * discreteInner h (ϕ n - v • ϕHat n) (nablaTau e n) =
        -(κ / 2) * discreteL2Norm h (nablaTau e n) ^ 2 -
          (κ / 4) * (discreteL2Norm h eN ^ 2 - discreteL2Norm h ePrev ^ 2 +
            discreteL2Norm h (eN - ePrev) ^ 2) +
          κ * discreteInner h (eH - (1 / 2 : ℝ) • ePrev) (nablaTau e n) +
          κ * discreteInner h ((1 - v) • ϕHat n) (nablaTau e n) := by
    rw [hstab_split, discreteInner_add_left, discreteInner_sub_left, discreteInner_smul_left,
      discreteInner_smul_left, discreteInner_add_left, ← discreteL2Norm_sq h (nablaTau e n)]
    have hpol := two_mul_discreteInner_sub h eN ePrev
    have he_sub : eN - ePrev = nablaTau e n := (nablaTau_apply e n).symm
    have hinner_eN : discreteInner h eN (nablaTau e n) =
        (1 / 2) * (discreteL2Norm h eN ^ 2 - discreteL2Norm h ePrev ^ 2 +
          discreteL2Norm h (eN - ePrev) ^ 2) := by
      rw [← he_sub]; linarith only [hpol]
    rw [hinner_eN]
    ring
  have he_sub_nn : 0 ≤ (κ / 4) * discreteL2Norm h (eN - ePrev) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hf_term :
      discreteL2Norm h (f ∘ gridSample (M := M) h D.ϕ (P.time n) - v • (f ∘ ϕHat n)) ^ 2 ≤
        2 * Kbar ^ 2 * discreteL2Norm h eH ^ 2 + 2 * Kbar ^ 2 * L ^ 2 * dV ^ 2 := by
    let gPhi := f ∘ gridSample (M := M) h D.ϕ (P.time n)
    let gHat := f ∘ ϕHat n
    have hsplit : gPhi - v • gHat = (gPhi - gHat) + (1 - v) • gHat := by
      ext p; simp only [gPhi, gHat, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have htri : discreteL2Norm h (gPhi - v • gHat) ≤
        discreteL2Norm h (gPhi - gHat) + discreteL2Norm h ((1 - v) • gHat) := by
      rw [hsplit]; exact discreteL2Norm_add_le h _ _
    set n1 := discreteL2Norm h (gPhi - gHat)
    set n2 := discreteL2Norm h ((1 - v) • gHat)
    have hsq_tri : discreteL2Norm h (gPhi - v • gHat) ^ 2 ≤ 2 * n1 ^ 2 + 2 * n2 ^ 2 :=
      (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) htri 2).trans (sq_add_two_le n1 n2)
    have h1 : n1 ^ 2 ≤ Kbar ^ 2 * discreteL2Norm h eH ^ 2 := by
      simpa only [n1, gPhi, gHat, eH, ePhiHat_def] using
        f_grid_diff_l2_sq_le (h := h) D.f_cont D.f_deriv (fun z hz ↦ (D.f_bounds z hz).2.2)
          D.hKbar (D.gridSample_mbp h (time_mem_Icc_T P hnN hTN)) (hhat_mbp n hn1 hnN)
    have hf_hat_linfty : linftyNorm gHat ≤ Kbar := linftyNorm_le_iff.mpr fun p ↦ by
      have hp := abs_le.mp ((abs_apply_le_linftyNorm (ϕHat n) p).trans (hhat_mbp n hn1 hnN))
      exact (D.f_bounds _ hp).2.1
    have hf_hat_l2 : discreteL2Norm h gHat ≤ L * Kbar := by
      calc discreteL2Norm h gHat ≤ (M : ℝ) * h * linftyNorm gHat :=
          discreteL2Norm_le_mul_linftyNorm hh.le gHat
        _ = L * linftyNorm gHat := by rw [← hLM]
        _ ≤ L * Kbar := mul_le_mul_of_nonneg_left hf_hat_linfty D.hL.le
    have h2 : n2 ^ 2 ≤ Kbar ^ 2 * L ^ 2 * dV ^ 2 := by
      dsimp only [n2]
      rw [discreteL2Norm_smul, mul_pow, abs_sub_comm 1 v]
      calc dV ^ 2 * discreteL2Norm h gHat ^ 2
          ≤ dV ^ 2 * (L * Kbar) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hf_hat_l2 2)
              (sq_nonneg _)
        _ = Kbar ^ 2 * L ^ 2 * dV ^ 2 := by ring
    linarith only [hsq_tri, h1, h2]
  have ha_pos : 0 < δ / (128 * P.τ n) := by positivity
  have hI1_young := abs_discreteInner_le_young h ha_pos
    (nablaTau e n)
    (f ∘ gridSample (M := M) h D.ϕ (P.time n) - v • (f ∘ ϕHat n))
  have hI1_coeff : 1 / (4 * (δ / (128 * P.τ n))) = 32 * P.τ n / δ := by
    field_simp [hδ0.ne', hτn.ne']; ring
  have hI1_le :
      discreteInner h
          (f ∘ gridSample (M := M) h D.ϕ (P.time n) - v • (f ∘ ϕHat n))
          (nablaTau e n) ≤
        (δ / (128 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2 +
          C_I1 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
            dV ^ 2 + discreteL2Norm h T2 ^ 2) := by
    rw [discreteInner_comm] at hI1_young
    rw [hI1_coeff] at hI1_young
    have hmul := mul_le_mul_of_nonneg_left hf_term (by positivity : 0 ≤ 32 * P.τ n / δ)
    have hle_CI1 :
        (32 * P.τ n / δ) * (2 * Kbar ^ 2 * discreteL2Norm h eH ^ 2 +
            2 * Kbar ^ 2 * L ^ 2 * dV ^ 2) ≤
          C_I1 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
            dV ^ 2 + discreteL2Norm h T2 ^ 2) := by
      have hlhs :
          (32 * P.τ n / δ) * (2 * Kbar ^ 2 * discreteL2Norm h eH ^ 2 +
              2 * Kbar ^ 2 * L ^ 2 * dV ^ 2) =
            (64 / δ) * P.τ n * Kbar ^ 2 * discreteL2Norm h eH ^ 2 +
              (64 / δ) * P.τ n * (Kbar ^ 2 * L ^ 2) * dV ^ 2 := by ring
      have hrhs :
          C_I1 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
              dV ^ 2 + discreteL2Norm h T2 ^ 2) =
            ((64 / δ) * P.τ n * Kbar ^ 2 * discreteL2Norm h eH ^ 2 +
              (64 / δ) * P.τ n * Kbar ^ 2 *
                (discreteL2Norm h ePrev ^ 2 + dV ^ 2 + discreteL2Norm h T2 ^ 2)) +
            ((64 / δ) * P.τ n * (Kbar ^ 2 * L ^ 2) * dV ^ 2 +
              (64 / δ) * P.τ n * (Kbar ^ 2 * L ^ 2) *
                (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
                  discreteL2Norm h T2 ^ 2)) := by
        dsimp [C_I1]; ring
      have ha : 0 ≤ (64 / δ) * P.τ n * Kbar ^ 2 *
          (discreteL2Norm h ePrev ^ 2 + dV ^ 2 + discreteL2Norm h T2 ^ 2) := by positivity
      have hb : 0 ≤ (64 / δ) * P.τ n * (Kbar ^ 2 * L ^ 2) *
          (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
            discreteL2Norm h T2 ^ 2) := by positivity
      linarith only [hlhs, hrhs, ha, hb]
    exact (le_abs_self _).trans (hI1_young.trans (by linarith only [hmul, hle_CI1]))
  let tail : GridFunc M := κ • (eH - (1 / 2 : ℝ) • ePrev) + κ • ((1 - v) • ϕHat n) + T2
  have htail_eq :
      κ * discreteInner h (eH - (1 / 2 : ℝ) • ePrev) (nablaTau e n) +
          κ * discreteInner h ((1 - v) • ϕHat n) (nablaTau e n) +
          discreteInner h T2 (nablaTau e n) =
        discreteInner h tail (nablaTau e n) := by
    dsimp [tail]
    rw [discreteInner_add_left, discreteInner_add_left]
    simp only [discreteInner_smul_left]
  have hphiHat_l2 : discreteL2Norm h (ϕHat n) ≤ L * β := by
    calc discreteL2Norm h (ϕHat n) ≤ (M : ℝ) * h * linftyNorm (ϕHat n) :=
        discreteL2Norm_le_mul_linftyNorm hh.le _
      _ = L * linftyNorm (ϕHat n) := by rw [← hLM]
      _ ≤ L * β := mul_le_mul_of_nonneg_left (hhat_mbp n hn1 hnN) D.hL.le
  have htail_sq :
      discreteL2Norm h tail ^ 2 ≤
        3 * (2 * κ ^ 2 * discreteL2Norm h eH ^ 2 +
          (1 / 2) * κ ^ 2 * discreteL2Norm h ePrev ^ 2 +
          κ ^ 2 * L ^ 2 * β ^ 2 * dV ^ 2 + discreteL2Norm h T2 ^ 2) := by
    have htri1 := discreteL2Norm_add_le h
      (κ • (eH - (1 / 2 : ℝ) • ePrev) + κ • ((1 - v) • ϕHat n)) T2
    have htri2 := discreteL2Norm_add_le h
      (κ • (eH - (1 / 2 : ℝ) • ePrev)) (κ • ((1 - v) • ϕHat n))
    have htri : discreteL2Norm h tail ≤
        discreteL2Norm h (κ • (eH - (1 / 2 : ℝ) • ePrev)) +
          discreteL2Norm h (κ • ((1 - v) • ϕHat n)) + discreteL2Norm h T2 := by
      dsimp [tail]; exact htri1.trans (add_le_add htri2 le_rfl)
    set x1 := discreteL2Norm h (κ • (eH - (1 / 2 : ℝ) • ePrev))
    set x2 := discreteL2Norm h (κ • ((1 - v) • ϕHat n))
    set x3 := discreteL2Norm h T2
    have hsq3 : discreteL2Norm h tail ^ 2 ≤ 3 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) :=
      (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) htri 2).trans (sq_add_three_le x1 x2 x3)
    set u1 := discreteL2Norm h eH
    set u2 := discreteL2Norm h ePrev
    have hterm1 : x1 ^ 2 ≤ 2 * κ ^ 2 * u1 ^ 2 + (1 / 2) * κ ^ 2 * u2 ^ 2 := by
      dsimp only [x1]
      rw [discreteL2Norm_smul, abs_of_pos hκ, mul_pow]
      have hsub_le : discreteL2Norm h (eH - (1 / 2 : ℝ) • ePrev) ≤ u1 + (1 / 2) * u2 := by
        have ht := discreteL2Norm_sub_le h eH ((1 / 2 : ℝ) • ePrev)
        rwa [discreteL2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht
      have hsub_sq :
          discreteL2Norm h (eH - (1 / 2 : ℝ) • ePrev) ^ 2 ≤ 2 * u1 ^ 2 + 2 * ((1 / 2) * u2) ^ 2 :=
        (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hsub_le 2).trans
          (sq_add_two_le u1 ((1 / 2) * u2))
      calc κ ^ 2 * discreteL2Norm h (eH - (1 / 2 : ℝ) • ePrev) ^ 2
          ≤ κ ^ 2 * (2 * u1 ^ 2 + 2 * ((1 / 2) * u2) ^ 2) :=
            mul_le_mul_of_nonneg_left hsub_sq (sq_nonneg κ)
        _ = 2 * κ ^ 2 * u1 ^ 2 + (1 / 2) * κ ^ 2 * u2 ^ 2 := by ring
    have hterm2 : x2 ^ 2 ≤ κ ^ 2 * L ^ 2 * β ^ 2 * dV ^ 2 := by
      dsimp only [x2]
      rw [discreteL2Norm_smul, discreteL2Norm_smul, abs_of_pos hκ, abs_sub_comm 1 v,
        mul_pow, mul_pow]
      calc κ ^ 2 * (dV ^ 2 * discreteL2Norm h (ϕHat n) ^ 2)
          ≤ κ ^ 2 * (dV ^ 2 * (L * β) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (discreteL2Norm_nonneg _ _) hphiHat_l2 2) (sq_nonneg _))
              (sq_nonneg κ)
        _ = κ ^ 2 * L ^ 2 * β ^ 2 * dV ^ 2 := by ring
    linarith only [hsq3, hterm1, hterm2]
  have hI456_young := abs_discreteInner_le_young h ha_pos (nablaTau e n) tail
  rw [discreteInner_comm] at hI456_young
  rw [hI1_coeff] at hI456_young
  have hI456_le :
      discreteInner h tail (nablaTau e n) ≤
        (δ / (128 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2 +
          C_I456 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
            dV ^ 2 + discreteL2Norm h T2 ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left htail_sq (by positivity : 0 ≤ 32 * P.τ n / δ)
    set w1 := discreteL2Norm h eH ^ 2
    set w2 := discreteL2Norm h ePrev ^ 2
    set w3 := dV ^ 2
    set w4 := discreteL2Norm h T2 ^ 2
    set Z := w1 + w2 + w3 + w4
    have hw1_nn : 0 ≤ w1 := by dsimp [w1]; positivity
    have hw2_nn : 0 ≤ w2 := by dsimp [w2]; positivity
    have hw3_nn : 0 ≤ w3 := by dsimp [w3]; positivity
    have hw4_nn : 0 ≤ w4 := by dsimp [w4]; positivity
    have hw1 : w1 ≤ Z := by dsimp [Z]; linarith only [hw2_nn, hw3_nn, hw4_nn]
    have hw2 : w2 ≤ Z := by dsimp [Z]; linarith only [hw1_nn, hw3_nn, hw4_nn]
    have hw3 : w3 ≤ Z := by dsimp [Z]; linarith only [hw1_nn, hw2_nn, hw4_nn]
    have hw4 : w4 ≤ Z := by dsimp [Z]; linarith only [hw1_nn, hw2_nn, hw3_nn]
    have hle_C456 :
        (32 * P.τ n / δ) * (3 * (2 * κ ^ 2 * w1 + (1 / 2) * κ ^ 2 * w2 +
            κ ^ 2 * L ^ 2 * β ^ 2 * w3 + w4)) ≤
          C_I456 * P.τ n * Z := by
      have hlin :
          2 * κ ^ 2 * w1 + (1 / 2) * κ ^ 2 * w2 + κ ^ 2 * L ^ 2 * β ^ 2 * w3 + w4 ≤
            (2 * κ ^ 2 + (1 / 2) * κ ^ 2 + κ ^ 2 * L ^ 2 * β ^ 2 + 1) * Z := by
        have hm1 : 2 * κ ^ 2 * w1 ≤ 2 * κ ^ 2 * Z :=
          mul_le_mul_of_nonneg_left hw1 (by positivity)
        have hm2 : (1 / 2) * κ ^ 2 * w2 ≤ (1 / 2) * κ ^ 2 * Z :=
          mul_le_mul_of_nonneg_left hw2 (by positivity)
        have hm3 : κ ^ 2 * L ^ 2 * β ^ 2 * w3 ≤ κ ^ 2 * L ^ 2 * β ^ 2 * Z :=
          mul_le_mul_of_nonneg_left hw3 (by positivity)
        linarith only [hm1, hm2, hm3, hw4]
      have hmul2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 3))
        (by positivity : 0 ≤ 32 * P.τ n / δ)
      have hdouble :
          (32 * P.τ n / δ) * (3 * ((2 * κ ^ 2 + (1 / 2) * κ ^ 2 +
              κ ^ 2 * L ^ 2 * β ^ 2 + 1) * Z)) ≤ C_I456 * P.τ n * Z := by
        have h32_64 : 32 * P.τ n / δ ≤ 64 * P.τ n / δ := by
          have hτδ : 0 ≤ P.τ n / δ := div_nonneg hτn.le hδ0.le
          calc 32 * P.τ n / δ = 32 * (P.τ n / δ) := by ring
            _ ≤ 64 * (P.τ n / δ) := by linarith only [hτδ]
            _ = 64 * P.τ n / δ := by ring
        have hc_nn : 0 ≤ 3 * ((2 * κ ^ 2 + (1 / 2) * κ ^ 2 + κ ^ 2 * L ^ 2 * β ^ 2 + 1) * Z) := by
          dsimp [Z]; positivity
        refine (mul_le_mul_of_nonneg_right h32_64 hc_nn).trans_eq ?_
        dsimp [C_I456]; ring
      exact hmul2.trans hdouble
    exact (le_abs_self _).trans (hI456_young.trans (by linarith only [hmul, hle_C456]))
  have hCI_split :
      (C_I1 + C_I456) * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
          dV ^ 2 + discreteL2Norm h T2 ^ 2) =
        C_I1 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
            dV ^ 2 + discreteL2Norm h T2 ^ 2) +
          C_I456 * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
            dV ^ 2 + discreteL2Norm h T2 ^ 2) := by
    ring
  have hCI_le_Cphi :
      (C_I1 + C_I456) * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
          dV ^ 2 + discreteL2Norm h T2 ^ 2) ≤
        C_phi * P.τ n * (discreteL2Norm h eH ^ 2 + discreteL2Norm h ePrev ^ 2 +
          dV ^ 2 + discreteL2Norm h T2 ^ 2) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hτn.le
  have h128_eq :
      (δ / (128 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2 +
          (δ / (128 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2 =
        (δ / (64 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2 := by
    ring
  have h32_eq :
      δ * discreteL2Norm h (nablaTau e n) ^ 2 / (32 * P.τ n) =
        2 * ((δ / (64 * P.τ n)) * discreteL2Norm h (nablaTau e n) ^ 2) := by
    ring
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · have hr2 : P.ratio 2 ≤ 4.864 - δ := hr 2 le_rfl (Nat.succ_le_succ hnN)
    have hr2_pos : 0 < P.ratio 2 := P.ratio_pos (by omega : 2 ≤ 2)
    have hrmax_pos : 0 < 4.864 - δ := by linarith only [hδ1]
    have hr_frac : P.ratio 2 / (1 + P.ratio 2) ≤ (4.864 - δ) / (1 + (4.864 - δ)) := by
      rw [div_le_div_iff₀ (by linarith only [hr2_pos]) (by linarith only [hrmax_pos])]
      nlinarith only [hr2]
    have hlhs_le :
        (P.ratio 2 * Real.sqrt (4.864 - δ)) / (2 * (1 + P.ratio 2)) ≤
          ((4.864 - δ) / (1 + (4.864 - δ))) * (Real.sqrt (4.864 - δ) / 2) := by
      have hm := mul_le_mul_of_nonneg_right hr_frac
        (div_nonneg (Real.sqrt_nonneg (4.864 - δ)) zero_le_two)
      refine hm.trans_eq' ?_
      field_simp [(by linarith only [hr2_pos] : 1 + P.ratio 2 ≠ 0)]
    have hcoeff_le :
        (P.ratio 2 * Real.sqrt (4.864 - δ)) / (2 * (1 + P.ratio 2)) + δ / 32 ≤ 1 := by
      rcases le_or_gt (4.864 - δ) (22 / 10 : ℝ) with hsmall | hlarge
      · have hfrac : (4.864 - δ) / (1 + (4.864 - δ)) ≤ 11 / 16 := by
          rw [div_le_div_iff₀ (by linarith only [hrmax_pos]) (by norm_num)]
          linarith only [hsmall]
        have hsqrt : Real.sqrt (4.864 - δ) ≤ 3 / 2 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hsmall]⟩
        have hm := mul_le_mul hfrac (div_le_div_of_nonneg_right hsqrt zero_le_two)
          (div_nonneg (Real.sqrt_nonneg _) zero_le_two) (by norm_num)
        linarith only [hlhs_le, hm, hδ1]
      · have hfrac : (4.864 - δ) / (1 + (4.864 - δ)) ≤ 4.864 / 5.864 := by
          rw [div_le_div_iff₀ (by linarith only [hrmax_pos]) (by norm_num)]
          nlinarith only [hδ0]
        have hsqrt : Real.sqrt (4.864 - δ) ≤ 221 / 100 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [hδ0]⟩
        have hm := mul_le_mul hfrac (div_le_div_of_nonneg_right hsqrt zero_le_two)
          (div_nonneg (Real.sqrt_nonneg _) zero_le_two) (by norm_num)
        linarith only [hlhs_le, hm, hlarge]
    have hbdf1 :
        discreteInner h (bdf2Diff P e 1) (nablaTau e 1) =
          (1 / P.τ 1) * discreteL2Norm h (nablaTau e 1) ^ 2 := by
      rw [bdf2Diff_one, bdf1Diff_apply, ← nablaTau_apply, discreteInner_smul_left,
        discreteL2Norm_sq]
    have hG1_eq := bdf2GridEnergyAux_eq P (4.864 - δ) h (nablaTau e) 1
    simp only [Nat.reduceAdd] at hG1_eq
    have hG1_mul := mul_le_mul_of_nonneg_right hcoeff_le
      (mul_nonneg (one_div_nonneg.mpr hτn.le) (sq_nonneg (discreteL2Norm h (nablaTau e 1))))
    have hG1 :
        bdf2GridEnergyAux P (4.864 - δ) h (nablaTau e) 1 +
            δ * discreteL2Norm h (nablaTau e 1) ^ 2 / (32 * P.τ 1) ≤
          discreteInner h (bdf2Diff P e 1) (nablaTau e 1) := by
      rw [hG1_eq, hbdf1]
      have hlhs_r :
          ((P.ratio 2 * Real.sqrt (4.864 - δ)) / (2 * (1 + P.ratio 2)) / P.τ 1) *
              discreteL2Norm h (nablaTau e 1) ^ 2 +
            δ * discreteL2Norm h (nablaTau e 1) ^ 2 / (32 * P.τ 1) =
          ((P.ratio 2 * Real.sqrt (4.864 - δ)) / (2 * (1 + P.ratio 2)) + δ / 32) *
            ((1 / P.τ 1) * discreteL2Norm h (nablaTau e 1) ^ 2) := by ring
      have hrhs_r : 1 * ((1 / P.τ 1) * discreteL2Norm h (nablaTau e 1) ^ 2) =
          (1 / P.τ 1) * discreteL2Norm h (nablaTau e 1) ^ 2 := by ring
      linarith only [hG1_mul, hlhs_r, hrhs_r]
    simp only [ite_true]
    linarith only [hG1, h32_eq, hdot, hlap, hgrad_diff_nn, hstab_dot, he_sub_nn,
      hI1_le, htail_eq, hI456_le, hCI_split, hCI_le_Cphi, h128_eq]
  · have hn1_ne : n ≠ 1 := by omega
    have h2le : 2 ≤ n := hn2
    simp only [hn1_ne, ite_false]
    have hG2 := hpd.2 h2le
    linarith only [hG2, h32_eq, hdot, hlap, hgrad_diff_nn, hstab_dot, he_sub_nn,
      hI1_le, htail_eq, hI456_le, hCI_split, hCI_le_Cphi, h128_eq]

end StepPhiEstimate

end Papers.arxiv_2502_04616
