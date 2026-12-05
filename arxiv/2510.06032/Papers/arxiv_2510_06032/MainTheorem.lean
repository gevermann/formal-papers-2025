module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalisation on Erdős
   Distinct Subset Sums Problem", arXiv:2510.06032, https://arxiv.org/abs/2510.06032. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06032.FirstMoment
public import Papers.arxiv_2510_06032.ThirdMoment

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Variance Bound, Main Theorem (`\ref{mainthe}`), Non-Vacuity, and Remark Comparison

This module formalizes the high-dimensional variance bound of Costa–Dalai–Della Fiore ($p = 2$),
assembles the piecewise main theorem `\ref{mainthe}` (`main.tex:65-83`), provides concrete
non-vacuity witnesses for `IsBoundedDistinctSubsetSum`, and formalizes the exact constant
comparison for $k = 5, 6$ showing that Remark `[Theorem \ref{mainthe}]` (`main.tex:247-256`) and
Figure `\ref{coeff-comparison-relative-k}` (`main.tex:258-263`) err in claiming optimality of the
third-moment bound on $4 < k \le 6$.

## Main declarations

* `pNormBallUnitCoeff_two`, `expectation_abs_sign_sum_sq_eq`: $p = 2$ ball volume constant
  $C_{k,2} = \pi^{k/2} / \Gamma(k/2 + 1)$ and exact centered second moment $n / 4$.
* `varianceConst`, `variance_bound`, `variance_min_bound`: unconditional proof of the $k > 6$
  variance lower bound (`main.tex:58-62, 80`).
* `mainBoundConst`, `main_theorem_bound`, `main_theorem_min_bound`: Theorem `\ref{mainthe}`
  (`main.tex:65-83`) in all three dimensional regimes $k \le 4$, $4 < k \le 6$, and $k > 6$.
* `isBoundedDistinctSubsetSum_nonvacuous`, `witness_2d_isBoundedDistinctSubsetSum`:
  non-degenerate finite-dimensional inhabitation and exact bound verification.
* `thirdMomentConst_lt_varianceConst_five`, `varianceConst_lt_firstMomentConst_five`,
  `thirdMomentConst_lt_firstMomentConst_six`, `firstMomentConst_lt_varianceConst_six`:
  rigorous proof that `C_3(5) < C_2(5) < C_1(5)` and `C_3(6) < C_1(6) < C_2(6)`.

## Source correspondence

* `main.tex:58-62` and `main.tex:80`: `variance_bound`, `variance_min_bound`.
* `main.tex:65-83` (Theorem `\ref{mainthe}`): `main_theorem_bound`, `main_theorem_min_bound`.
* `main.tex:247-263` (Remark `[Theorem \ref{mainthe}]` & Figure 1): exact $k = 5, 6$ constant
  orderings contradicting optimality of the third-moment branch on $4 < k \le 6$.

## Formalization Notes

* Remark `[Theorem \ref{mainthe}]` (`main.tex:247-256`) and Figure 1 (`comparison.png`,
  `main.tex:258-263`) claim that the third-moment bound (Theorem `\ref{thm:third}`) gives the
  largest constant for $4 < k \le 6$. In fact, `C_3(5) < C_2(5) < C_1(5)` and
  `C_3(6) < C_1(6) < C_2(6)`; Theorem `\ref{mainthe}` remains valid as a lower bound.
-/

public section

namespace Papers.arxiv_2510_06032

open MeasureTheory Real

/-! ### Variance Method ($p = 2$): Costa–Dalai–Della Fiore Lower Bound -/

/-- Exact unit-ball volume constant for `p = 2`:
$C_{k,2} = \pi^{k/2} / \Gamma(k / 2 + 1)$. -/
theorem pNormBallUnitCoeff_two (k : ℕ) :
    pNormBallUnitCoeff k 2 = Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1) := by
  rw [pNormBallUnitCoeff_def]
  have h32 : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by ring
  have hg32 : Real.Gamma (1 / 2 + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have h2g : 2 * Real.Gamma (1 + 1 / 2) = Real.sqrt Real.pi := by
    rw [h32, hg32, Real.Gamma_one_half_eq]
    ring
  have hpow : (Real.sqrt Real.pi) ^ k = Real.pi ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    ring_nf
  have hk2 : 1 + (k : ℝ) / 2 = (k : ℝ) / 2 + 1 := by ring
  rw [h2g, hpow, hk2]

/-- Exact second moment of the centered uniform `±1/2` sum:
$\mathbb{E}[|\sum_{i=1}^n \epsilon_i|^2] = n / 4$. -/
theorem expectation_abs_sign_sum_sq_eq (n : ℕ) :
    ∫ ω, |∑ i : Fin n, signWeight (ω i)| ^ (2 : ℝ) ∂(uniformSignMeasure n) = (n : ℝ) / 4 := by
  classical
  have hsq : ∀ ω : signSampleSpace n,
      |∑ i : Fin n, signWeight (ω i)| ^ (2 : ℝ) =
        ∑ i : Fin n, ∑ j : Fin n, signWeight (ω i) * signWeight (ω j) := by
    intro ω
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hoff : ∀ i j : Fin n, i ≠ j →
      ∑ ω : signSampleSpace n, signWeight (ω i) * signWeight (ω j) = 0 := by
    intro i j hij
    let flip : signSampleSpace n → signSampleSpace n := fun ω ↦ Function.update ω i (!ω i)
    have hinv : Function.Involutive flip := fun ω ↦ by
      ext m
      by_cases hm : m = i
      · subst hm; simp [flip]
      · simp [flip, hm]
    let flipEquiv : signSampleSpace n ≃ signSampleSpace n := ⟨flip, flip, hinv, hinv⟩
    have hneg : ∀ ω : signSampleSpace n,
        signWeight (flip ω i) * signWeight (flip ω j) =
          -(signWeight (ω i) * signWeight (ω j)) := by
      intro ω
      have hj_eq : flip ω j = ω j := Function.update_of_ne hij.symm _ ω
      have hi_eq : flip ω i = !ω i := Function.update_self i _ ω
      rw [hi_eq, hj_eq]
      cases ω i <;> cases ω j <;>
        simp only [Bool.not_false, Bool.not_true, signWeight_true, signWeight_false] <;> ring
    have hsum_neg :
        ∑ ω : signSampleSpace n, signWeight (ω i) * signWeight (ω j) =
          -∑ ω : signSampleSpace n, signWeight (ω i) * signWeight (ω j) := by
      calc ∑ ω : signSampleSpace n, signWeight (ω i) * signWeight (ω j)
          = ∑ ω : signSampleSpace n, signWeight (flip ω i) * signWeight (flip ω j) :=
            (Equiv.sum_comp flipEquiv (fun ω ↦ signWeight (ω i) * signWeight (ω j))).symm
        _ = ∑ ω : signSampleSpace n, -(signWeight (ω i) * signWeight (ω j)) :=
            Finset.sum_congr rfl fun ω _ ↦ hneg ω
        _ = -∑ ω : signSampleSpace n, signWeight (ω i) * signWeight (ω j) := by
            rw [Finset.sum_neg_distrib]
    linarith
  have hdiag : ∀ i : Fin n,
      ∑ ω : signSampleSpace n, signWeight (ω i) * signWeight (ω i) = (2 : ℝ) ^ n / 4 := by
    intro i
    have hpt : ∀ ω : signSampleSpace n, signWeight (ω i) * signWeight (ω i) = (1 / 4 : ℝ) := by
      intro ω
      rw [← sq, signWeight_sq]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  rw [integral_uniformSignMeasure_real]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  have hinner :
      ∑ i : Fin n, ∑ ω : signSampleSpace n, ∑ j : Fin n, signWeight (ω i) * signWeight (ω j) =
        ∑ i : Fin n, ((2 : ℝ) ^ n / 4) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hdiag i]
    have hrest :
        ∑ j ∈ Finset.univ.erase i,
            ∑ ω : signSampleSpace n, signWeight (ω i) * signWeight (ω j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hoff i j (Finset.ne_of_mem_erase hj).symm
    linarith
  rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2pow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  calc (2 : ℝ)⁻¹ ^ n * ((n : ℝ) * ((2 : ℝ) ^ n / 4))
      = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) * ((n : ℝ) / 4) := by ring
    _ = (n : ℝ) / 4 := by rw [h2pow, one_mul]

/-- Exact $p = 2$ upper bound for any `M`-bounded distinct subset sum sequence:
$\mathbb{E}[\|X\|_2^2] \le k M^2 n / 4$. -/
theorem expectation_pNormVec_two_le {n k M : ℕ} {a : Fin n → Fin k → ℤ}
    (ha : IsBoundedDistinctSubsetSum M a) :
    ∫ ω, ‖pNormVec a 2 ω‖ ^ (2 : ℝ) ∂(uniformSignMeasure n) ≤
      (k : ℝ) * (M : ℝ) ^ 2 * ((n : ℝ) / 4) := by
  have hup := expectation_pNormVec_rpow_le (p := (2 : ℝ)) (by norm_num) ha
  have hM2 : (M : ℝ) ^ (2 : ℝ) = (M : ℝ) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [expectation_abs_sign_sum_sq_eq, hM2] at hup
  exact hup

/-- Dimension-dependent constant in the variance lower bound:
$\frac{1}{\sqrt{k+2}} \sqrt{\frac{4}{\pi}} \Gamma(\frac{k}{2}+1)^{1/k}$. -/
@[expose]
noncomputable def varianceConst (k : ℕ) : ℝ :=
  (1 / Real.sqrt ((k : ℝ) + 2)) * Real.sqrt (4 / Real.pi) *
    (Real.Gamma ((k : ℝ) / 2 + 1)) ^ (1 / (k : ℝ))

theorem varianceConst_def (k : ℕ) :
    varianceConst k =
      (1 / Real.sqrt ((k : ℝ) + 2)) * Real.sqrt (4 / Real.pi) *
        (Real.Gamma ((k : ℝ) / 2 + 1)) ^ (1 / (k : ℝ)) :=
  rfl

/-- Positivity of `varianceConst k` for every positive dimension `k > 0`. -/
theorem varianceConst_pos {k : ℕ} (hk : 0 < k) : 0 < varianceConst k := by
  rw [varianceConst_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hg_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma varianceConst_sq_eq {k n : ℕ} (hk : 0 < k) (hn : 1 ≤ n) :
    (varianceConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) ^ 2 =
      (4 / (((k : ℝ) + 2) * (n : ℝ))) *
        (((2 : ℝ) ^ n / pNormBallUnitCoeff k 2) ^ (1 / (k : ℝ))) ^ (2 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hg_pos : 0 < Real.Gamma ((k : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hC2 :
      ((2 : ℝ) ^ n / pNormBallUnitCoeff k 2) ^ (1 / (k : ℝ)) =
        (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) *
          ((Real.Gamma ((k : ℝ) / 2 + 1)) ^ (1 / (k : ℝ)) / Real.sqrt Real.pi) := by
    rw [pNormBallUnitCoeff_two k, div_div_eq_mul_div,
      Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hg_pos.le]
    have h2n : ((2 : ℝ) ^ n) ^ (1 / (k : ℝ)) = (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_one_div]
    have hden : (Real.pi ^ ((k : ℝ) / 2)) ^ (1 / (k : ℝ)) = Real.sqrt Real.pi := by
      rw [← Real.rpow_mul hpi_pos.le, Real.sqrt_eq_rpow]
      have hhalf : ((k : ℝ) / 2) * (1 / (k : ℝ)) = 1 / 2 := by
        field_simp [hk_pos.ne']
      rw [hhalf]
    rw [h2n, hden]
    ring
  have hrpow2 :
      (((2 : ℝ) ^ n / pNormBallUnitCoeff k 2) ^ (1 / (k : ℝ))) ^ (2 : ℝ) =
        (((2 : ℝ) ^ n / pNormBallUnitCoeff k 2) ^ (1 / (k : ℝ))) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hrpow2, hC2, varianceConst_def]
  simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2),
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 / Real.pi), Real.sq_sqrt hn_pos.le,
    Real.sq_sqrt hpi_pos.le]
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hkn : (k : ℝ) * (n : ℝ) + (n : ℝ) * 2 ≠ 0 := by positivity
  field_simp [hk_pos.ne', hn_pos.ne', hk2, hkn]

/-- Variance method lower bound (Costa–Dalai–Della Fiore): for any dimension `k > 0` and
`ε > 0`, for all sufficiently large `n`, any `M`-bounded distinct subset sum sequence in `ℤ^k`
satisfies
$M \ge (1 - \varepsilon) \cdot \frac{1}{\sqrt{k+2}} \sqrt{\frac{4}{\pi}}
\Gamma(\frac{k}{2}+1)^{1/k} \frac{2^{n/k}}{\sqrt{n}}$. -/
theorem variance_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (M : ℕ) (a : Fin n → Fin k → ℤ),
      IsBoundedDistinctSubsetSum M a →
      (1 - ε) * varianceConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤ (M : ℝ) := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, fun n _ M _ _ ↦ ?_⟩
    have hc : 0 ≤ varianceConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) :=
      mul_nonneg (varianceConst_pos hk).le (by positivity)
    have hnonpos :
        (1 - ε) * varianceConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hc
    exact hnonpos.trans (Nat.cast_nonneg M)
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    let δ : ℝ := 1 - (1 - ε) ^ 2
    have hδ_pos : 0 < δ := by
      have hsq : (1 - ε) ^ 2 < 1 := by nlinarith
      dsimp only [δ]; linarith
    obtain ⟨N₀, hN₀⟩ := expectation_pNormVec_rpow_ge hk (p := (2 : ℝ)) (by norm_num) hδ_pos
    refine ⟨max 1 N₀, fun n hn M a ha ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
    have hN₀n : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlow := hN₀ n hN₀n M a ha
    have hup := expectation_pNormVec_two_le ha
    have hcomb := hlow.trans hup
    have hsq_ge :
        (1 - δ) * ((4 / (((k : ℝ) + 2) * (n : ℝ))) *
            (((2 : ℝ) ^ n / pNormBallUnitCoeff k 2) ^ (1 / (k : ℝ))) ^ (2 : ℝ)) ≤
          (M : ℝ) ^ 2 := by
      have hscale : 0 ≤ 4 / ((k : ℝ) * (n : ℝ)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb hscale
      have hL_eq :
          (4 / ((k : ℝ) * (n : ℝ))) *
              ((1 - δ) * ((k : ℝ) / ((k : ℝ) + 2)) *
                (((2 : ℝ) ^ n / pNormBallUnitCoeff k 2) ^ (1 / (k : ℝ))) ^ (2 : ℝ)) =
            (1 - δ) * ((4 / (((k : ℝ) + 2) * (n : ℝ))) *
              (((2 : ℝ) ^ n / pNormBallUnitCoeff k 2) ^ (1 / (k : ℝ))) ^ (2 : ℝ)) := by
        have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hk_pos.ne', hn_pos.ne', hk2]
      have hR_eq :
          (4 / ((k : ℝ) * (n : ℝ))) * ((k : ℝ) * (M : ℝ) ^ 2 * ((n : ℝ) / 4)) = (M : ℝ) ^ 2 := by
        field_simp [hk_pos.ne', hn_pos.ne']
      linarith [hmul, hL_eq, hR_eq]
    have hsq_bound :
        ((1 - ε) * varianceConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) ^ 2 ≤
          (M : ℝ) ^ 2 := by
      have hpow_eq :
          ((1 - ε) * varianceConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) ^ 2 =
            (1 - δ) * (varianceConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n)) ^ 2 := by
        dsimp only [δ]; ring
      rw [hpow_eq, varianceConst_sq_eq hk hn1]
      exact hsq_ge
    exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg M) hsq_bound

/-- Minimal bound formulation of the variance lower bound. -/
theorem variance_min_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 - ε) * varianceConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤
        (minDistinctSubsetSumBound n k : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := variance_bound hk hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨a, ha⟩ := minDistinctSubsetSumBound_spec n hk
  exact hN₀ n hn (minDistinctSubsetSumBound n k) a ha

/-! ### Main Theorem (`\ref{mainthe}`) and Non-Vacuity Witnesses -/

/-- Piecewise dimensional constant: first moment for $k \le 4$, third moment for $4 < k \le 6$,
and variance for $k > 6$. -/
@[expose]
noncomputable def mainBoundConst (k : ℕ) : ℝ :=
  if k ≤ 4 then firstMomentConst k
  else if k ≤ 6 then thirdMomentConst k
  else varianceConst k

theorem mainBoundConst_def (k : ℕ) :
    mainBoundConst k =
      if k ≤ 4 then firstMomentConst k
      else if k ≤ 6 then thirdMomentConst k
      else varianceConst k :=
  rfl

/-- Positivity of `mainBoundConst k` for every positive dimension `k > 0`. -/
theorem mainBoundConst_pos {k : ℕ} (hk : 0 < k) : 0 < mainBoundConst k := by
  rw [mainBoundConst_def]
  split_ifs
  · exact firstMomentConst_pos hk
  · exact thirdMomentConst_pos hk
  · exact varianceConst_pos hk

/-- Piecewise asymptotic lower bound on $M$ for any $M$-bounded distinct subset sum sequence in
$\mathbb{Z}^k$ ($k > 0$). -/
theorem main_theorem_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (M : ℕ) (a : Fin n → Fin k → ℤ),
      IsBoundedDistinctSubsetSum M a →
      (1 - ε) * mainBoundConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤
        (M : ℝ) := by
  rw [mainBoundConst_def]
  split_ifs
  · exact first_moment_bound hk hε
  · exact third_moment_bound hk hε
  · exact variance_bound hk hε

/-- Minimal bound formulation of the piecewise asymptotic lower bound on
`minDistinctSubsetSumBound n k` for `k > 0`. -/
theorem main_theorem_min_bound {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 - ε) * mainBoundConst k * ((2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) / Real.sqrt n) ≤
        (minDistinctSubsetSumBound n k : ℝ) := by
  rw [mainBoundConst_def]
  split_ifs
  · exact first_moment_min_bound hk hε
  · exact third_moment_min_bound hk hε
  · exact variance_min_bound hk hε

/-- Non-vacuity witness: for every `n` and positive dimension `k > 0`, `IsBoundedDistinctSubsetSum`
is inhabited by a genuine bounded distinct subset sum sequence with `M ≥ 1`. -/
theorem isBoundedDistinctSubsetSum_nonvacuous (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ M : ℕ, ∃ a : Fin n → Fin k → ℤ, 0 < M ∧ IsBoundedDistinctSubsetSum M a :=
  ⟨2 ^ n, (exists_isBoundedDistinctSubsetSum n hk).choose, by positivity,
    (exists_isBoundedDistinctSubsetSum n hk).choose_spec⟩

/-- Concrete non-degenerate `2`-dimensional witness: standard basis vectors `(1, 0), (0, 1) ∈ ℤ^2`
form a `1`-bounded distinct subset sum sequence (`minDistinctSubsetSumBound 2 2 ≤ 1`). -/
theorem witness_2d_isBoundedDistinctSubsetSum :
    IsBoundedDistinctSubsetSum 1 (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℤ) := by
  refine ⟨fun i j ↦ ?_, fun A B hAB ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · ext i
    fin_cases i
    · have h0 := congr_fun hAB 0
      simp only [Finset.sum_apply] at h0
      have hsum_eq : ∀ S : Finset (Fin 2),
          ∑ x ∈ S, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℤ) x 0 =
            if (0 : Fin 2) ∈ S then 1 else 0 := fun S ↦ by
        rw [← Finset.inter_univ S, Finset.inter_comm, ← Finset.sum_ite_mem, Fin.sum_univ_two]
        simp
      rw [hsum_eq A, hsum_eq B] at h0
      by_cases ha0 : (0 : Fin 2) ∈ A <;> by_cases hb0 : (0 : Fin 2) ∈ B <;> simp_all
    · have h1 := congr_fun hAB 1
      simp only [Finset.sum_apply] at h1
      have hsum_eq : ∀ S : Finset (Fin 2),
          ∑ x ∈ S, (![![1, 0], ![0, 1]] : Fin 2 → Fin 2 → ℤ) x 1 =
            if (1 : Fin 2) ∈ S then 1 else 0 := fun S ↦ by
        rw [← Finset.inter_univ S, Finset.inter_comm, ← Finset.sum_ite_mem, Fin.sum_univ_two]
        simp
      rw [hsum_eq A, hsum_eq B] at h1
      by_cases ha1 : (1 : Fin 2) ∈ A <;> by_cases hb1 : (1 : Fin 2) ∈ B <;> simp_all

/-- Concrete upper bound `minDistinctSubsetSumBound 2 2 ≤ 1` witnessed by standard basis
vectors in `ℤ^2`. -/
theorem minDistinctSubsetSumBound_2_2_le : minDistinctSubsetSumBound 2 2 ≤ 1 :=
  minDistinctSubsetSumBound_le witness_2d_isBoundedDistinctSubsetSum

/-! ### Exact Constant Comparison for Remark `[Theorem \ref{mainthe}]` ($k = 5, 6$) -/

private lemma gamma_four_thirds_mul_gamma_five_thirds :
    Real.Gamma (4 / 3) * Real.Gamma (5 / 3) = 4 * Real.pi / (9 * Real.sqrt 3) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have h1m : (1 : ℝ) - 1 / 3 = 2 / 3 := by ring
  have hsin : Real.sin (Real.pi * (1 / 3)) = Real.sqrt 3 / 2 := by
    rw [mul_one_div, Real.sin_pi_div_three]
  rw [h1m, hsin] at href
  have h43 : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by ring, Real.Gamma_add_one (by norm_num)]
  have h53 : Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
    rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by ring, Real.Gamma_add_one (by norm_num)]
  rw [h43, h53]
  calc ((1 / 3 : ℝ) * Real.Gamma (1 / 3)) * ((2 / 3 : ℝ) * Real.Gamma (2 / 3))
      = (2 / 9 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by ring
    _ = (2 / 9 : ℝ) * (Real.pi / (Real.sqrt 3 / 2)) := by rw [href]
    _ = 4 * Real.pi / (9 * Real.sqrt 3) := by ring

private lemma gamma_five_thirds_le_sqrt_gamma_four_thirds :
    Real.Gamma (5 / 3) ≤ Real.sqrt (Real.Gamma (4 / 3)) := by
  have hg43 : 0 < Real.Gamma (4 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  let c : ℝ := 1 / Real.sqrt (Real.Gamma (4 / 3))
  have hc : 0 < c := by dsimp only [c]; positivity
  let f1 : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ ((4 / 3 : ℝ) - 1)
  let f2 : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ ((5 / 3 : ℝ) - 1)
  let f3 : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ ((2 : ℝ) - 1)
  have hi1 : IntegrableOn f1 (Set.Ioi 0) := Real.GammaIntegral_convergent (by norm_num)
  have hi2 : IntegrableOn f2 (Set.Ioi 0) := Real.GammaIntegral_convergent (by norm_num)
  have hi3 : IntegrableOn f3 (Set.Ioi 0) := Real.GammaIntegral_convergent (by norm_num)
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), (2 * c) * f2 t ≤ c ^ 2 * f1 t + f3 t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    let v : ℝ := t ^ (1 / 3 : ℝ)
    have hv0 : 0 ≤ v := Real.rpow_nonneg ht0.le _
    have hv2 : v ^ 2 = t ^ ((5 / 3 : ℝ) - 1) := by
      dsimp only [v]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
      norm_num
    have hv1 : v = t ^ ((4 / 3 : ℝ) - 1) := by
      dsimp only [v]
      norm_num
    have hv3 : v ^ 3 = t ^ ((2 : ℝ) - 1) := by
      dsimp only [v]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ht0.le]
      norm_num
    have hpoly : 2 * c * v ^ 2 ≤ c ^ 2 * v + v ^ 3 := by
      have hsq : 0 ≤ v * (c - v) ^ 2 := mul_nonneg hv0 (sq_nonneg _)
      linarith
    dsimp only [f1, f2, f3]
    rw [← hv1, ← hv2, ← hv3]
    have hexp : 0 ≤ Real.exp (-t) := (Real.exp_pos (-t)).le
    nlinarith
  have hint_le :
      ∫ t in Set.Ioi (0 : ℝ), (2 * c) * f2 t ≤
        ∫ t in Set.Ioi (0 : ℝ), (c ^ 2 * f1 t + f3 t) :=
    MeasureTheory.setIntegral_mono_on (hi2.const_mul (2 * c))
      ((hi1.const_mul (c ^ 2)).add hi3) measurableSet_Ioi hpt
  have hL : ∫ t in Set.Ioi (0 : ℝ), (2 * c) * f2 t = 2 * c * Real.Gamma (5 / 3) := by
    rw [MeasureTheory.integral_const_mul, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 3)]
  have hR : ∫ t in Set.Ioi (0 : ℝ), (c ^ 2 * f1 t + f3 t) =
      c ^ 2 * Real.Gamma (4 / 3) + 1 := by
    rw [MeasureTheory.integral_add (hi1.const_mul (c ^ 2)) hi3,
      MeasureTheory.integral_const_mul, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 4 / 3),
      ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 2)]
    have hg2 : Real.Gamma 2 = 1 := Real.Gamma_two
    rw [hg2]
  have hbound : 2 * c * Real.Gamma (5 / 3) ≤ 2 := by
    have hc2 : c ^ 2 * Real.Gamma (4 / 3) = 1 := by
      dsimp only [c]
      rw [div_pow, one_pow, Real.sq_sqrt hg43.le, one_div_mul_cancel hg43.ne']
    linarith [hint_le, hL, hR, hc2]
  have hdiv : Real.Gamma (5 / 3) ≤ 1 / c := by
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ (1 / (2 * c)))
    have heq1 : (1 / (2 * c)) * (2 * c * Real.Gamma (5 / 3)) = Real.Gamma (5 / 3) := by
      field_simp [hc.ne']
    have heq2 : (1 / (2 * c)) * 2 = 1 / c := by field_simp [hc.ne']
    linarith
  have hcinv : 1 / c = Real.sqrt (Real.Gamma (4 / 3)) := by
    dsimp only [c]; exact one_div_one_div _
  exact hcinv ▸ hdiv

private lemma gamma_four_thirds_lower_bound :
    (4 * Real.pi / (9 * Real.sqrt 3)) ^ (2 / 3 : ℝ) ≤ Real.Gamma (4 / 3) := by
  have hg43 : 0 < Real.Gamma (4 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hprod := gamma_four_thirds_mul_gamma_five_thirds
  have hle := gamma_five_thirds_le_sqrt_gamma_four_thirds
  have hcubed : 4 * Real.pi / (9 * Real.sqrt 3) ≤
      Real.Gamma (4 / 3) * Real.sqrt (Real.Gamma (4 / 3)) := by
    calc 4 * Real.pi / (9 * Real.sqrt 3)
        = Real.Gamma (4 / 3) * Real.Gamma (5 / 3) := hprod.symm
      _ ≤ Real.Gamma (4 / 3) * Real.sqrt (Real.Gamma (4 / 3)) :=
          mul_le_mul_of_nonneg_left hle hg43.le
  have hrpow :
      Real.Gamma (4 / 3) * Real.sqrt (Real.Gamma (4 / 3)) = Real.Gamma (4 / 3) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    nth_rw 1 [← Real.rpow_one (Real.Gamma (4 / 3))]
    rw [← Real.rpow_add hg43]
    norm_num
  rw [hrpow] at hcubed
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpow := Real.rpow_le_rpow (by positivity) hcubed (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← Real.rpow_mul hg43.le, show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
    at hpow
  exact hpow

private lemma gamma_seven_halves :
    Real.Gamma ((5 : ℝ) / 2 + 1) = (15 / 8 : ℝ) * Real.sqrt Real.pi := by
  have h2 : Real.Gamma (5 / 2 + 1) = (5 / 2 : ℝ) * Real.Gamma (5 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have h3 : Real.Gamma (5 / 2) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num)]
  have h4 : Real.Gamma (3 / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num)]
  rw [show ((5 : ℝ) / 2 + 1) = 5 / 2 + 1 by rfl, h2, h3, h4, Real.Gamma_one_half_eq]
  ring

/-- Exact constant comparison at `k = 5`: `thirdMomentConst 5 < varianceConst 5`. -/
theorem thirdMomentConst_lt_varianceConst_five :
    thirdMomentConst 5 < varianceConst 5 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg43_pos : 0 < Real.Gamma (4 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg83_pos : 0 < Real.Gamma (8 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hg83_mul : Real.Gamma (8 / 3) * Real.Gamma (4 / 3) =
      (20 / 27 : ℝ) * Real.pi / Real.sqrt 3 := by
    have h83 : Real.Gamma (8 / 3) = (5 / 3 : ℝ) * Real.Gamma (5 / 3) := by
      rw [show (8 / 3 : ℝ) = 5 / 3 + 1 by ring, Real.Gamma_add_one (by norm_num)]
    rw [h83, mul_assoc, mul_comm (Real.Gamma (5 / 3)) _, gamma_four_thirds_mul_gamma_five_thirds]
    ring
  have hc3_pow :
      (thirdMomentConst 5) ^ 30 =
        (1 / (8 : ℝ) ^ 10) * (Real.pi / 8) ^ 5 *
            ((20 / 27 : ℝ) * Real.pi / Real.sqrt 3) ^ 6 /
          (Real.Gamma (4 / 3)) ^ 36 := by
    rw [thirdMomentConst_def]
    have h53 : (((5 : ℕ) : ℝ) + 3) / 3 = (8 / 3 : ℝ) := by norm_num
    have hk5 : ((5 : ℕ) : ℝ) + 3 = (8 : ℝ) := by norm_num
    rw [h53, hk5]
    have hp1 : ((8 : ℝ) ^ (1 / 3 : ℝ)) ^ 30 = (8 : ℝ) ^ 10 := by
      rw [← Real.rpow_natCast _ 30, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hp2 : ((Real.pi / 8) ^ (1 / 6 : ℝ)) ^ 30 = (Real.pi / 8) ^ 5 := by
      rw [← Real.rpow_natCast _ 30, ← Real.rpow_mul (by positivity)]
      norm_num
    have hp3 : ((Real.Gamma (8 / 3)) ^ (1 / ((5 : ℕ) : ℝ))) ^ 30 = (Real.Gamma (8 / 3)) ^ 6 := by
      rw [← Real.rpow_natCast _ 30, ← Real.rpow_mul hg83_pos.le]
      norm_num
    rw [mul_pow, mul_pow, div_pow, div_pow, one_pow, hp1, hp2, hp3]
    have hsub : Real.Gamma (8 / 3) = ((20 / 27 : ℝ) * Real.pi / Real.sqrt 3) / Real.Gamma (4 / 3) :=
      eq_div_of_mul_eq hg43_pos.ne' hg83_mul
    rw [hsub, div_pow]
    ring
  have hg43_36 :
      (4 * Real.pi / (9 * Real.sqrt 3)) ^ 24 ≤ (Real.Gamma (4 / 3)) ^ 36 := by
    have h1 := pow_le_pow_left₀ (by positivity) gamma_four_thirds_lower_bound 36
    have h2 : ((4 * Real.pi / (9 * Real.sqrt 3)) ^ (2 / 3 : ℝ)) ^ 36 =
        (4 * Real.pi / (9 * Real.sqrt 3)) ^ 24 := by
      rw [← Real.rpow_natCast _ 36, ← Real.rpow_mul (by positivity)]
      norm_num
    exact h2 ▸ h1
  have hsqrt3_6 : (Real.sqrt 3) ^ 6 = (27 : ℝ) := by
    have h1 : (Real.sqrt 3) ^ 6 = ((Real.sqrt 3) ^ 2) ^ 3 := by ring
    rw [h1, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsqrt3_24 : (Real.sqrt 3) ^ 24 = (531441 : ℝ) := by
    have h1 : (Real.sqrt 3) ^ 24 = ((Real.sqrt 3) ^ 2) ^ 12 := by ring
    rw [h1, Real.sq_sqrt (by norm_num)]
    norm_num
  have hc3_ub :
      (thirdMomentConst 5) ^ 30 ≤
        ((1 / (8 : ℝ) ^ 10) * (3.141593 / 8) ^ 5 * ((20 / 27 : ℝ) * 3.141593) ^ 6 / 27) /
          ((4 * 3.141592 / 9) ^ 24 / 531441) := by
    rw [hc3_pow]
    have hnum_le :
        (1 / (8 : ℝ) ^ 10) * (Real.pi / 8) ^ 5 * ((20 / 27 : ℝ) * Real.pi / Real.sqrt 3) ^ 6 ≤
          (1 / (8 : ℝ) ^ 10) * (3.141593 / 8) ^ 5 * ((20 / 27 : ℝ) * 3.141593) ^ 6 / 27 := by
      simp only [div_pow, hsqrt3_6]
      have h1 : Real.pi ^ 5 / (8 : ℝ) ^ 5 ≤ (3.141593 : ℝ) ^ 5 / (8 : ℝ) ^ 5 := by
        have hp5 := pow_le_pow_left₀ hpi_pos.le hpi_hi.le 5
        linarith
      have h2 : ((20 / 27 : ℝ) * Real.pi) ^ 6 ≤ ((20 / 27 : ℝ) * 3.141593) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 6
      have h3 : (1 / (8 : ℝ) ^ 10) * (Real.pi ^ 5 / 8 ^ 5) *
            (((20 / 27 : ℝ) * Real.pi) ^ 6 / 27) ≤
          (1 / (8 : ℝ) ^ 10) * (3.141593 ^ 5 / 8 ^ 5) *
            (((20 / 27 : ℝ) * 3.141593) ^ 6 / 27) := by
        gcongr
      linarith
    have hden_ge : (4 * (3.141592 : ℝ) / 9) ^ 24 / 531441 ≤ (Real.Gamma (4 / 3)) ^ 36 := by
      have h1 : (4 * (3.141592 : ℝ) / (9 * Real.sqrt 3)) ^ 24 ≤
          (4 * Real.pi / (9 * Real.sqrt 3)) ^ 24 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 24
        gcongr
      have h2 : (4 * (3.141592 : ℝ) / (9 * Real.sqrt 3)) ^ 24 =
          (4 * (3.141592 : ℝ) / 9) ^ 24 / 531441 := by
        rw [show (4 * (3.141592 : ℝ) / (9 * Real.sqrt 3)) =
            (4 * 3.141592 / 9) / Real.sqrt 3 by ring, div_pow, hsqrt3_24]
      exact h2 ▸ (h1.trans hg43_36)
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  have hc2_pow :
      (varianceConst 5) ^ 30 =
        (1 / (7 : ℝ) ^ 15) * 4 ^ 15 * (15 / 8 : ℝ) ^ 6 / Real.pi ^ 12 := by
    rw [varianceConst_def, show ((5 : ℕ) : ℝ) + 2 = 7 by norm_num,
      show ((5 : ℕ) : ℝ) / 2 + 1 = (5 : ℝ) / 2 + 1 by norm_num, gamma_seven_halves]
    have hp1 : (Real.sqrt 7) ^ 30 = (7 : ℝ) ^ 15 := by
      rw [show (Real.sqrt 7) ^ 30 = ((Real.sqrt 7) ^ 2) ^ 15 by ring, Real.sq_sqrt (by norm_num)]
    have hp2 : (Real.sqrt (4 / Real.pi)) ^ 30 = (4 / Real.pi) ^ 15 := by
      rw [show (Real.sqrt (4 / Real.pi)) ^ 30 = ((Real.sqrt (4 / Real.pi)) ^ 2) ^ 15 by ring,
        Real.sq_sqrt (by positivity)]
    have hp3 : (((15 / 8 : ℝ) * Real.sqrt Real.pi) ^ (1 / ((5 : ℕ) : ℝ))) ^ 30 =
        (15 / 8 : ℝ) ^ 6 * Real.pi ^ 3 := by
      rw [← Real.rpow_natCast _ 30, ← Real.rpow_mul (by positivity)]
      norm_num [mul_pow]
      rw [show (Real.sqrt Real.pi) ^ 6 = ((Real.sqrt Real.pi) ^ 2) ^ 3 by ring,
        Real.sq_sqrt hpi_pos.le]
    rw [mul_pow, mul_pow, div_pow, one_pow, hp1, hp2, hp3, div_pow]
    field_simp [hpi_pos.ne']
  have hc2_lb :
      (1 / (7 : ℝ) ^ 15) * 4 ^ 15 * (15 / 8 : ℝ) ^ 6 / (3.141593 : ℝ) ^ 12 ≤
        (varianceConst 5) ^ 30 := by
    rw [hc2_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hpi_pos.le hpi_hi.le 12)
  have hnum_lt :
      ((1 / (8 : ℝ) ^ 10) * (3.141593 / 8) ^ 5 * ((20 / 27 : ℝ) * 3.141593) ^ 6 / 27) /
          ((4 * 3.141592 / 9) ^ 24 / 531441) <
        (1 / (7 : ℝ) ^ 15) * 4 ^ 15 * (15 / 8 : ℝ) ^ 6 / (3.141593 : ℝ) ^ 12 := by
    norm_num
  have hpow_lt : (thirdMomentConst 5) ^ 30 < (varianceConst 5) ^ 30 :=
    (hc3_ub.trans_lt hnum_lt).trans_le hc2_lb
  exact lt_of_pow_lt_pow_left₀ 30 (varianceConst_pos (by norm_num)).le hpow_lt

/-- Exact constant comparison at `k = 5`: `varianceConst 5 < firstMomentConst 5`. -/
theorem varianceConst_lt_firstMomentConst_five :
    varianceConst 5 < firstMomentConst 5 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hc2_pow :
      (varianceConst 5) ^ 10 =
        (1 / (7 : ℝ) ^ 5) * 4 ^ 5 * (15 / 8 : ℝ) ^ 2 / Real.pi ^ 4 := by
    rw [varianceConst_def, show ((5 : ℕ) : ℝ) + 2 = 7 by norm_num,
      show ((5 : ℕ) : ℝ) / 2 + 1 = (5 : ℝ) / 2 + 1 by norm_num, gamma_seven_halves]
    have hp1 : (Real.sqrt 7) ^ 10 = (7 : ℝ) ^ 5 := by
      rw [show (Real.sqrt 7) ^ 10 = ((Real.sqrt 7) ^ 2) ^ 5 by ring, Real.sq_sqrt (by norm_num)]
    have hp2 : (Real.sqrt (4 / Real.pi)) ^ 10 = (4 / Real.pi) ^ 5 := by
      rw [show (Real.sqrt (4 / Real.pi)) ^ 10 = ((Real.sqrt (4 / Real.pi)) ^ 2) ^ 5 by ring,
        Real.sq_sqrt (by positivity)]
    have hp3 : (((15 / 8 : ℝ) * Real.sqrt Real.pi) ^ (1 / ((5 : ℕ) : ℝ))) ^ 10 =
        (15 / 8 : ℝ) ^ 2 * Real.pi := by
      rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity)]
      norm_num [mul_pow, Real.sq_sqrt hpi_pos.le]
    rw [mul_pow, mul_pow, div_pow, one_pow, hp1, hp2, hp3, div_pow]
    field_simp [hpi_pos.ne']
  have hc1_pow :
      (firstMomentConst 5) ^ 10 =
        (1 / (6 : ℝ) ^ 10) * (Real.pi / 2) ^ 5 * (120 : ℝ) ^ 2 := by
    rw [firstMomentConst_def]
    have hk5 : ((5 : ℕ) : ℝ) + 1 = 6 := by norm_num
    have hfac : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hk5, hfac]
    have hp1 : (Real.sqrt (Real.pi / 2)) ^ 10 = (Real.pi / 2) ^ 5 := by
      rw [show (Real.sqrt (Real.pi / 2)) ^ 10 = ((Real.sqrt (Real.pi / 2)) ^ 2) ^ 5 by ring,
        Real.sq_sqrt (by positivity)]
    have hp2 : ((120 : ℝ) ^ (1 / ((5 : ℕ) : ℝ))) ^ 10 = (120 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, mul_pow, div_pow, one_pow, hp1, hp2]
  have hc2_ub :
      (varianceConst 5) ^ 10 ≤
        (1 / (7 : ℝ) ^ 5) * 4 ^ 5 * (15 / 8 : ℝ) ^ 2 / (3.141592 : ℝ) ^ 4 := by
    rw [hc2_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hpi_lo.le 4)
  have hc1_lb :
      (1 / (6 : ℝ) ^ 10) * ((3.141592 : ℝ) / 2) ^ 5 * (120 : ℝ) ^ 2 ≤
        (firstMomentConst 5) ^ 10 := by
    rw [hc1_pow]
    have h1 : ((3.141592 : ℝ) / 2) ^ 5 ≤ (Real.pi / 2) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 5
    gcongr
  have hnum_lt :
      (1 / (7 : ℝ) ^ 5) * 4 ^ 5 * (15 / 8 : ℝ) ^ 2 / (3.141592 : ℝ) ^ 4 <
        (1 / (6 : ℝ) ^ 10) * ((3.141592 : ℝ) / 2) ^ 5 * (120 : ℝ) ^ 2 := by
    norm_num
  have hpow_lt : (varianceConst 5) ^ 10 < (firstMomentConst 5) ^ 10 :=
    (hc2_ub.trans_lt hnum_lt).trans_le hc1_lb
  exact lt_of_pow_lt_pow_left₀ 10 (firstMomentConst_pos (by norm_num)).le hpow_lt

private lemma firstMomentConst_six_pow_six :
    (firstMomentConst 6) ^ 6 = (1 / (7 : ℝ) ^ 6) * (Real.pi / 2) ^ 3 * 720 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [firstMomentConst_def]
  have hk6 : ((6 : ℕ) : ℝ) + 1 = 7 := by norm_num
  have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hk6, hfac]
  have hp1 : (Real.sqrt (Real.pi / 2)) ^ 6 = (Real.pi / 2) ^ 3 := by
    rw [show (Real.sqrt (Real.pi / 2)) ^ 6 = ((Real.sqrt (Real.pi / 2)) ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by positivity)]
  have hp2 : ((720 : ℝ) ^ (1 / ((6 : ℕ) : ℝ))) ^ 6 = 720 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [mul_pow, mul_pow, div_pow, one_pow, hp1, hp2]

/-- Exact constant comparison at `k = 6`: `thirdMomentConst 6 < firstMomentConst 6`. -/
theorem thirdMomentConst_lt_firstMomentConst_six :
    thirdMomentConst 6 < firstMomentConst 6 := by
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hg3_val : Real.Gamma ((((6 : ℕ) : ℝ) + 3) / 3) = 2 := by
    have heq : (((6 : ℕ) : ℝ) + 3) / 3 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [heq, Real.Gamma_nat_eq_factorial]
    norm_num
  have hc3_pow :
      (thirdMomentConst 6) ^ 6 = (Real.pi / 324) / (Real.Gamma (4 / 3)) ^ 6 := by
    rw [thirdMomentConst_def, hg3_val, show ((6 : ℕ) : ℝ) + 3 = (9 : ℝ) by norm_num]
    have hp1 : ((9 : ℝ) ^ (1 / 3 : ℝ)) ^ 6 = (81 : ℝ) := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hp2 : ((Real.pi / 8) ^ (1 / 6 : ℝ)) ^ 6 = Real.pi / 8 := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
      norm_num
    have hp3 : ((2 : ℝ) ^ (1 / ((6 : ℕ) : ℝ))) ^ 6 = 2 := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, mul_pow, div_pow, div_pow, one_pow, hp1, hp2, hp3]
    ring
  have hg43_6 :
      (4 * Real.pi / 9) ^ 4 / 9 ≤ (Real.Gamma (4 / 3)) ^ 6 := by
    have h1 := pow_le_pow_left₀ (by positivity) gamma_four_thirds_lower_bound 6
    have h2 : ((4 * Real.pi / (9 * Real.sqrt 3)) ^ (2 / 3 : ℝ)) ^ 6 =
        (4 * Real.pi / (9 * Real.sqrt 3)) ^ 4 := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : (4 * Real.pi / (9 * Real.sqrt 3)) ^ 4 = (4 * Real.pi / 9) ^ 4 / 9 := by
      rw [show 4 * Real.pi / (9 * Real.sqrt 3) = (4 * Real.pi / 9) / Real.sqrt 3 by ring,
        div_pow, show (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by norm_num)]
      norm_num
    exact (h3 ▸ h2 ▸ h1)
  have hc3_ub :
      (thirdMomentConst 6) ^ 6 ≤ (3.141593 / 324) / ((4 * 3.141592 / 9) ^ 4 / 9) := by
    rw [hc3_pow]
    have hnum_le : Real.pi / 324 ≤ 3.141593 / 324 := by linarith
    have hden_ge : (4 * (3.141592 : ℝ) / 9) ^ 4 / 9 ≤ (Real.Gamma (4 / 3)) ^ 6 := by
      refine le_trans ?_ hg43_6
      gcongr
    exact div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  have hc1_lb :
      (1 / (7 : ℝ) ^ 6) * ((3.141592 : ℝ) / 2) ^ 3 * 720 ≤ (firstMomentConst 6) ^ 6 := by
    rw [firstMomentConst_six_pow_six]
    have h1 : ((3.141592 : ℝ) / 2) ^ 3 ≤ (Real.pi / 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    gcongr
  have hnum_lt :
      (3.141593 / 324) / ((4 * (3.141592 : ℝ) / 9) ^ 4 / 9) <
        (1 / (7 : ℝ) ^ 6) * (3.141592 / 2) ^ 3 * 720 := by
    norm_num
  have hpow_lt : (thirdMomentConst 6) ^ 6 < (firstMomentConst 6) ^ 6 :=
    (hc3_ub.trans_lt hnum_lt).trans_le hc1_lb
  exact lt_of_pow_lt_pow_left₀ 6 (firstMomentConst_pos (by norm_num)).le hpow_lt

/-- Exact constant comparison at `k = 6`: `firstMomentConst 6 < varianceConst 6`. -/
theorem firstMomentConst_lt_varianceConst_six :
    firstMomentConst 6 < varianceConst 6 := by
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hg4_val : Real.Gamma (((6 : ℕ) : ℝ) / 2 + 1) = 6 := by
    have heq : (((6 : ℕ) : ℝ) / 2 + 1) = ((3 : ℕ) : ℝ) + 1 := by norm_num
    rw [heq, Real.Gamma_nat_eq_factorial]
    norm_num
  have hc2_pow :
      (varianceConst 6) ^ 6 = (1 / (8 : ℝ) ^ 3) * (4 / Real.pi) ^ 3 * 6 := by
    rw [varianceConst_def, hg4_val, show ((6 : ℕ) : ℝ) + 2 = 8 by norm_num]
    have hp1 : (Real.sqrt 8) ^ 6 = (8 : ℝ) ^ 3 := by
      rw [show (Real.sqrt 8) ^ 6 = ((Real.sqrt 8) ^ 2) ^ 3 by ring, Real.sq_sqrt (by norm_num)]
    have hp2 : (Real.sqrt (4 / Real.pi)) ^ 6 = (4 / Real.pi) ^ 3 := by
      rw [show (Real.sqrt (4 / Real.pi)) ^ 6 = ((Real.sqrt (4 / Real.pi)) ^ 2) ^ 3 by ring,
        Real.sq_sqrt (by positivity)]
    have hp3 : ((6 : ℝ) ^ (1 / ((6 : ℕ) : ℝ))) ^ 6 = 6 := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [mul_pow, mul_pow, div_pow, one_pow, hp1, hp2, hp3]
  have hc1_ub :
      (firstMomentConst 6) ^ 6 ≤ (1 / (7 : ℝ) ^ 6) * ((3.141593 : ℝ) / 2) ^ 3 * 720 := by
    rw [firstMomentConst_six_pow_six]
    have h1 : (Real.pi / 2) ^ 3 ≤ ((3.141593 : ℝ) / 2) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    gcongr
  have hc2_lb :
      (1 / (8 : ℝ) ^ 3) * (4 / (3.141593 : ℝ)) ^ 3 * 6 ≤ (varianceConst 6) ^ 6 := by
    rw [hc2_pow]
    have h1 : 4 / (3.141593 : ℝ) ≤ 4 / Real.pi :=
      div_le_div_of_nonneg_left (by norm_num) hpi_pos hpi_hi.le
    have h2 : (4 / (3.141593 : ℝ)) ^ 3 ≤ (4 / Real.pi) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    gcongr
  have hnum_lt :
      (1 / (7 : ℝ) ^ 6) * ((3.141593 : ℝ) / 2) ^ 3 * 720 <
        (1 / (8 : ℝ) ^ 3) * (4 / (3.141593 : ℝ)) ^ 3 * 6 := by
    norm_num
  have hpow_lt : (firstMomentConst 6) ^ 6 < (varianceConst 6) ^ 6 :=
    (hc1_ub.trans_lt hnum_lt).trans_le hc2_lb
  exact lt_of_pow_lt_pow_left₀ 6 (varianceConst_pos (by norm_num)).le hpow_lt

end Papers.arxiv_2510_06032
