module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resonance Sets, Stationary Midpoint Resonances, and Small Combs ($n = 2, 3, 4$)

Formalization of Section 4 (introductory properties and Subsection 4.1, `main.tex:461-564`)
of `arXiv:2503.23837v1`:
- Transmission resonance set $\mathcal{R}_n^\theta \subseteq (0, \pi)$ of local maxima of
  $k \mapsto T_n(\theta, k)$.
- Stationary resonance at $k = \pi / 2$ for even $n$ via
  $M(\theta, \frac{\pi(m+1)}{2}) M(\theta, \frac{\pi m}{2}) = I$.
- Hyperbolic parameterization $\theta = e^\kappa$ ($\kappa = \log \theta$).
- Explicit scattering amplitudes, transmission probabilities, and resonance sets
  $\mathcal{R}_n^\theta$ for $n = 2, 3, 4$ (`main.tex`, eqs. `(4.1)`–`(4.5)`).

## Source correspondence

- `main.tex`, Section 4 (`\label{sec:transmission-resonances}`,
  lines 461–564, eqs. `(4.1)`–`(4.5)`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter Topology

/-! ### Transmission resonance set and stationary resonance at $k = \pi / 2$ -/

/-- The set $\mathcal{R}_n^\theta \subseteq (0, \pi)$ of transmission resonances, defined as
the local maxima of $k \mapsto T_n(\theta, k)$ on $(0, \pi)$ (`main.tex:461-464`). -/
def resonanceSet (θ : ℝ) (n : ℕ) : Set ℝ :=
  {k ∈ Set.Ioo 0 Real.pi | IsLocalMax (fun x => transmissionProb θ x n) k}

theorem mem_resonanceSet_iff (θ : ℝ) (n : ℕ) (k : ℝ) :
    k ∈ resonanceSet θ n ↔
      k ∈ Set.Ioo 0 Real.pi ∧ IsLocalMax (fun x => transmissionProb θ x n) k :=
  Iff.rfl

/-- Any point $k \in (0, \pi)$ where $T_n(\theta, k) = 1$ is a global (hence local) maximum and
belongs to $\mathcal{R}_n^\theta$ (`main.tex:464, 667`). -/
theorem mem_resonanceSet_of_transmissionProb_eq_one
    {θ : ℝ} (hθ : θ ≠ 0) {n : ℕ} {k : ℝ} (hk : k ∈ Set.Ioo 0 Real.pi)
    (h1 : transmissionProb θ k n = 1) :
    k ∈ resonanceSet θ n := by
  refine ⟨hk, Filter.Eventually.of_forall fun x => ?_⟩
  dsimp only
  rw [h1]
  exact transmissionProb_le_one hθ x n

private lemma exp_two_I_mul_pi_mul_nat_div_two (r : ℕ) :
    Complex.exp (2 * Complex.I * ((Real.pi * (r : ℝ) / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ r := by
  have h : 2 * Complex.I * ((Real.pi * (r : ℝ) / 2 : ℝ) : ℂ) =
      (r : ℂ) * (Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

private lemma exp_neg_two_I_mul_pi_mul_nat_div_two (r : ℕ) :
    Complex.exp (-2 * Complex.I * ((Real.pi * (r : ℝ) / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ r := by
  have h : -2 * Complex.I * ((Real.pi * (r : ℝ) / 2 : ℝ) : ℂ) =
      (r : ℂ) * (-Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul]
  have hneg : Complex.exp (-Real.pi * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hneg]

/-- Identity $M(\theta, \frac{\pi(m+1)}{2}) M(\theta, \frac{\pi m}{2}) = I$
(`main.tex:468-476`). -/
theorem singleTransferMatrix_pi_div_two_mul_succ {θ : ℝ} (hθ : θ ≠ 0) (m : ℕ) :
    singleTransferMatrix θ (Real.pi * ((m + 1 : ℕ) : ℝ) / 2) *
      singleTransferMatrix θ (Real.pi * (m : ℝ) / 2) = 1 := by
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hsign : ((-1 : ℂ) ^ (m + 1)) * ((-1 : ℂ) ^ m) = -1 := by
    rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_add, pow_mul]
    norm_num
  have hpow : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by
    rw [pow_succ]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, singleTransferMatrix_apply_00,
      singleTransferMatrix_apply_01, singleTransferMatrix_apply_10,
      singleTransferMatrix_apply_11, exp_two_I_mul_pi_mul_nat_div_two,
      exp_neg_two_I_mul_pi_mul_nat_div_two, Matrix.one_apply, Fin.zero_eta, Fin.mk_one]
  · push_cast
    calc
      1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
          1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (-1 : ℂ) ^ (m + 1) *
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (-1 : ℂ) ^ m)
        = (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) ^ 2 +
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) ^ 2 *
              (((-1 : ℂ) ^ (m + 1)) * ((-1 : ℂ) ^ m)) := by ring
      _ = (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) ^ 2 -
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) ^ 2 := by rw [hsign]; ring
      _ = 1 := by field_simp [hθC]; ring
  · simp only [Fin.isValue, zero_ne_one, ↓reduceIte]
    rw [hpow]
    ring
  · simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    rw [hpow]
    ring
  · push_cast
    calc
      1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (-1 : ℂ) ^ (m + 1) *
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (-1 : ℂ) ^ m) +
          1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1))
        = (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) ^ 2 +
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) ^ 2 *
              (((-1 : ℂ) ^ (m + 1)) * ((-1 : ℂ) ^ m)) := by ring
      _ = (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) ^ 2 -
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) ^ 2 := by rw [hsign]; ring
      _ = 1 := by field_simp [hθC]; ring

/-- For every even number $2m$ of interactions, $M_{2m}(\theta, \pi/2) = I$ and
$T_{2m}(\theta, \pi/2) = 1$, so $\pi/2 \in \mathcal{R}_{2m}^\theta$ (`main.tex:476-477`). -/
theorem combTransferMatrix_even_pi_div_two {θ : ℝ} (hθ : θ ≠ 0) (m : ℕ) :
    combTransferMatrix θ (Real.pi / 2) (2 * m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, combTransferMatrix_succ,
      combTransferMatrix_succ, ih, mul_one]
    have harg1 : ((2 * m + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi * (((2 * m) + 1 : ℕ) : ℝ) / 2 := by
      push_cast
      ring
    have harg0 : ((2 * m : ℕ) : ℝ) * (Real.pi / 2) =
        Real.pi * ((2 * m : ℕ) : ℝ) / 2 := by
      push_cast
      ring
    rw [harg1, harg0]
    exact singleTransferMatrix_pi_div_two_mul_succ hθ (2 * m)

theorem transmissionProb_even_pi_div_two {θ : ℝ} (hθ : θ ≠ 0) (m : ℕ) :
    transmissionProb θ (Real.pi / 2) (2 * m) = 1 := by
  rw [transmissionProb_def, transmissionAmp_def, invTransmissionAmp_def,
    combTransferMatrix_even_pi_div_two hθ m]
  simp

theorem pi_div_two_mem_resonanceSet_even {θ : ℝ} (hθ : θ ≠ 0) (m : ℕ) :
    Real.pi / 2 ∈ resonanceSet θ (2 * m) := by
  refine mem_resonanceSet_of_transmissionProb_eq_one hθ ?_ (transmissionProb_even_pi_div_two hθ m)
  constructor <;> linarith [Real.pi_pos]

/-! ### Hyperbolic parameterization $\theta = e^\kappa$ and small-$n$ formulas (Subsection 4.1) -/

/-- Hyperbolic parameterization identities for $\kappa = \log \theta$ when $\theta > 0$
(`main.tex:481-484`): $\cosh \kappa = \frac{\theta^2 + 1}{2\theta}$ and
$\sinh \kappa = \frac{\theta^2 - 1}{2\theta}$. -/
theorem cosh_log_eq {θ : ℝ} (hθ : 0 < θ) :
    Real.cosh (Real.log θ) = (θ ^ 2 + 1) / (2 * θ) := by
  rw [Real.cosh_eq, Real.exp_log hθ, Real.exp_neg, Real.exp_log hθ]
  have hne : θ ≠ 0 := ne_of_gt hθ
  field_simp [hne]

theorem sinh_log_eq {θ : ℝ} (hθ : 0 < θ) :
    Real.sinh (Real.log θ) = (θ ^ 2 - 1) / (2 * θ) := by
  rw [Real.sinh_eq, Real.exp_log hθ, Real.exp_neg, Real.exp_log hθ]
  have hne : θ ≠ 0 := ne_of_gt hθ
  field_simp [hne]

/-- Explicit amplitudes for $n = 2$ (`main.tex`, eq. `(4.1)`):
$1 / t_2(\theta, k) = e^{2ik}\sinh^2\kappa + \cosh^2\kappa$ and
$r_2(\theta, k) / t_2(\theta, k) = -\sinh\kappa \cosh\kappa (e^{2ik} + 1)$. -/
theorem amplitudes_two {θ : ℝ} (hθ : 0 < θ) (k : ℝ) :
    invTransmissionAmp θ k 2 =
        Complex.exp (2 * Complex.I * k) * ((Real.sinh (Real.log θ) : ℝ) : ℂ) ^ 2 +
          ((Real.cosh (Real.log θ) : ℝ) : ℂ) ^ 2 ∧
      reflOverTransAmp θ k 2 =
        -((Real.sinh (Real.log θ) : ℝ) : ℂ) * ((Real.cosh (Real.log θ) : ℝ) : ℂ) *
          (Complex.exp (2 * Complex.I * k) + 1) := by
  have hcosh : (((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ) = ((Real.cosh (Real.log θ) : ℝ) : ℂ) := by
    exact_mod_cast (cosh_log_eq hθ).symm
  have hsinh : (((θ ^ 2 - 1) / (2 * θ) : ℝ) : ℂ) = ((Real.sinh (Real.log θ) : ℝ) : ℂ) := by
    exact_mod_cast (sinh_log_eq hθ).symm
  have h00 : singleTransferMatrix θ 0 0 0 = ((Real.cosh (Real.log θ) : ℝ) : ℂ) := by
    simp only [singleTransferMatrix_apply_00]
    rw [← hcosh]
    push_cast
    ring
  have h10_0 : singleTransferMatrix θ 0 1 0 = ((Real.sinh (Real.log θ) : ℝ) : ℂ) := by
    simp only [singleTransferMatrix_apply_10, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    rw [← hsinh]
    push_cast
    ring
  have h11_0 : singleTransferMatrix θ 0 1 1 = ((Real.cosh (Real.log θ) : ℝ) : ℂ) := by
    simp only [singleTransferMatrix_apply_11]
    rw [← hcosh]
    push_cast
    ring
  have h10_k : singleTransferMatrix θ k 1 0 =
      ((Real.sinh (Real.log θ) : ℝ) : ℂ) * Complex.exp (2 * Complex.I * k) := by
    simp only [singleTransferMatrix_apply_10]
    rw [← hsinh]
    push_cast
    ring
  have h11_k : singleTransferMatrix θ k 1 1 = ((Real.cosh (Real.log θ) : ℝ) : ℂ) := by
    simp only [singleTransferMatrix_apply_11]
    rw [← hcosh]
    push_cast
    ring
  have h01_0 : singleTransferMatrix θ 0 0 1 = ((Real.sinh (Real.log θ) : ℝ) : ℂ) := by
    simp only [singleTransferMatrix_apply_01, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one]
    rw [← hsinh]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [invTransmissionAmp_def, combTransferMatrix_succ, combTransferMatrix_one]
    simp only [Nat.cast_one, one_mul, Matrix.mul_apply, Fin.sum_univ_two, h10_k, h01_0,
      h11_k, h11_0]
    ring
  · rw [reflOverTransAmp_def, combTransferMatrix_succ, combTransferMatrix_one]
    simp only [Nat.cast_one, one_mul, Matrix.mul_apply, Fin.sum_univ_two, h10_k, h00,
      h11_k, h10_0]
    ring

/-- Explicit transmission probability for $n = 2$ (`main.tex`, eq. `(4.2)`):
$$T_2(\theta, k) = \frac{4\theta^4}{(1 - \theta^4)^2 \cos^2 k + 4\theta^4}.$$ -/
theorem transmissionProb_two {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) :
    transmissionProb θ k 2 =
      4 * θ ^ 4 / ((1 - θ ^ 4) ^ 2 * (Real.cos k) ^ 2 + 4 * θ ^ 4) := by
  rw [transmissionProb_eq_inv_one_add_normSq hθ k 2, reflOverTransAmp_def,
    combTransferMatrix_succ, combTransferMatrix_one]
  simp only [Nat.cast_one, one_mul, Matrix.mul_apply, Fin.sum_univ_two,
    singleTransferMatrix_apply_00, singleTransferMatrix_apply_10,
    singleTransferMatrix_apply_11, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have h10 :
      -(((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 - 1 : ℝ) : ℂ) * Complex.exp (2 * Complex.I * k) *
          (((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 + 1 : ℝ) : ℂ)) +
        ((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 + 1 : ℝ) : ℂ) *
          (((1 / (2 * θ) : ℝ) : ℂ) * ((θ ^ 2 - 1 : ℝ) : ℂ))) =
      ((((1 - θ ^ 4) / (4 * θ ^ 2) : ℝ) : ℂ)) * (Complex.exp (2 * Complex.I * k) + 1) := by
    push_cast
    field_simp [hθ]
    ring
  rw [h10, Complex.normSq_mul, Complex.normSq_ofReal]
  have hexp_norm : Complex.normSq (Complex.exp (2 * Complex.I * (k : ℂ)) + 1) =
      4 * (Real.cos k) ^ 2 := by
    have hre : (Complex.exp (2 * Complex.I * (k : ℂ)) + 1).re = Real.cos (2 * k) + 1 := by
      have : 2 * Complex.I * (k : ℂ) = ((2 * k : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    have him : (Complex.exp (2 * Complex.I * (k : ℂ)) + 1).im = Real.sin (2 * k) := by
      have : 2 * Complex.I * (k : ℂ) = ((2 * k : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, add_zero]
    rw [Complex.normSq_apply, hre, him, Real.cos_two_mul, Real.sin_two_mul]
    have hpyth := Real.sin_sq_add_cos_sq k
    nlinarith [sq_nonneg (Real.sin k), sq_nonneg (Real.cos k)]
  rw [hexp_norm]
  have hden1 : (1 - θ ^ 4) ^ 2 * (Real.cos k) ^ 2 + 4 * θ ^ 4 ≠ 0 := by
    have : 0 < 4 * θ ^ 4 := by positivity
    nlinarith [sq_nonneg ((1 - θ ^ 4) * Real.cos k)]
  have hden2 : 1 + (1 - θ ^ 4) / (4 * θ ^ 2) * ((1 - θ ^ 4) / (4 * θ ^ 2)) *
      (4 * (Real.cos k) ^ 2) ≠ 0 := by
    have : 0 ≤ ((1 - θ ^ 4) / (4 * θ ^ 2)) ^ 2 * (4 * (Real.cos k) ^ 2) := by positivity
    linarith
  field_simp [hθ, hden1, hden2]
  ring

/-- Resonance set for $n = 2$ and $\theta \in (0, 1)$: $\mathcal{R}_2^\theta = \{\pi / 2\}$
(`main.tex:491-501`). -/
theorem resonanceSet_two {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    resonanceSet θ 2 = {Real.pi / 2} := by
  have hne : θ ≠ 0 := ne_of_gt hθ0
  ext k
  constructor
  · rintro ⟨hk, hmax⟩
    have hcos_zero : Real.cos k = 0 := by
      by_contra hcos
      have hc2 : 0 < (Real.cos k) ^ 2 := sq_pos_of_ne_zero hcos
      have h14 : 0 < (1 - θ ^ 4) ^ 2 := by
        have : θ ^ 4 < 1 := pow_lt_one₀ (le_of_lt hθ0) hθ1 (by norm_num)
        exact sq_pos_of_ne_zero (by linarith)
      rw [IsLocalMax, IsMaxFilter, Filter.Eventually, Metric.mem_nhds_iff] at hmax
      rcases hmax with ⟨δ, hδ, hball⟩
      by_cases hlt_half : k < Real.pi / 2
      · set ε := min (δ / 2) ((Real.pi / 2 - k) / 2)
        have hε : 0 < ε := lt_min (by linarith) (by linarith)
        have hx_dist : dist (k + ε) k < δ := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hx_ge : transmissionProb θ (k + ε) 2 ≤ transmissionProb θ k 2 := hball hx_dist
        have hx_hi : k + ε < Real.pi / 2 := by
          have : ε ≤ (Real.pi / 2 - k) / 2 := min_le_right _ _
          linarith
        have hcos_lt : Real.cos (k + ε) < Real.cos k :=
          Real.cos_lt_cos_of_nonneg_of_le_pi (le_of_lt hk.1) (by linarith [Real.pi_pos])
            (by linarith)
        have hcos_pos : 0 < Real.cos (k + ε) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hk.1], hx_hi⟩
        have hcos_sq_lt : (Real.cos (k + ε)) ^ 2 < (Real.cos k) ^ 2 := by nlinarith
        have hprob_gt : transmissionProb θ k 2 < transmissionProb θ (k + ε) 2 := by
          rw [transmissionProb_two hne k, transmissionProb_two hne (k + ε)]
          have hnum : 0 < 4 * θ ^ 4 := by positivity
          have hd1 : 0 < (1 - θ ^ 4) ^ 2 * (Real.cos (k + ε)) ^ 2 + 4 * θ ^ 4 := by nlinarith
          exact div_lt_div_of_pos_left hnum hd1 (by nlinarith)
        linarith
      · have hgt_half : Real.pi / 2 < k := by
          rcases lt_trichotomy k (Real.pi / 2) with h1 | h2 | h3
          · exact False.elim (hlt_half h1)
          · exact False.elim (hcos (h2 ▸ Real.cos_pi_div_two))
          · exact h3
        set ε := min (δ / 2) ((k - Real.pi / 2) / 2)
        have hε : 0 < ε := lt_min (by linarith) (by linarith)
        have hx_dist : dist (k - ε) k < δ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hx_ge : transmissionProb θ (k - ε) 2 ≤ transmissionProb θ k 2 := hball hx_dist
        have hx_lo : Real.pi / 2 < k - ε := by
          have : ε ≤ (k - Real.pi / 2) / 2 := min_le_right _ _
          linarith
        have hcos_lt : Real.cos k < Real.cos (k - ε) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (le_of_lt hk.2)
            (by linarith)
        have hcos_neg : Real.cos (k - ε) < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hx_lo (by linarith [hk.2, Real.pi_pos])
        have hcos_sq_lt : (Real.cos (k - ε)) ^ 2 < (Real.cos k) ^ 2 := by nlinarith
        have hprob_gt : transmissionProb θ k 2 < transmissionProb θ (k - ε) 2 := by
          rw [transmissionProb_two hne k, transmissionProb_two hne (k - ε)]
          have hnum : 0 < 4 * θ ^ 4 := by positivity
          have hd1 : 0 < (1 - θ ^ 4) ^ 2 * (Real.cos (k - ε)) ^ 2 + 4 * θ ^ 4 := by nlinarith
          exact div_lt_div_of_pos_left hnum hd1 (by nlinarith)
        linarith
    have h_eq : k = Real.pi / 2 := by
      by_contra hne_half
      rcases lt_trichotomy k (Real.pi / 2) with h1 | h2 | h3
      · exact ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hk.1], h1⟩) hcos_zero
      · exact hne_half h2
      · exact ne_of_lt (Real.cos_neg_of_pi_div_two_lt_of_lt h3
          (by linarith [hk.2, Real.pi_pos])) hcos_zero
    simp [h_eq]
  · intro hk
    rw [Set.mem_singleton_iff] at hk
    rw [hk]
    simpa using pi_div_two_mem_resonanceSet_even hne 1

private lemma exp_two_I_mul_cos_sq (k : ℝ) :
    4 * ((Real.cos k : ℝ) : ℂ) ^ 2 * Complex.exp (2 * Complex.I * k) =
      (Complex.exp (2 * Complex.I * k) + 1) ^ 2 := by
  have hcos : ((Real.cos k : ℝ) : ℂ) =
      (Complex.exp (Complex.I * k) + Complex.exp (-Complex.I * k)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    congr 1
    ring
  set a := Complex.exp (Complex.I * (k : ℂ))
  set b := Complex.exp (-Complex.I * (k : ℂ))
  have ha : a * a = Complex.exp (2 * Complex.I * (k : ℂ)) := by
    dsimp only [a]
    rw [← Complex.exp_add]; congr 1; ring
  have hab : a * b = 1 := by
    dsimp only [a, b]
    rw [← Complex.exp_add]; simp
  rw [hcos, ← ha]
  calc
    4 * ((a + b) / 2) ^ 2 * (a * a)
        = (a * a) ^ 2 + 2 * (a * a) * (a * b) + (a * b) ^ 2 := by ring
    _ = (a * a) ^ 2 + 2 * (a * a) * 1 + 1 ^ 2 := by rw [hab]
    _ = (a * a + 1) ^ 2 := by ring

/-- Explicit formulas for $n = 3$ (`main.tex`, eqs. `(4.3)`–`(4.4)`):
$r_3(\theta, k) / t_3(\theta, k) = \frac{1 - \theta^2}{2\theta} e^{2ik}
\left(\left(\frac{\theta^2 + 1}{\theta}\right)^2 \cos^2 k - 1\right)$
and the resonance frequencies $k_1(\theta) = \arccos \frac{\theta}{1 + \theta^2}$,
$k_2(\theta) = \pi - \arccos \frac{\theta}{1 + \theta^2}$ attain $T_3(\theta, k_j(\theta)) = 1$. -/
theorem reflOverTransAmp_three {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) :
    reflOverTransAmp θ k 3 =
      ((((1 - θ ^ 2) / (2 * θ) : ℝ) : ℂ)) * Complex.exp (2 * Complex.I * k) *
        (((((θ ^ 2 + 1) / θ : ℝ) : ℂ)) ^ 2 * ((Real.cos k : ℝ) : ℂ) ^ 2 - 1) := by
  have hcos_eq := exp_two_I_mul_cos_sq k
  rw [reflOverTransAmp_def, combTransferMatrix_succ, combTransferMatrix_succ,
    combTransferMatrix_one]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, Matrix.mul_apply, Fin.sum_univ_two,
    singleTransferMatrix_apply_00, singleTransferMatrix_apply_01,
    singleTransferMatrix_apply_10, singleTransferMatrix_apply_11,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  push_cast at hcos_eq
  have hexp2 : Complex.exp (2 * Complex.I * (2 * (k : ℂ))) =
      Complex.exp (2 * Complex.I * k) * Complex.exp (2 * Complex.I * k) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_pm : Complex.exp (2 * Complex.I * k) * Complex.exp (-2 * Complex.I * k) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hexp2]
  set E := Complex.exp (2 * Complex.I * (k : ℂ))
  set Em := Complex.exp (-2 * Complex.I * (k : ℂ))
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hmain :
      -(1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (E * E) *
          (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * Em *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1))) +
        1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
          (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * E *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)))) =
      (1 - (θ : ℂ) ^ 2) / (2 * (θ : ℂ)) *
        ((((θ : ℂ) ^ 2 + 1) / (θ : ℂ)) ^ 2 / 4 * (E + 1) ^ 2 - E) := by
    calc
      -(1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (E * E) *
          (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * Em *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1))) +
        1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
          (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * E *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1))))
        = -(((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 3 * (E * (E * Em)) -
          (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 2 *
            (E ^ 2 + E + 1) := by ring
      _ = -(((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 3 * E -
          (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 2 *
            (E ^ 2 + E + 1) := by rw [hexp_pm, mul_one]
      _ = (1 - (θ : ℂ) ^ 2) / (2 * (θ : ℂ)) *
            ((((θ : ℂ) ^ 2 + 1) / (θ : ℂ)) ^ 2 / 4 * (E + 1) ^ 2 - E) := by
          field_simp [hθC]
          ring
  rw [hmain, ← hcos_eq]
  ring

theorem transmissionProb_three_resonances {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let k₁ := Real.arccos (θ / (1 + θ ^ 2))
    let k₂ := Real.pi - Real.arccos (θ / (1 + θ ^ 2))
    k₁ ∈ resonanceSet θ 3 ∧ k₂ ∈ resonanceSet θ 3 ∧
      transmissionProb θ k₁ 3 = 1 ∧ transmissionProb θ k₂ 3 = 1 := by
  intro k₁ k₂
  have hne : θ ≠ 0 := ne_of_gt hθ0
  have hbound_pos : 0 < θ / (1 + θ ^ 2) := by positivity
  have hbound_lt_one : θ / (1 + θ ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_nonneg (θ - 1)]
  have hk₁_mem : k₁ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩
  have hk₂_mem : k₂ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨by linarith [hk₁_mem.2], by linarith [hk₁_mem.1]⟩
  have hcos_k₁ : Real.cos k₁ = θ / (1 + θ ^ 2) :=
    Real.cos_arccos (by linarith) (by linarith)
  have hcos_k₂ : Real.cos k₂ = -(θ / (1 + θ ^ 2)) := by
    rw [show k₂ = Real.pi - k₁ from rfl, Real.cos_pi_sub, hcos_k₁]
  have hT₁ : transmissionProb θ k₁ 3 = 1 := by
    rw [transmissionProb_eq_one_iff_reflOverTransAmp_eq_zero hne k₁ 3,
      reflOverTransAmp_three hne k₁, hcos_k₁]
    have : (((θ ^ 2 + 1) / θ : ℝ) : ℂ) ^ 2 * ((θ / (1 + θ ^ 2) : ℝ) : ℂ) ^ 2 - 1 = 0 := by
      push_cast
      have h1 : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have h2 : (1 : ℂ) + (θ : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show 1 + θ ^ 2 ≠ 0 by positivity)
      field_simp [h1, h2]
      ring
    rw [this, mul_zero]
  have hT₂ : transmissionProb θ k₂ 3 = 1 := by
    rw [transmissionProb_eq_one_iff_reflOverTransAmp_eq_zero hne k₂ 3,
      reflOverTransAmp_three hne k₂, hcos_k₂]
    have : (((θ ^ 2 + 1) / θ : ℝ) : ℂ) ^ 2 * ((-(θ / (1 + θ ^ 2)) : ℝ) : ℂ) ^ 2 - 1 = 0 := by
      push_cast
      have h1 : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne
      have h2 : (1 : ℂ) + (θ : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (show 1 + θ ^ 2 ≠ 0 by positivity)
      field_simp [h1, h2]
      ring
    rw [this, mul_zero]
  exact ⟨mem_resonanceSet_of_transmissionProb_eq_one hne hk₁_mem hT₁,
    mem_resonanceSet_of_transmissionProb_eq_one hne hk₂_mem hT₂, hT₁, hT₂⟩

private lemma combTransferMatrix_three_entry00 {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) :
    combTransferMatrix θ k 3 0 0 =
      ((((θ ^ 2 - 1) / (2 * θ) : ℝ) : ℂ)) ^ 2 * ((((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ)) *
        (Complex.exp (-2 * Complex.I * k) + 1) ^ 2 +
        ((((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ)) := by
  rw [combTransferMatrix_succ, combTransferMatrix_succ, combTransferMatrix_one]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, Matrix.mul_apply, Fin.sum_univ_two,
    singleTransferMatrix_apply_00, singleTransferMatrix_apply_01,
    singleTransferMatrix_apply_10, singleTransferMatrix_apply_11,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  have hexp2 : Complex.exp (-2 * Complex.I * (2 * (k : ℂ))) =
      Complex.exp (-2 * Complex.I * k) * Complex.exp (-2 * Complex.I * k) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp_pm : Complex.exp (-2 * Complex.I * k) * Complex.exp (2 * Complex.I * k) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hexp2]
  set E := Complex.exp (2 * Complex.I * (k : ℂ))
  set Em := Complex.exp (-2 * Complex.I * (k : ℂ))
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  calc
    1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
          (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) * (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
            1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * Em *
              (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1))) +
      1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (Em * Em) *
        (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * E *
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1)) +
          1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
            (1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)))
      = (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
          (Em * (Em * E) + Em + Em ^ 2) +
        (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 3 := by ring
    _ = (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
          (2 * Em + Em ^ 2) +
        (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 3 := by rw [hexp_pm]; ring
    _ = (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
          (Em + 1) ^ 2 + ((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ)) := by
        field_simp [hθC]
        ring

/-- Explicit factorization of $r_4(\theta, k) / t_4(\theta, k)$ (`main.tex`, eq. `(4.5)`):
$r_4(\theta, k) / t_4(\theta, k) = 2 e^{2ik} \sinh\kappa \cosh\kappa (e^{2ik} + 1)
(1 - 2\cosh^2\kappa \cos^2 k)$ and the three resonances
$k_1(\theta) = \arccos \frac{\sqrt{2}\theta}{1 + \theta^2}$, $k_2 = \pi/2$,
$k_3(\theta) = \pi - \arccos \frac{\sqrt{2}\theta}{1 + \theta^2}$ satisfy
$T_4(\theta, k_j(\theta)) = 1$. -/
theorem reflOverTransAmp_four {θ : ℝ} (hθ : θ ≠ 0) (k : ℝ) :
    reflOverTransAmp θ k 4 =
      2 * Complex.exp (2 * Complex.I * k) *
        ((((θ ^ 2 - 1) / (2 * θ) : ℝ) : ℂ)) * ((((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ)) *
        (Complex.exp (2 * Complex.I * k) + 1) *
        (1 - 2 * ((((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ)) ^ 2 * ((Real.cos k : ℝ) : ℂ) ^ 2) := by
  have h3_00_val := combTransferMatrix_three_entry00 hθ k
  have hr3 := reflOverTransAmp_three hθ k
  rw [reflOverTransAmp_def] at hr3
  have h3_10_val : combTransferMatrix θ k 3 1 0 =
      -((((1 - θ ^ 2) / (2 * θ) : ℝ) : ℂ)) * Complex.exp (2 * Complex.I * k) *
        (((((θ ^ 2 + 1) / θ : ℝ) : ℂ)) ^ 2 * ((Real.cos k : ℝ) : ℂ) ^ 2 - 1) := by
    linear_combination -hr3
  have hcos_eq := exp_two_I_mul_cos_sq k
  rw [reflOverTransAmp_def, combTransferMatrix_succ]
  simp only [Nat.cast_ofNat, Matrix.mul_apply, Fin.sum_univ_two,
    singleTransferMatrix_apply_10, singleTransferMatrix_apply_11, h3_00_val, h3_10_val]
  push_cast
  push_cast at hcos_eq
  have hexp3 : Complex.exp (2 * Complex.I * (3 * (k : ℂ))) =
      Complex.exp (2 * Complex.I * k) * Complex.exp (2 * Complex.I * k) *
        Complex.exp (2 * Complex.I * k) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have hexp_pm : Complex.exp (2 * Complex.I * k) * Complex.exp (-2 * Complex.I * k) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [hexp3]
  set E := Complex.exp (2 * Complex.I * (k : ℂ))
  set Em := Complex.exp (-2 * Complex.I * (k : ℂ))
  have hθC : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  have hfactor : E * (Em + 1) = E + 1 := by
    calc
      E * (Em + 1) = E * Em + E := by ring
      _ = E + 1 := by rw [hexp_pm]; ring
  have hsq_shift : E * E * (Em + 1) ^ 2 = (E + 1) ^ 2 := by
    calc
      E * E * (Em + 1) ^ 2 = (E * (Em + 1)) ^ 2 := by ring
      _ = (E + 1) ^ 2 := by rw [hfactor]
  have hcos_subst : (Complex.cos (k : ℂ)) ^ 2 * E = (E + 1) ^ 2 / 4 := by
    linear_combination (1 / 4 : ℂ) * hcos_eq
  calc
    -(1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1) * (E * E * E) *
        ((((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
          (Em + 1) ^ 2 + ((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) +
      1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
        (-((1 - (θ : ℂ) ^ 2) / (2 * (θ : ℂ))) * E *
          ((((θ : ℂ) ^ 2 + 1) / (θ : ℂ)) ^ 2 * (Complex.cos (k : ℂ)) ^ 2 - 1)))
      = -(1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) *
          ((((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
            E * (E * E * (Em + 1) ^ 2) +
            ((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ)) * E ^ 3) -
        1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
          (-((1 - (θ : ℂ) ^ 2) / (2 * (θ : ℂ))) *
            ((((θ : ℂ) ^ 2 + 1) / (θ : ℂ)) ^ 2 * ((Complex.cos (k : ℂ)) ^ 2 * E) - E)) := by
          ring
    _ = -(1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 - 1)) *
          ((((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) ^ 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
            E * (E + 1) ^ 2 +
            ((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ)) * E ^ 3) -
        1 / (2 * (θ : ℂ)) * ((θ : ℂ) ^ 2 + 1) *
          (-((1 - (θ : ℂ) ^ 2) / (2 * (θ : ℂ))) *
            ((((θ : ℂ) ^ 2 + 1) / (θ : ℂ)) ^ 2 * ((E + 1) ^ 2 / 4) - E)) := by
          rw [hsq_shift, hcos_subst]
    _ = 2 * (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
          (E + 1) *
          (E - 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 2 * ((Complex.cos (k : ℂ)) ^ 2 * E)) := by
          rw [hcos_subst]
          field_simp [hθC]
          ring
    _ = 2 * E * (((θ : ℂ) ^ 2 - 1) / (2 * (θ : ℂ))) * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) *
          (E + 1) *
          (1 - 2 * (((θ : ℂ) ^ 2 + 1) / (2 * (θ : ℂ))) ^ 2 * (Complex.cos (k : ℂ)) ^ 2) := by
          ring

theorem transmissionProb_four_resonances {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    let k₁ := Real.arccos (Real.sqrt 2 * θ / (1 + θ ^ 2))
    let k₃ := Real.pi - Real.arccos (Real.sqrt 2 * θ / (1 + θ ^ 2))
    k₁ ∈ resonanceSet θ 4 ∧ (Real.pi / 2) ∈ resonanceSet θ 4 ∧ k₃ ∈ resonanceSet θ 4 ∧
      transmissionProb θ k₁ 4 = 1 ∧ transmissionProb θ (Real.pi / 2) 4 = 1 ∧
      transmissionProb θ k₃ 4 = 1 := by
  intro k₁ k₃
  have hne : θ ≠ 0 := ne_of_gt hθ0
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hbound_pos : 0 < Real.sqrt 2 * θ / (1 + θ ^ 2) := by positivity
  have hbound_lt_one : Real.sqrt 2 * θ / (1 + θ ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt 2 * θ - 1), hsq2]
  have hk₁_mem : k₁ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨Real.arccos_pos.mpr (by linarith), Real.arccos_lt_pi.mpr (by linarith)⟩
  have hk₃_mem : k₃ ∈ Set.Ioo 0 Real.pi := by
    refine ⟨by linarith [hk₁_mem.2], by linarith [hk₁_mem.1]⟩
  have hcos_k₁ : Real.cos k₁ = Real.sqrt 2 * θ / (1 + θ ^ 2) :=
    Real.cos_arccos (by linarith) (by linarith)
  have hcos_k₃ : Real.cos k₃ = -(Real.sqrt 2 * θ / (1 + θ ^ 2)) := by
    rw [show k₃ = Real.pi - k₁ from rfl, Real.cos_pi_sub, hcos_k₁]
  have hT₁ : transmissionProb θ k₁ 4 = 1 := by
    rw [transmissionProb_eq_one_iff_reflOverTransAmp_eq_zero hne k₁ 4,
      reflOverTransAmp_four hne k₁, hcos_k₁]
    have hzero :
        (1 : ℂ) - 2 * (((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ) ^ 2 *
          ((Real.sqrt 2 * θ / (1 + θ ^ 2) : ℝ) : ℂ) ^ 2 = 0 := by
      have hreal :
          1 - 2 * ((θ ^ 2 + 1) / (2 * θ)) ^ 2 * (Real.sqrt 2 * θ / (1 + θ ^ 2)) ^ 2 = 0 := by
        have h1 : 1 + θ ^ 2 ≠ 0 := by positivity
        field_simp [hne, h1]
        nlinarith [hsq2]
      exact_mod_cast hreal
    rw [hzero, mul_zero]
  have hT₂ : transmissionProb θ (Real.pi / 2) 4 = 1 := by
    simpa using transmissionProb_even_pi_div_two hne 2
  have hT₃ : transmissionProb θ k₃ 4 = 1 := by
    rw [transmissionProb_eq_one_iff_reflOverTransAmp_eq_zero hne k₃ 4,
      reflOverTransAmp_four hne k₃, hcos_k₃]
    have hzero :
        (1 : ℂ) - 2 * (((θ ^ 2 + 1) / (2 * θ) : ℝ) : ℂ) ^ 2 *
          ((-(Real.sqrt 2 * θ / (1 + θ ^ 2)) : ℝ) : ℂ) ^ 2 = 0 := by
      have hreal :
          1 - 2 * ((θ ^ 2 + 1) / (2 * θ)) ^ 2 * (-(Real.sqrt 2 * θ / (1 + θ ^ 2))) ^ 2 = 0 := by
        have h1 : 1 + θ ^ 2 ≠ 0 := by positivity
        field_simp [hne, h1]
        nlinarith [hsq2]
      exact_mod_cast hreal
    rw [hzero, mul_zero]
  exact ⟨mem_resonanceSet_of_transmissionProb_eq_one hne hk₁_mem hT₁,
    by simpa using pi_div_two_mem_resonanceSet_even hne 2,
    mem_resonanceSet_of_transmissionProb_eq_one hne hk₃_mem hT₃,
    hT₁, hT₂, hT₃⟩

end Papers.arxiv_2503_23837
