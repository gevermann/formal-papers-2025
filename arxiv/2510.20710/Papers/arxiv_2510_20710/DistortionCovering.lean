module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Şahsene Altınkaya, Sibel Yalçın,
   "On the inclusion properties for harmonic error functions", arXiv:2510.20710,
   https://arxiv.org/abs/2510.20710. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20710.Characterization

import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Distortion Bounds and Covering Disks (Repaired Theorem 3 and Corollary 1)

This module formalizes repaired versions of Theorem 3 (distortion bounds) and Corollary 1
(covering disks) from Section 2 of Altınkaya and Yalçın, *On the inclusion properties for
harmonic error functions* (`arXiv:2510.20710`), under standard Lean axioms:

* Exact definitions and algebraic identities for the distortion coefficients
  `paperDistortionCoeff` and `erOpDistortionCoeff` and the covering radii
  `paperCoveringRadius` and `erOpCoveringRadius`.
* Unconditional upper and lower distortion bounds on the unit disk $\mathbb{U}$ for the harmonic
  error operator image $C_\lambda^k \mathcal{ERF}$ of every function
  $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ ($0 \le \gamma < 1$).
* General distortion bounds for $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$
  whose active coefficients of degree $n \ge 2$ have weights bounded below by a positive constant
  $M > 0$, specializing at $M = \mathrm{coeffWeightA}(k, \lambda, \gamma, 2)$ to the exact
  formula from Theorem 3.
* A general covering-disk theorem (`covering_of_injOn_of_quad_lower_bound`) deduced from
  invariance of domain (`Complex.ball_subset_image_ball_of_continuousOn_of_injOn`), yielding
  covering disks for $C_\lambda^k \mathcal{ERF}$ (unconditionally when $0 < \gamma < 1$, and for
  $|b_1| < 1$ when $0 \le \gamma < 1$) and for univalent weight-bounded functions
  $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$.

## Main declarations

* `Papers.arxiv_2510_20710.paperDistortionCoeff`,
  `Papers.arxiv_2510_20710.paperCoveringRadius`,
  `Papers.arxiv_2510_20710.erOpDistortionCoeff`,
  `Papers.arxiv_2510_20710.erOpCoveringRadius`: distortion coefficients and covering radii.
* `Papers.arxiv_2510_20710.distortion_alShaqsiDarusErF_upper`,
  `Papers.arxiv_2510_20710.distortion_alShaqsiDarusErF_lower`: unconditional distortion bounds
  for $C_\lambda^k \mathcal{ERF}$ on $\mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$.
* `Papers.arxiv_2510_20710.distortion_upper_of_weight_ge`,
  `Papers.arxiv_2510_20710.distortion_lower_of_weight_ge`,
  `Papers.arxiv_2510_20710.distortion_upper_of_weight_ge_two`,
  `Papers.arxiv_2510_20710.distortion_lower_of_weight_ge_two`: distortion bounds for
  weight-lower-bounded $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$.
* `Papers.arxiv_2510_20710.covering_of_injOn_of_quad_lower_bound`,
  `Papers.arxiv_2510_20710.covering_alShaqsiDarusErF`,
  `Papers.arxiv_2510_20710.covering_alShaqsiDarusErF_of_pos`,
  `Papers.arxiv_2510_20710.covering_of_injOn_of_weight_ge_two`: covering-disk theorems.

## Source correspondence

Corresponds to Theorem 3 and Corollary 1 (lines 315–384) of `SA_SY_2023_Harmonik.tex`
(`arXiv:2510.20710`).

## Formalization Notes

Because the coefficient weights in condition `(2'1)` tend to $0$ as $n \to \infty$ rather than
remaining bounded below by the $n = 2$ weight, the unconditioned distortion and covering bounds
for $f$ itself do not hold in general; they hold unconditionally for the operator image
$C_\lambda^k \mathcal{ERF}$ and for $f$ under the explicit weight lower bound and injectivity
hypotheses formalized here. See `README.md#formalization-notes` and
`Papers/arxiv_2510_20710/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20710

open Filter Metric Set Topology

/-! ### Distortion coefficients and covering radii -/

section Constants

/-- Quadratic distortion coefficient
$$\frac{3(1-\gamma)}{2^k(2-\gamma)(1+\lambda)}
  - \frac{3(1+\gamma)}{2^k(2-\gamma)(1+\lambda)} b_1.$$ -/
def paperDistortionCoeff (k lam : ℕ) (γ b1 : ℝ) : ℝ :=
  3 * (1 - γ) / ((2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ))) -
    3 * (1 + γ) / ((2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ))) * b1

/-- Unfolding definition of `paperDistortionCoeff`. -/
theorem paperDistortionCoeff_def (k lam : ℕ) (γ b1 : ℝ) :
    paperDistortionCoeff k lam γ b1 =
      3 * (1 - γ) / ((2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ))) -
        3 * (1 + γ) / ((2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ))) * b1 := by rfl

/-- Expressing `paperDistortionCoeff` in terms of `(coeffWeightA k lam γ 2)⁻¹` for `γ < 1`. -/
theorem paperDistortionCoeff_eq_inv_coeffWeightA_two (k lam : ℕ) {γ : ℝ} (hγ1 : γ < 1) (b1 : ℝ) :
    paperDistortionCoeff k lam γ b1 =
      (coeffWeightA k lam γ 2)⁻¹ * (1 - (1 + γ) / (1 - γ) * b1) := by
  rw [paperDistortionCoeff_def, coeffWeightA_two]
  have h1γ : 1 - γ ≠ 0 := by linarith
  have h2γ : 2 - γ ≠ 0 := by linarith
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hlam : 1 + (lam : ℝ) ≠ 0 := by positivity
  field_simp [h1γ, h2γ, h2k, hlam]

/-- Nonnegativity of `paperDistortionCoeff` when `γ < 1` and `(1 + γ) / (1 - γ) * b1 ≤ 1`. -/
theorem paperDistortionCoeff_nonneg (k lam : ℕ) {γ b1 : ℝ} (hγ1 : γ < 1)
    (hb1 : (1 + γ) / (1 - γ) * b1 ≤ 1) :
    0 ≤ paperDistortionCoeff k lam γ b1 := by
  rw [paperDistortionCoeff_eq_inv_coeffWeightA_two k lam hγ1 b1]
  have hpos : 0 ≤ (coeffWeightA k lam γ 2)⁻¹ :=
    inv_nonneg.mpr (coeffWeightA_nonneg k lam hγ1 2)
  exact mul_nonneg hpos (sub_nonneg.mpr hb1)

/-- Covering disk radius
$$\frac{2^{k+1}(1+\lambda) - 3 - (2^k(1+\lambda) - 3)\gamma}{2^k(2-\gamma)(1+\lambda)}
  - \frac{2^{k+1}(1+\lambda) - 3 - (2^k(1+\lambda) + 3)\gamma}{2^k(2-\gamma)(1+\lambda)} b_1.$$ -/
def paperCoveringRadius (k lam : ℕ) (γ b1 : ℝ) : ℝ :=
  ((2 : ℝ) ^ (k + 1) * (1 + (lam : ℝ)) - 3 - ((2 : ℝ) ^ k * (1 + (lam : ℝ)) - 3) * γ) /
      ((2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ))) -
    ((2 : ℝ) ^ (k + 1) * (1 + (lam : ℝ)) - 3 - ((2 : ℝ) ^ k * (1 + (lam : ℝ)) + 3) * γ) /
      ((2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ))) * b1

/-- Unfolding definition of `paperCoveringRadius`. -/
theorem paperCoveringRadius_def (k lam : ℕ) (γ b1 : ℝ) :
    paperCoveringRadius k lam γ b1 =
      ((2 : ℝ) ^ (k + 1) * (1 + (lam : ℝ)) - 3 - ((2 : ℝ) ^ k * (1 + (lam : ℝ)) - 3) * γ) /
          ((2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ))) -
        ((2 : ℝ) ^ (k + 1) * (1 + (lam : ℝ)) - 3 - ((2 : ℝ) ^ k * (1 + (lam : ℝ)) + 3) * γ) /
          ((2 : ℝ) ^ k * (2 - γ) * (1 + (lam : ℝ))) * b1 := by rfl

/-- Decomposition `paperCoveringRadius k lam γ b1 = (1 - b1) - paperDistortionCoeff k lam γ b1`
for `γ ≠ 2`. -/
theorem paperCoveringRadius_eq_sub (k lam : ℕ) {γ : ℝ} (hγ : γ ≠ 2) (b1 : ℝ) :
    paperCoveringRadius k lam γ b1 = (1 - b1) - paperDistortionCoeff k lam γ b1 := by
  rw [paperCoveringRadius_def, paperDistortionCoeff_def]
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hlam : 1 + (lam : ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp [h2γ, h2k, hlam]
  ring

/-- Quadratic distortion coefficient $\frac{1-\gamma}{2-\gamma} - \frac{1+\gamma}{2-\gamma} b_1$
for the harmonic error operator image $C_\lambda^k \mathcal{ERF}$. -/
def erOpDistortionCoeff (γ b1 : ℝ) : ℝ :=
  (1 - γ) / (2 - γ) - (1 + γ) / (2 - γ) * b1

/-- Unfolding definition of `erOpDistortionCoeff`. -/
theorem erOpDistortionCoeff_def (γ b1 : ℝ) :
    erOpDistortionCoeff γ b1 = (1 - γ) / (2 - γ) - (1 + γ) / (2 - γ) * b1 := by rfl

/-- Factored form of `erOpDistortionCoeff` for `γ < 1`. -/
theorem erOpDistortionCoeff_eq_mul {γ : ℝ} (hγ1 : γ < 1) (b1 : ℝ) :
    erOpDistortionCoeff γ b1 = (1 - γ) / (2 - γ) * (1 - (1 + γ) / (1 - γ) * b1) := by
  rw [erOpDistortionCoeff_def]
  have h1γ : 1 - γ ≠ 0 := by linarith
  have h2γ : 2 - γ ≠ 0 := by linarith
  field_simp [h1γ, h2γ]

/-- Nonnegativity of `erOpDistortionCoeff` when `γ < 1` and `(1 + γ) / (1 - γ) * b1 ≤ 1`. -/
theorem erOpDistortionCoeff_nonneg {γ b1 : ℝ} (hγ1 : γ < 1)
    (hb1 : (1 + γ) / (1 - γ) * b1 ≤ 1) :
    0 ≤ erOpDistortionCoeff γ b1 := by
  rw [erOpDistortionCoeff_eq_mul hγ1 b1]
  have h1γ : 0 < 1 - γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  exact mul_nonneg (div_nonneg h1γ.le h2γ.le) (sub_nonneg.mpr hb1)

/-- Covering disk radius $\frac{1}{2-\gamma} - \frac{1-2\gamma}{2-\gamma} b_1$ for the
harmonic error operator image $C_\lambda^k \mathcal{ERF}$. -/
def erOpCoveringRadius (γ b1 : ℝ) : ℝ :=
  1 / (2 - γ) - (1 - 2 * γ) / (2 - γ) * b1

/-- Unfolding definition of `erOpCoveringRadius`. -/
theorem erOpCoveringRadius_def (γ b1 : ℝ) :
    erOpCoveringRadius γ b1 = 1 / (2 - γ) - (1 - 2 * γ) / (2 - γ) * b1 := by rfl

/-- Decomposition `erOpCoveringRadius γ b1 = (1 - b1) - erOpDistortionCoeff γ b1` for `γ ≠ 2`. -/
theorem erOpCoveringRadius_eq_sub {γ : ℝ} (hγ : γ ≠ 2) (b1 : ℝ) :
    erOpCoveringRadius γ b1 = (1 - b1) - erOpDistortionCoeff γ b1 := by
  rw [erOpCoveringRadius_def, erOpDistortionCoeff_def]
  have h2γ : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  field_simp [h2γ]
  ring

/-- Positivity of `erOpCoveringRadius γ b1` for `0 ≤ γ < 1` and `0 ≤ b1 < 1`. -/
theorem erOpCoveringRadius_pos {γ b1 : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hb0 : 0 ≤ b1) (hb1 : b1 < 1) :
    0 < erOpCoveringRadius γ b1 := by
  rw [erOpCoveringRadius_def]
  have h2γ : 0 < 2 - γ := by linarith
  have hnum : 0 < 1 - (1 - 2 * γ) * b1 := by nlinarith
  have heq : 1 / (2 - γ) - (1 - 2 * γ) / (2 - γ) * b1 = (1 - (1 - 2 * γ) * b1) / (2 - γ) := by
    ring
  rw [heq]
  exact div_pos hnum h2γ

end Constants

/-! ### General tail-coefficient distortion bounds on $\mathcal{H}$ -/

section TailDistortion

private lemma norm_analytic_coanalytic_tail_le {f : ℂ → ℂ} (hf : IsInClassH f) {C : ℝ}
    (hsa : Summable (fun m : ℕ ↦ ‖harmonicCoeffA f (m + 2)‖))
    (hsb : Summable (fun m : ℕ ↦ ‖harmonicCoeffB f (m + 2)‖))
    (hsum : (∑' m : ℕ, ‖harmonicCoeffA f (m + 2)‖) +
      (∑' m : ℕ, ‖harmonicCoeffB f (m + 2)‖) ≤ C)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖analyticPart f z - z‖ + ‖coanalyticPart f z - harmonicCoeffB f 1 * z‖ ≤ C * ‖z‖ ^ 2 := by
  have hz_le : ‖z‖ ≤ 1 := (mem_ball_zero_iff.mp hz).le
  have hpow : ∀ m : ℕ, ‖z‖ ^ (m + 2) ≤ ‖z‖ ^ 2 := fun m ↦ by
    rw [add_comm, pow_add]
    exact mul_le_of_le_one_right (sq_nonneg ‖z‖) (pow_le_one₀ (norm_nonneg z) hz_le)
  have hA_tail : HasSum (fun m : ℕ ↦ harmonicCoeffA f (m + 2) * z ^ (m + 2))
      (analyticPart f z - z) := by
    have hs := (hasSum_nat_add_iff' (f := fun n ↦ harmonicCoeffA f n * z ^ n) 2).mpr
      (hf.hasSum_harmonicCoeffA hz)
    rw [Finset.sum_range_succ, Finset.sum_range_one, hf.harmonicCoeffA_zero,
      hf.harmonicCoeffA_one] at hs
    simpa using hs
  have hB_tail : HasSum (fun m : ℕ ↦ harmonicCoeffB f (m + 2) * z ^ (m + 2))
      (coanalyticPart f z - harmonicCoeffB f 1 * z) := by
    have hs := (hasSum_nat_add_iff' (f := fun n ↦ harmonicCoeffB f n * z ^ n) 2).mpr
      (hf.hasSum_harmonicCoeffB hz)
    rw [Finset.sum_range_succ, Finset.sum_range_one, hf.harmonicCoeffB_zero] at hs
    simpa using hs
  have hsumm_A : Summable (fun m : ℕ ↦ ‖harmonicCoeffA f (m + 2) * z ^ (m + 2)‖) := by
    refine (hsa.mul_right (‖z‖ ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hpow m) (norm_nonneg _)
  have hsumm_B : Summable (fun m : ℕ ↦ ‖harmonicCoeffB f (m + 2) * z ^ (m + 2)‖) := by
    refine (hsb.mul_right (‖z‖ ^ 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hpow m) (norm_nonneg _)
  have hA_le : ‖analyticPart f z - z‖ ≤ (∑' m : ℕ, ‖harmonicCoeffA f (m + 2)‖) * ‖z‖ ^ 2 := by
    rw [← hA_tail.tsum_eq, ← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm hsumm_A).trans
      (hsumm_A.tsum_le_tsum (fun m ↦ ?_) (hsa.mul_right _))
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hpow m) (norm_nonneg _)
  have hB_le : ‖coanalyticPart f z - harmonicCoeffB f 1 * z‖ ≤
      (∑' m : ℕ, ‖harmonicCoeffB f (m + 2)‖) * ‖z‖ ^ 2 := by
    rw [← hB_tail.tsum_eq, ← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm hsumm_B).trans
      (hsumm_B.tsum_le_tsum (fun m ↦ ?_) (hsb.mul_right _))
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (hpow m) (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖z‖)
  linarith

/-- Upper quadratic distortion bound on $\mathbb{U}$ for any $f \in \mathcal{H}$ whose tail
coefficients satisfy $\sum_{n=2}^{\infty} (|a_n| + |b_n|) \le C$. -/
private lemma norm_le_of_tail_coeff_sum_le {f : ℂ → ℂ} (hf : IsInClassH f) {C : ℝ}
    (hsa : Summable (fun m : ℕ ↦ ‖harmonicCoeffA f (m + 2)‖))
    (hsb : Summable (fun m : ℕ ↦ ‖harmonicCoeffB f (m + 2)‖))
    (hsum : (∑' m : ℕ, ‖harmonicCoeffA f (m + 2)‖) +
      (∑' m : ℕ, ‖harmonicCoeffB f (m + 2)‖) ≤ C)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + ‖harmonicCoeffB f 1‖) * ‖z‖ + C * ‖z‖ ^ 2 := by
  have htail := norm_analytic_coanalytic_tail_le hf hsa hsb hsum hz
  have hfz : f z = (z + starRingEnd ℂ (harmonicCoeffB f 1 * z)) +
      ((analyticPart f z - z) +
        starRingEnd ℂ (coanalyticPart f z - harmonicCoeffB f 1 * z)) := by
    rw [hf.eqOn_analyticPart_add_conj hz, map_sub]
    ring
  rw [hfz]
  have h1 := norm_add_le (z + starRingEnd ℂ (harmonicCoeffB f 1 * z))
    ((analyticPart f z - z) + starRingEnd ℂ (coanalyticPart f z - harmonicCoeffB f 1 * z))
  have h2 := norm_add_le z (starRingEnd ℂ (harmonicCoeffB f 1 * z))
  have h3 := norm_add_le (analyticPart f z - z)
    (starRingEnd ℂ (coanalyticPart f z - harmonicCoeffB f 1 * z))
  rw [Complex.norm_conj, norm_mul] at h2
  rw [Complex.norm_conj] at h3
  linarith

/-- Lower quadratic distortion bound on $\mathbb{U}$ for any $f \in \mathcal{H}$ whose tail
coefficients satisfy $\sum_{n=2}^{\infty} (|a_n| + |b_n|) \le C$. -/
private lemma le_norm_of_tail_coeff_sum_le {f : ℂ → ℂ} (hf : IsInClassH f) {C : ℝ}
    (hsa : Summable (fun m : ℕ ↦ ‖harmonicCoeffA f (m + 2)‖))
    (hsb : Summable (fun m : ℕ ↦ ‖harmonicCoeffB f (m + 2)‖))
    (hsum : (∑' m : ℕ, ‖harmonicCoeffA f (m + 2)‖) +
      (∑' m : ℕ, ‖harmonicCoeffB f (m + 2)‖) ≤ C)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖harmonicCoeffB f 1‖) * ‖z‖ - C * ‖z‖ ^ 2 ≤ ‖f z‖ := by
  have htail := norm_analytic_coanalytic_tail_le hf hsa hsb hsum hz
  have hfz : f z = (z + starRingEnd ℂ (harmonicCoeffB f 1 * z)) -
      (-((analyticPart f z - z) +
        starRingEnd ℂ (coanalyticPart f z - harmonicCoeffB f 1 * z))) := by
    rw [hf.eqOn_analyticPart_add_conj hz, map_sub]
    ring
  rw [hfz]
  have h1 := norm_sub_norm_le (z + starRingEnd ℂ (harmonicCoeffB f 1 * z))
    (-((analyticPart f z - z) + starRingEnd ℂ (coanalyticPart f z - harmonicCoeffB f 1 * z)))
  have h2 := norm_sub_norm_le z (-(starRingEnd ℂ (harmonicCoeffB f 1 * z)))
  have h3 := norm_add_le (analyticPart f z - z)
    (starRingEnd ℂ (coanalyticPart f z - harmonicCoeffB f 1 * z))
  rw [norm_neg] at h1
  rw [sub_neg_eq_add, norm_neg, Complex.norm_conj, norm_mul] at h2
  rw [Complex.norm_conj] at h3
  linarith

end TailDistortion

/-! ### Distortion bounds for $C_\lambda^k \mathcal{ERF}$ and weight-bounded $f$ -/

section DistortionBounds

private lemma isInClassH_and_coeffSumLeTwo_of_eshBar {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f) :
    IsInClassH f ∧ CoeffSumLeTwo k lam γ f := by
  have halt : HasAlternatingForm f := (isInClassESHBar_iff.mp hbar).1
  exact ⟨(hasAlternatingForm_iff.mp halt).1,
    (isInClassESHBar_iff_coeffSumLeTwo hγ0 hγ1 halt).mp hbar⟩

private lemma erOpWeight_mul_norm_le_ratio {γ w t a : ℝ} (hγ1 : γ < 1) (hw : 0 ≤ w)
    (ha : 0 ≤ a) (ht : 2 - γ ≤ t) :
    w * a ≤ (1 - γ) / (2 - γ) * (w * t / (1 - γ) * a) := by
  have h1γ : 0 < 1 - γ := by linarith
  have h2γ : 0 < 2 - γ := by linarith
  have h1 : (1 : ℝ) ≤ (1 - γ) / (2 - γ) * (t / (1 - γ)) := by
    have hdiv : (1 - γ) / (2 - γ) * (t / (1 - γ)) = t / (2 - γ) := by
      field_simp [h1γ.ne', h2γ.ne']
    rw [hdiv, one_le_div h2γ]
    exact ht
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hw) ha
  have hrhs : (1 - γ) / (2 - γ) * (t / (1 - γ)) * w * a =
      (1 - γ) / (2 - γ) * (w * t / (1 - γ) * a) := by ring
  linarith

private lemma norm_le_inv_mul_of_weight_ge {M w : ℝ} {c : ℂ} (hM : 0 < M) (hMw : c ≠ 0 → M ≤ w) :
    ‖c‖ ≤ M⁻¹ * (w * ‖c‖) := by
  by_cases hc : c = 0
  · simp [hc]
  · have hle := mul_le_mul_of_nonneg_right (hMw hc) (norm_nonneg c)
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hM.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul] at hmul

private lemma summable_and_add_tsum_le_of_le_mul {u v a b : ℕ → ℝ} {c S : ℝ}
    (hc : 0 ≤ c) (hu_nn : ∀ m, 0 ≤ u m) (hv_nn : ∀ m, 0 ≤ v m)
    (hsa : Summable a) (hsb : Summable b) (hsum : (∑' m, a m) + (∑' m, b m) ≤ S)
    (hleA : ∀ m, u m ≤ c * a m) (hleB : ∀ m, v m ≤ c * b m) :
    Summable u ∧ Summable v ∧ (∑' m, u m) + (∑' m, v m) ≤ c * S := by
  have hsu : Summable u := (hsa.mul_left c).of_nonneg_of_le hu_nn hleA
  have hsv : Summable v := (hsb.mul_left c).of_nonneg_of_le hv_nn hleB
  refine ⟨hsu, hsv, ?_⟩
  have hA : (∑' m, u m) ≤ c * ∑' m, a m :=
    (hsu.tsum_le_tsum hleA (hsa.mul_left c)).trans_eq tsum_mul_left
  have hB : (∑' m, v m) ≤ c * ∑' m, b m :=
    (hsv.tsum_le_tsum hleB (hsb.mul_left c)).trans_eq tsum_mul_left
  have hmul := mul_le_mul_of_nonneg_left hsum hc
  linarith

/-- Tail coefficient sum bound for the operator image $C_\lambda^k \mathcal{ERF}$ under
`CoeffSumLeTwo k lam γ f` ($0 \le \gamma < 1$). -/
theorem tail_coeff_sum_alShaqsiDarusErF_le {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) :
    Summable (fun m : ℕ ↦ ‖harmonicCoeffA (alShaqsiDarusErF k lam f) (m + 2)‖) ∧
    Summable (fun m : ℕ ↦ ‖harmonicCoeffB (alShaqsiDarusErF k lam f) (m + 2)‖) ∧
    (∑' m : ℕ, ‖harmonicCoeffA (alShaqsiDarusErF k lam f) (m + 2)‖) +
      (∑' m : ℕ, ‖harmonicCoeffB (alShaqsiDarusErF k lam f) (m + 2)‖) ≤
      erOpDistortionCoeff γ ‖harmonicCoeffB f 1‖ := by
  obtain ⟨hsa, hsb, hsum⟩ := tail_sum_ge_two_le_of_coeffSumLeTwo hγ0 hγ1 hf hc
  rw [erOpDistortionCoeff_eq_mul hγ1]
  refine summable_and_add_tsum_le_of_le_mul
    (div_nonneg (by linarith) (by linarith)) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    hsa hsb hsum (fun m ↦ ?_) (fun m ↦ ?_)
  · rw [hf.harmonicCoeffA_alShaqsiDarusErF k lam (m + 2), norm_mul,
      norm_alShaqsiDarusFactor_mul_normErrorCoeff, coeffWeightA_succ,
      show (m + 1 + 1 : ℕ) = m + 2 from rfl]
    exact erOpWeight_mul_norm_le_ratio hγ1 (erOpWeight_nonneg k lam (m + 2)) (norm_nonneg _)
      (by push_cast; linarith)
  · rw [hf.harmonicCoeffB_alShaqsiDarusErF k lam (m + 2), norm_mul,
      norm_alShaqsiDarusFactor_mul_normErrorCoeff, coeffWeightB_succ,
      show (m + 1 + 1 : ℕ) = m + 2 from rfl]
    exact erOpWeight_mul_norm_le_ratio hγ1 (erOpWeight_nonneg k lam (m + 2)) (norm_nonneg _)
      (by push_cast; linarith)

/-- Upper distortion bound for $C_\lambda^k \mathcal{ERF}$ under `CoeffSumLeTwo k lam γ f`
($0 \le \gamma < 1$). -/
theorem distortion_alShaqsiDarusErF_upper_of_coeffSumLeTwo {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖alShaqsiDarusErF k lam f z‖ ≤
      (1 + ‖harmonicCoeffB f 1‖) * ‖z‖ + erOpDistortionCoeff γ ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 := by
  obtain ⟨hsa, hsb, hsum⟩ := tail_coeff_sum_alShaqsiDarusErF_le hγ0 hγ1 hf hc
  have hbd := norm_le_of_tail_coeff_sum_le (hf.isInClassH_alShaqsiDarusErF k lam) hsa hsb hsum hz
  have hb1 : harmonicCoeffB (alShaqsiDarusErF k lam f) 1 = harmonicCoeffB f 1 := by
    rw [hf.harmonicCoeffB_alShaqsiDarusErF k lam 1, alShaqsiDarusFactor_one, normErrorCoeff_one,
      one_mul, one_mul]
  rwa [hb1] at hbd

/-- Lower distortion bound for $C_\lambda^k \mathcal{ERF}$ under `CoeffSumLeTwo k lam γ f`
($0 \le \gamma < 1$). -/
theorem distortion_alShaqsiDarusErF_lower_of_coeffSumLeTwo {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖harmonicCoeffB f 1‖) * ‖z‖ - erOpDistortionCoeff γ ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 ≤
      ‖alShaqsiDarusErF k lam f z‖ := by
  obtain ⟨hsa, hsb, hsum⟩ := tail_coeff_sum_alShaqsiDarusErF_le hγ0 hγ1 hf hc
  have hbd := le_norm_of_tail_coeff_sum_le (hf.isInClassH_alShaqsiDarusErF k lam) hsa hsb hsum hz
  have hb1 : harmonicCoeffB (alShaqsiDarusErF k lam f) 1 = harmonicCoeffB f 1 := by
    rw [hf.harmonicCoeffB_alShaqsiDarusErF k lam 1, alShaqsiDarusFactor_one, normErrorCoeff_one,
      one_mul, one_mul]
  rwa [hb1] at hbd

/-- Unconditional upper distortion bound on $\mathbb{U}$ for the operator image
$C_\lambda^k \mathcal{ERF}$ of any $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$
with $0 \le \gamma < 1$. -/
theorem distortion_alShaqsiDarusErF_upper {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖alShaqsiDarusErF k lam f z‖ ≤
      (1 + ‖harmonicCoeffB f 1‖) * ‖z‖ + erOpDistortionCoeff γ ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 := by
  obtain ⟨hf, hc⟩ := isInClassH_and_coeffSumLeTwo_of_eshBar hγ0 hγ1 hbar
  exact distortion_alShaqsiDarusErF_upper_of_coeffSumLeTwo hγ0 hγ1 hf hc hz

/-- Unconditional lower distortion bound on $\mathbb{U}$ for the operator image
$C_\lambda^k \mathcal{ERF}$ of any $f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$
with $0 \le \gamma < 1$. -/
theorem distortion_alShaqsiDarusErF_lower {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖harmonicCoeffB f 1‖) * ‖z‖ - erOpDistortionCoeff γ ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 ≤
      ‖alShaqsiDarusErF k lam f z‖ := by
  obtain ⟨hf, hc⟩ := isInClassH_and_coeffSumLeTwo_of_eshBar hγ0 hγ1 hbar
  exact distortion_alShaqsiDarusErF_lower_of_coeffSumLeTwo hγ0 hγ1 hf hc hz

/-- Tail coefficient sum bound for $f \in \mathcal{H}$ satisfying `CoeffSumLeTwo k lam γ f` when
all active coefficients of degree $n \ge 2$ have weights bounded below by $M > 0$. -/
theorem tail_coeff_sum_le_of_weight_ge {k lam : ℕ} {γ M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hM : 0 < M) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f)
    (hMA : ∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 → M ≤ coeffWeightA k lam γ (m + 2))
    (hMB : ∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 → M ≤ coeffWeightB k lam γ (m + 2)) :
    Summable (fun m : ℕ ↦ ‖harmonicCoeffA f (m + 2)‖) ∧
    Summable (fun m : ℕ ↦ ‖harmonicCoeffB f (m + 2)‖) ∧
    (∑' m : ℕ, ‖harmonicCoeffA f (m + 2)‖) + (∑' m : ℕ, ‖harmonicCoeffB f (m + 2)‖) ≤
      M⁻¹ * (1 - (1 + γ) / (1 - γ) * ‖harmonicCoeffB f 1‖) := by
  obtain ⟨hsa, hsb, hsum⟩ := tail_sum_ge_two_le_of_coeffSumLeTwo hγ0 hγ1 hf hc
  exact summable_and_add_tsum_le_of_le_mul (inv_nonneg.mpr hM.le) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_nonneg _) hsa hsb hsum (fun m ↦ norm_le_inv_mul_of_weight_ge hM (hMA m))
    (fun m ↦ norm_le_inv_mul_of_weight_ge hM (hMB m))

/-- Upper distortion bound on $\mathbb{U}$ for
$f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ ($0 \le \gamma < 1$) whose
active coefficients of degree $n \ge 2$ have weights bounded below by $M > 0$. -/
theorem distortion_upper_of_weight_ge {k lam : ℕ} {γ M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hM : 0 < M) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    (hMA : ∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 → M ≤ coeffWeightA k lam γ (m + 2))
    (hMB : ∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 → M ≤ coeffWeightB k lam γ (m + 2))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + ‖harmonicCoeffB f 1‖) * ‖z‖ +
      M⁻¹ * (1 - (1 + γ) / (1 - γ) * ‖harmonicCoeffB f 1‖) * ‖z‖ ^ 2 := by
  obtain ⟨hf, hc⟩ := isInClassH_and_coeffSumLeTwo_of_eshBar hγ0 hγ1 hbar
  obtain ⟨hsa, hsb, hsum⟩ := tail_coeff_sum_le_of_weight_ge hγ0 hγ1 hM hf hc hMA hMB
  exact norm_le_of_tail_coeff_sum_le hf hsa hsb hsum hz

/-- Lower distortion bound on $\mathbb{U}$ for
$f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ ($0 \le \gamma < 1$) whose
active coefficients of degree $n \ge 2$ have weights bounded below by $M > 0$. -/
theorem distortion_lower_of_weight_ge {k lam : ℕ} {γ M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hM : 0 < M) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    (hMA : ∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 → M ≤ coeffWeightA k lam γ (m + 2))
    (hMB : ∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 → M ≤ coeffWeightB k lam γ (m + 2))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖harmonicCoeffB f 1‖) * ‖z‖ -
      M⁻¹ * (1 - (1 + γ) / (1 - γ) * ‖harmonicCoeffB f 1‖) * ‖z‖ ^ 2 ≤ ‖f z‖ := by
  obtain ⟨hf, hc⟩ := isInClassH_and_coeffSumLeTwo_of_eshBar hγ0 hγ1 hbar
  obtain ⟨hsa, hsb, hsum⟩ := tail_coeff_sum_le_of_weight_ge hγ0 hγ1 hM hf hc hMA hMB
  exact le_norm_of_tail_coeff_sum_le hf hsa hsb hsum hz

/-- Upper distortion bound with `paperDistortionCoeff` for
$f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ ($0 \le \gamma < 1$) whose
active degree $n \ge 2$ coefficients have weights bounded below by `coeffWeightA k lam γ 2`. -/
theorem distortion_upper_of_weight_ge_two {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    (hMA : ∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 →
      coeffWeightA k lam γ 2 ≤ coeffWeightA k lam γ (m + 2))
    (hMB : ∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 →
      coeffWeightA k lam γ 2 ≤ coeffWeightB k lam γ (m + 2))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖f z‖ ≤ (1 + ‖harmonicCoeffB f 1‖) * ‖z‖ +
      paperDistortionCoeff k lam γ ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 := by
  rw [paperDistortionCoeff_eq_inv_coeffWeightA_two k lam hγ1]
  exact distortion_upper_of_weight_ge hγ0 hγ1 (coeffWeightA_pos k lam hγ1 (Nat.le_succ 1))
    hbar hMA hMB hz

/-- Lower distortion bound with `paperDistortionCoeff` for
$f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ ($0 \le \gamma < 1$) whose
active degree $n \ge 2$ coefficients have weights bounded below by `coeffWeightA k lam γ 2`. -/
theorem distortion_lower_of_weight_ge_two {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    (hMA : ∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 →
      coeffWeightA k lam γ 2 ≤ coeffWeightA k lam γ (m + 2))
    (hMB : ∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 →
      coeffWeightA k lam γ 2 ≤ coeffWeightB k lam γ (m + 2))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖harmonicCoeffB f 1‖) * ‖z‖ -
      paperDistortionCoeff k lam γ ‖harmonicCoeffB f 1‖ * ‖z‖ ^ 2 ≤ ‖f z‖ := by
  rw [paperDistortionCoeff_eq_inv_coeffWeightA_two k lam hγ1]
  exact distortion_lower_of_weight_ge hγ0 hγ1 (coeffWeightA_pos k lam hγ1 (Nat.le_succ 1))
    hbar hMA hMB hz

end DistortionBounds

/-! ### Covering disk theorems via invariance of domain -/

section Covering

/-- Every function in $\mathcal{H}$ vanishes at `0`. -/
theorem IsInClassH.map_zero {f : ℂ → ℂ} (hf : IsInClassH f) : f 0 = 0 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  rw [hf.eqOn_analyticPart_add_conj h0]
  dsimp only
  rw [hf.isNormalizedAnalytic_analyticPart.map_zero, hf.coanalyticPart_zero,
    RingHom.map_zero (starRingEnd ℂ), add_zero]

/-- Every function in $\mathcal{H}$ is continuous on the open unit disk $\mathbb{U}$. -/
theorem IsInClassH.continuousOn {f : ℂ → ℂ} (hf : IsInClassH f) :
    ContinuousOn f (Metric.ball (0 : ℂ) 1) := by
  have hc : ContinuousOn (fun z ↦ analyticPart f z + starRingEnd ℂ (coanalyticPart f z))
      (Metric.ball (0 : ℂ) 1) :=
    hf.isNormalizedAnalytic_analyticPart.differentiableOn.continuousOn.add
      (Complex.continuous_conj.comp_continuousOn hf.differentiableOn_coanalyticPart.continuousOn)
  exact hc.congr hf.eqOn_analyticPart_add_conj

/-- General covering-disk theorem on the open unit disk: if `f : ℂ → ℂ` is continuous and
injective on `Metric.ball 0 1` with `f 0 = 0` and satisfies the quadratic lower bound
`A * ‖z‖ - B * ‖z‖ ^ 2 ≤ ‖f z‖` on `Metric.ball 0 1`, then
`Metric.ball (0 : ℂ) (A - B) ⊆ f '' Metric.ball (0 : ℂ) 1`. -/
theorem covering_of_injOn_of_quad_lower_bound {f : ℂ → ℂ} {A B : ℝ}
    (hcont : ContinuousOn f (Metric.ball (0 : ℂ) 1))
    (hinj : Set.InjOn f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hlb : ∀ z ∈ Metric.ball (0 : ℂ) 1, A * ‖z‖ - B * ‖z‖ ^ 2 ≤ ‖f z‖) :
    Metric.ball (0 : ℂ) (A - B) ⊆ f '' Metric.ball (0 : ℂ) 1 := by
  intro w hw
  have hw_lt : ‖w‖ < A - B := mem_ball_zero_iff.mp hw
  let q : ℝ → ℝ := fun s ↦ A * s - B * s ^ 2
  have hq_cont : Continuous q := by
    dsimp only [q]
    fun_prop
  have hq_tend : Tendsto q (𝓝[<] (1 : ℝ)) (𝓝 (A - B)) := by
    have h1 : q 1 = A - B := by dsimp only [q]; ring
    rw [← h1]
    exact hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev_lt : ∀ᶠ s in 𝓝[<] (1 : ℝ), ‖w‖ < q s :=
    hq_tend.eventually (isOpen_Ioi.mem_nhds hw_lt)
  have hev_ioo : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨s, hs_lt, hs0, hs1⟩ := (hev_lt.and hev_ioo).exists
  have hcont_s : ContinuousOn f (Metric.closedBall (0 : ℂ) s) :=
    hcont.mono (Metric.closedBall_subset_ball hs1)
  have hinj_s : Set.InjOn f (Metric.ball (0 : ℂ) s) :=
    hinj.mono (Metric.ball_subset_ball hs1.le)
  have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) s, q s ≤ ‖f z - f 0‖ := by
    intro z hz
    have hzn : ‖z‖ = s := mem_sphere_zero_iff_norm.mp hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hzn]
      exact hs1
    rw [hf0, sub_zero]
    simpa [q, hzn] using hlb z hz1
  have hcov : Metric.ball (f 0) (q s) ⊆ f '' Metric.ball (0 : ℂ) s :=
    Complex.ball_subset_image_ball_of_continuousOn_of_injOn hs0 hcont_s hinj_s hsphere
  rw [hf0] at hcov
  have hw_s : w ∈ f '' Metric.ball (0 : ℂ) s := hcov (mem_ball_zero_iff.mpr hs_lt)
  exact Set.image_mono (Metric.ball_subset_ball hs1.le) hw_s

/-- Covering disk theorem for the harmonic error operator image $C_\lambda^k \mathcal{ERF}$ under
`CoeffSumLeTwo k lam γ f` and `‖harmonicCoeffB f 1‖ < 1` ($0 \le \gamma < 1$). -/
theorem covering_alShaqsiDarusErF_of_coeffSumLeTwo {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hf : IsInClassH f)
    (hc : CoeffSumLeTwo k lam γ f) (hb1 : ‖harmonicCoeffB f 1‖ < 1) :
    Metric.ball (0 : ℂ) (erOpCoveringRadius γ ‖harmonicCoeffB f 1‖) ⊆
      alShaqsiDarusErF k lam f '' Metric.ball (0 : ℂ) 1 := by
  have hSH : IsInClassSH (alShaqsiDarusErF k lam f) :=
    alShaqsiDarusErF_isInClassSH_of_coeffSumLeTwo hγ0 hγ1 hf hc hb1
  have hFH : IsInClassH (alShaqsiDarusErF k lam f) := (isInClassSH_iff.mp hSH).1
  have hFinj : Set.InjOn (alShaqsiDarusErF k lam f) (Metric.ball (0 : ℂ) 1) :=
    (isInClassSH_iff.mp hSH).2.1
  rw [erOpCoveringRadius_eq_sub (by linarith : γ ≠ 2)]
  exact covering_of_injOn_of_quad_lower_bound hFH.continuousOn hFinj hFH.map_zero
    fun z hz ↦ distortion_alShaqsiDarusErF_lower_of_coeffSumLeTwo hγ0 hγ1 hf hc hz

/-- Covering disk theorem for the harmonic error operator image $C_\lambda^k \mathcal{ERF}$ of any
$f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ with $0 \le \gamma < 1$ and
$|b_1| < 1$. -/
theorem covering_alShaqsiDarusErF {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    (hb1 : ‖harmonicCoeffB f 1‖ < 1) :
    Metric.ball (0 : ℂ) (erOpCoveringRadius γ ‖harmonicCoeffB f 1‖) ⊆
      alShaqsiDarusErF k lam f '' Metric.ball (0 : ℂ) 1 := by
  obtain ⟨hf, hc⟩ := isInClassH_and_coeffSumLeTwo_of_eshBar hγ0 hγ1 hbar
  exact covering_alShaqsiDarusErF_of_coeffSumLeTwo hγ0 hγ1 hf hc hb1

/-- Covering disk theorem for the harmonic error operator image $C_\lambda^k \mathcal{ERF}$ of any
$f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ when $0 < \gamma < 1$, where
$|b_1| < 1$ holds automatically. -/
theorem covering_alShaqsiDarusErF_of_pos {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f) :
    Metric.ball (0 : ℂ) (erOpCoveringRadius γ ‖harmonicCoeffB f 1‖) ⊆
      alShaqsiDarusErF k lam f '' Metric.ball (0 : ℂ) 1 := by
  obtain ⟨hf, hc⟩ := isInClassH_and_coeffSumLeTwo_of_eshBar hγ0.le hγ1 hbar
  exact covering_alShaqsiDarusErF hγ0.le hγ1 hbar
    (norm_harmonicCoeffB_one_lt_one_of_pos hγ0 hγ1 hf hc)

/-- Covering disk theorem for univalent
$f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ ($0 \le \gamma < 1$) whose
active coefficients of degree $n \ge 2$ have weights bounded below by $M > 0$. -/
theorem covering_of_injOn_of_weight_ge {k lam : ℕ} {γ M : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hM : 0 < M) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    (hinj : Set.InjOn f (Metric.ball (0 : ℂ) 1))
    (hMA : ∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 → M ≤ coeffWeightA k lam γ (m + 2))
    (hMB : ∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 → M ≤ coeffWeightB k lam γ (m + 2)) :
    Metric.ball (0 : ℂ)
        ((1 - ‖harmonicCoeffB f 1‖) -
          M⁻¹ * (1 - (1 + γ) / (1 - γ) * ‖harmonicCoeffB f 1‖)) ⊆
      f '' Metric.ball (0 : ℂ) 1 := by
  have hf : IsInClassH f := (hasAlternatingForm_iff.mp (isInClassESHBar_iff.mp hbar).1).1
  exact covering_of_injOn_of_quad_lower_bound hf.continuousOn hinj hf.map_zero
    fun z hz ↦ distortion_lower_of_weight_ge hγ0 hγ1 hM hbar hMA hMB hz

/-- Covering disk theorem with `paperCoveringRadius` for univalent
$f \in \mathcal{E}S_{\overline{\mathcal{H}}}(k, \lambda, \gamma)$ ($0 \le \gamma < 1$) whose
active degree $n \ge 2$ coefficients have weights bounded below by `coeffWeightA k lam γ 2`. -/
theorem covering_of_injOn_of_weight_ge_two {k lam : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {f : ℂ → ℂ} (hbar : IsInClassESHBar k lam γ f)
    (hinj : Set.InjOn f (Metric.ball (0 : ℂ) 1))
    (hMA : ∀ m : ℕ, harmonicCoeffA f (m + 2) ≠ 0 →
      coeffWeightA k lam γ 2 ≤ coeffWeightA k lam γ (m + 2))
    (hMB : ∀ m : ℕ, harmonicCoeffB f (m + 2) ≠ 0 →
      coeffWeightA k lam γ 2 ≤ coeffWeightB k lam γ (m + 2)) :
    Metric.ball (0 : ℂ) (paperCoveringRadius k lam γ ‖harmonicCoeffB f 1‖) ⊆
      f '' Metric.ball (0 : ℂ) 1 := by
  rw [paperCoveringRadius_eq_sub k lam (by linarith : γ ≠ 2),
    paperDistortionCoeff_eq_inv_coeffWeightA_two k lam hγ1]
  exact covering_of_injOn_of_weight_ge hγ0 hγ1 (coeffWeightA_pos k lam hγ1 (Nat.le_succ 1))
    hbar hinj hMA hMB

end Covering

end Papers.arxiv_2510_20710
