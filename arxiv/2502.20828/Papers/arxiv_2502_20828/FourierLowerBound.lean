module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Nagel, "On the $L_2$-discrepancy of
   Latin hypercubes", arXiv:2502.20828, https://arxiv.org/abs/2502.20828v1, DOI:
   https://doi.org/10.1007/s00605-025-02065-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20828.WeakLatinHypercube
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Fourier Representation and Discrepancy Lower Bounds for Weak Latin Hypercubes

Discrete Fourier decomposition of weighted periodic $L_2$-discrepancy on the $d$-dimensional
discretized torus $G = \frac{1}{M} \{0, 1, \dots, M - 1\}^d$, cosine interpolation and
permutation-set specializations, and general periodic and extreme $L_2$-discrepancy lower bounds
for weak $M$-Latin hypercubes.

## Main declarations

* `Papers.arxiv_2502_20828.discrepancyFourierWeight1D`,
  `Papers.arxiv_2502_20828.discrepancyFourierWeight`,
  `Papers.arxiv_2502_20828.sum_discrepancyEta_mul_cos_eq`,
  `Papers.arxiv_2502_20828.zpow_neg_mul_fourierEigenvalue_discrepancyEta`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_discretizedTorus_eq_fourier`:
  1D and $d$-dimensional Fourier discrepancy weights $\mu_{\mathbf{f}}$, exact discrete Fourier
  cosine sum evaluation of `discrepancyEta`, and the discrete Fourier spectral representation of
  $L_2^{\mathrm{per}}(G, w)^2$.
* `Papers.arxiv_2502_20828.discrepancyEta_div_eq_cos_sum`,
  `Papers.arxiv_2502_20828.discrepancyEta_div_eq_cos_sum_Ico`:
  discrete Fourier cosine interpolation identity for
  $\frac{1}{2} - \frac{m}{M} + \frac{m^2}{M^2}$ at $m \in \{0, 1, \dots, M - 1\}$.
* `Papers.arxiv_2502_20828.sum_permSet_exp_fst_eq_zero`,
  `Papers.arxiv_2502_20828.sum_permSet_exp_snd_eq_zero`,
  `Papers.arxiv_2502_20828.periodicEnergy_permSet_eq`,
  `Papers.arxiv_2502_20828.periodicEnergy_permSet_ne_div_sq`,
  `Papers.arxiv_2502_20828.periodicEnergy_discrepancyEta_permSet_ne_div_sq`,
  `Papers.arxiv_2502_20828.periodicEnergy_discrepancyEta_permSet_refl_two_ne_div_sq`,
  `Papers.arxiv_2502_20828.l2PeriodicDiscrepancySq_permSet_eq_fourier`:
  permutation-set vanishing along nonzero axis frequencies, canonical periodic energy Fourier
  expansion, statement-discrepancy check for the $\mathbf{f} = (0, 0)$ leading term, and the
  discrete Fourier formula for $L_2^{\mathrm{per}}(P_\sigma)^2$.
* `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_ge_zero_freq_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancySq_ge_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.weightedL2PeriodicDiscrepancy_ge_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.l2PeriodicDiscrepancy_ge_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.weightedL2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.l2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.extremeLowerBoundErr`,
  `Papers.arxiv_2502_20828.tendsto_extremeLowerBoundErr_atTop`,
  `Papers.arxiv_2502_20828.weightedL2ExtremeDiscrepancy_ge_of_weakLatinHypercube`,
  `Papers.arxiv_2502_20828.l2ExtremeDiscrepancy_ge_of_weakLatinHypercube`:
  periodic and extreme $L_2$-discrepancy lower bounds for weak $M$-Latin hypercubes in all
  dimensions $d \ge 2$, together with explicit $o(1)$ relative error profile convergence.
* `Papers.arxiv_2502_20828.discrepancyEta_div_eq_cos_sum_two_one`,
  `Papers.arxiv_2502_20828.l2PeriodicDiscrepancySq_permSet_refl_two`,
  `Papers.arxiv_2502_20828.weightedL2LowerBounds_cyclic_three_two`:
  concrete non-vacuity evaluations at $M = 2$ and $(d, M) = (3, 2)$.

## Source correspondence

* `sn-article.tex` (`arXiv:2502.20828v1`):
  - `\label{cor:svd_periodic discrepancy}` (`lines 955-968`):
    `discrepancyFourierWeight1D`, `discrepancyFourierWeight`, `sum_discrepancyEta_mul_cos_eq`,
    `zpow_neg_mul_fourierEigenvalue_discrepancyEta`,
    `weightedL2PeriodicDiscrepancySq_discretizedTorus_eq_fourier`.
  - `\label{rem:svd_periodic_discrepancy}` (i) (`lines 1000-1004`):
    `discrepancyEta_div_eq_cos_sum`, `discrepancyEta_div_eq_cos_sum_Ico`.
  - `\label{rem:svd_periodic_discrepancy}` (ii) (`lines 1006-1017`):
    `sum_permSet_exp_fst_eq_zero`, `sum_permSet_exp_snd_eq_zero`, `periodicEnergy_permSet_eq`,
    `periodicEnergy_permSet_ne_div_sq`, `periodicEnergy_discrepancyEta_permSet_ne_div_sq`,
    `periodicEnergy_discrepancyEta_permSet_refl_two_ne_div_sq`,
    `l2PeriodicDiscrepancySq_permSet_eq_fourier`.
  - `\label{cor:lower_bound_latin_hypercube_discrepancy}` (`lines 1040-1050`):
    `weightedL2PeriodicDiscrepancySq_ge_zero_freq_of_weakLatinHypercube`,
    `weightedL2PeriodicDiscrepancySq_ge_of_weakLatinHypercube`,
    `weightedL2PeriodicDiscrepancy_ge_of_weakLatinHypercube`,
    `l2PeriodicDiscrepancy_ge_of_weakLatinHypercube`,
    `weightedL2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube`,
    `l2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube`,
    `extremeLowerBoundErr`, `tendsto_extremeLowerBoundErr_atTop`,
    `weightedL2ExtremeDiscrepancy_ge_of_weakLatinHypercube`,
    `l2ExtremeDiscrepancy_ge_of_weakLatinHypercube`.

## Formalization Notes

* Statement discrepancy in `\label{rem:svd_periodic_discrepancy}` (ii), line 1008 of
  `sn-article.tex` (`arXiv:2502.20828v1`): the displayed formula
  prints $T^2 / M^2$ for the $\mathbf{f} = (0, 0)$ contribution to
  $E_{\mathcal{T}}^{\mathrm{per}}(\sigma)$. Since
  $\lambda_{(0, 0)} = T^2$ and $\left|\sum_{m=0}^{M-1} 1\right|^2 = M^2$, multiplying by $M^{-2}$
  yields $T^2$ rather than $T^2 / M^2$ (as already used consistently in the immediately following
  specialization for $L_2^{\mathrm{per}}(\sigma)^2$ on lines 1013–1014, where
  $-\frac{M^2}{9} + T^2 = -\frac{M^2}{9} + \bigl(\frac{2M^2 + 1}{6M}\bigr)^2 =
  \frac{1}{9} + \frac{1}{36 M^2}$). Verified by `periodicEnergy_permSet_ne_div_sq`,
  `periodicEnergy_discrepancyEta_permSet_ne_div_sq`, and
  `periodicEnergy_discrepancyEta_permSet_refl_two_ne_div_sq`, and repaired in
  `periodicEnergy_permSet_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2502_20828

open MeasureTheory Set Filter NumberTheory.Discrepancy
open scoped BigOperators Topology

/-! ### 1. Discrepancy Fourier Weights and Torus Spectral Decomposition -/

/-- One-dimensional Fourier discrepancy weight
$\mu_{f_k} = \frac{1}{3} + \frac{1}{6 M^2}$ for $f_k = 0$ and
$\mu_{f_k} = \frac{1}{2 M^2 \sin^2(\pi f_k / M)}$ for $f_k \neq 0$. -/
noncomputable def discrepancyFourierWeight1D (M : ℕ) (fk : Fin M) : ℝ :=
  if (fk : ℕ) = 0 then 1 / 3 + 1 / (6 * (M : ℝ) ^ 2)
  else 1 / (2 * (M : ℝ) ^ 2 * Real.sin (Real.pi * (fk : ℝ) / (M : ℝ)) ^ 2)

theorem discrepancyFourierWeight1D_def (M : ℕ) (fk : Fin M) :
    discrepancyFourierWeight1D M fk =
      if (fk : ℕ) = 0 then 1 / 3 + 1 / (6 * (M : ℝ) ^ 2)
      else 1 / (2 * (M : ℝ) ^ 2 * Real.sin (Real.pi * (fk : ℝ) / (M : ℝ)) ^ 2) :=
  rfl

@[simp, grind =] theorem discrepancyFourierWeight1D_of_val_eq_zero {M : ℕ} {fk : Fin M}
    (h0 : (fk : ℕ) = 0) :
    discrepancyFourierWeight1D M fk = 1 / 3 + 1 / (6 * (M : ℝ) ^ 2) := by
  simp [discrepancyFourierWeight1D_def, h0]

/-- Evaluation of `discrepancyFourierWeight1D` at $f_k = 0$. -/
@[simp] theorem discrepancyFourierWeight1D_zero {M : ℕ} [NeZero M] :
    discrepancyFourierWeight1D M 0 = 1 / 3 + 1 / (6 * (M : ℝ) ^ 2) := by
  simp [discrepancyFourierWeight1D_def]

/-- Evaluation of `discrepancyFourierWeight1D` at a nonzero frequency $f_k \neq 0$. -/
theorem discrepancyFourierWeight1D_of_ne_zero {M : ℕ} {fk : Fin M} (hfk : (fk : ℕ) ≠ 0) :
    discrepancyFourierWeight1D M fk =
      1 / (2 * (M : ℝ) ^ 2 * Real.sin (Real.pi * (fk : ℝ) / (M : ℝ)) ^ 2) := by
  simp [discrepancyFourierWeight1D_def, hfk]

private lemma sin_pi_mul_fin_div_pos {M : ℕ} (hM : 1 ≤ M) {fk : Fin M} (hfk : (fk : ℕ) ≠ 0) :
    0 < Real.sin (Real.pi * (fk : ℝ) / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hfk_pos : (0 : ℝ) < (fk : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hfk
  have hfk_lt : (fk : ℝ) < (M : ℝ) := by exact_mod_cast fk.isLt
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ hMpos]
  nlinarith [Real.pi_pos]

/-- Strict positivity of every 1D Fourier discrepancy weight for $M \ge 1$. -/
theorem discrepancyFourierWeight1D_pos {M : ℕ} (hM : 1 ≤ M) (fk : Fin M) :
    0 < discrepancyFourierWeight1D M fk := by
  by_cases hfk : (fk : ℕ) = 0
  · rw [discrepancyFourierWeight1D_of_val_eq_zero hfk]; positivity
  · rw [discrepancyFourierWeight1D_of_ne_zero hfk]
    have hsin := sin_pi_mul_fin_div_pos hM hfk
    positivity

/-- Multidimensional Fourier discrepancy weight
$\mu_{\mathbf{f}} = \prod_{k=1}^d \mu_{f_k}$ for $\mathbf{f} \in \mathrm{Fin}\,d \to
\mathrm{Fin}\,M$. -/
noncomputable def discrepancyFourierWeight {d M : ℕ} (f : Fin d → Fin M) : ℝ :=
  ∏ k : Fin d, discrepancyFourierWeight1D M (f k)

theorem discrepancyFourierWeight_def {d M : ℕ} (f : Fin d → Fin M) :
    discrepancyFourierWeight f = ∏ k : Fin d, discrepancyFourierWeight1D M (f k) :=
  rfl

@[simp, grind =] theorem discrepancyFourierWeight_apply {d M : ℕ} (f : Fin d → Fin M) :
    discrepancyFourierWeight f = ∏ k : Fin d, discrepancyFourierWeight1D M (f k) :=
  rfl

/-- Evaluation of `discrepancyFourierWeight` at the zero frequency vector $\mathbf{f} = 0$. -/
theorem discrepancyFourierWeight_zero {d M : ℕ} [NeZero M] :
    discrepancyFourierWeight (0 : Fin d → Fin M) = (1 / 3 + 1 / (6 * (M : ℝ) ^ 2)) ^ d := by
  simp

/-- Strict positivity of every $d$-dimensional Fourier discrepancy weight for $M \ge 1$. -/
theorem discrepancyFourierWeight_pos {d M : ℕ} (hM : 1 ≤ M) (f : Fin d → Fin M) :
    0 < discrepancyFourierWeight f :=
  Finset.prod_pos fun k _ ↦ discrepancyFourierWeight1D_pos hM (f k)

private lemma one_sub_sq_sum_mul_pow (ζ : ℂ) (M : ℕ) :
    (1 - ζ) ^ 2 * ∑ m ∈ Finset.range M, (m : ℂ) * ζ ^ m =
      ζ - (M : ℂ) * ζ ^ M + ((M : ℂ) - 1) * ζ ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    simp only [pow_succ]
    ring

private lemma one_sub_cube_sum_sq_mul_pow (ζ : ℂ) (M : ℕ) :
    (1 - ζ) ^ 3 * ∑ m ∈ Finset.range M, (m : ℂ) ^ 2 * ζ ^ m =
      ζ + ζ ^ 2 - (M : ℂ) ^ 2 * ζ ^ M + (2 * (M : ℂ) ^ 2 - 2 * (M : ℂ) - 1) * ζ ^ (M + 1) -
        ((M : ℂ) - 1) ^ 2 * ζ ^ (M + 2) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    simp only [pow_succ]
    ring

private lemma one_sub_exp_two_mul_I_sq (θ : ℝ) :
    (1 - Complex.exp (2 * (θ : ℂ) * Complex.I)) ^ 2 =
      -4 * (Real.sin θ : ℂ) ^ 2 * Complex.exp (2 * (θ : ℂ) * Complex.I) := by
  have hsub : 1 - Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      show (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I by ring]
  have hsin : Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I) =
      -2 * Complex.I * (Real.sin θ : ℂ) := by
    rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    push_cast [Real.cos_neg, Real.sin_neg]
    ring
  rw [hsub, hsin, mul_pow, ← Complex.exp_nat_mul]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc Complex.exp ((2 : ℕ) * ((θ : ℂ) * Complex.I)) * (-2 * Complex.I * (Real.sin θ : ℂ)) ^ 2
      = Complex.exp (2 * (θ : ℂ) * Complex.I) * (4 * Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2) := by
        rw [show ((2 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = 2 * (θ : ℂ) * Complex.I by
          push_cast; ring]
        ring
    _ = -4 * (Real.sin θ : ℂ) ^ 2 * Complex.exp (2 * (θ : ℂ) * Complex.I) := by
        rw [hI2]; ring

/-- Closed-form evaluation of the 1D discrete Fourier cosine sum of `discrepancyEta`:
$$M^{-1} \sum_{m=0}^{M-1} \eta\Bigl(\frac{m}{M}\Bigr) \cos\Bigl(\frac{2\pi f_k m}{M}\Bigr) =
\mu_{f_k}.$$ -/
theorem sum_discrepancyEta_mul_cos_eq {M : ℕ} (hM : 1 ≤ M) (fk : Fin M) :
    (M : ℝ)⁻¹ * ∑ m : Fin M,
        discrepancyEta ((m : ℝ) / (M : ℝ)) *
          Real.cos (2 * Real.pi * (fk : ℝ) * (m : ℝ) / (M : ℝ)) =
      discrepancyFourierWeight1D M fk := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  by_cases hfk : (fk : ℕ) = 0
  · rw [discrepancyFourierWeight1D_of_val_eq_zero hfk]
    have hfkR : (fk : ℝ) = 0 := by exact_mod_cast hfk
    have hterm (m : Fin M) :
        discrepancyEta ((m : ℝ) / (M : ℝ)) *
            Real.cos (2 * Real.pi * (fk : ℝ) * (m : ℝ) / (M : ℝ)) =
          discrepancyEtp 0 ((m : ℝ) / (M : ℝ)) := by
      rw [hfkR, discrepancyEta_apply, discrepancyEtp_apply, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
      simp
    simp_rw [hterm, ← energyRowSum_def, energyRowSum_discrepancyEtp hM]
    field_simp; ring
  · rw [discrepancyFourierWeight1D_of_ne_zero hfk]
    have hMC0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsin_pos : 0 < Real.sin (Real.pi * (fk : ℝ) / (M : ℝ)) := sin_pi_mul_fin_div_pos hM hfk
    have hsinC0 : (Real.sin (Real.pi * (fk : ℝ) / (M : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsin_pos.ne'
    let θ : ℝ := Real.pi * (fk : ℝ) / (M : ℝ)
    let ζ : ℂ := Complex.exp (2 * (θ : ℂ) * Complex.I)
    have hζ_pow (m : ℕ) :
        Complex.exp (2 * Real.pi * Complex.I * (fk : ℂ) * (m : ℂ) / (M : ℂ)) = ζ ^ m := by
      dsimp only [ζ, θ]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hζM : ζ ^ M = 1 := by
      rw [← hζ_pow M]
      rw [show 2 * Real.pi * Complex.I * (fk : ℂ) * (M : ℂ) / (M : ℂ) =
        (fk : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
      exact Complex.exp_nat_mul_two_pi_mul_I fk.1
    have h1sub_sq : (1 - ζ) ^ 2 = -4 * (Real.sin θ : ℂ) ^ 2 * ζ := one_sub_exp_two_mul_I_sq θ
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    have h1sub_ne : (1 - ζ) ≠ 0 := by
      intro h0
      have hsq0 : (1 - ζ) ^ 2 = 0 := by rw [h0]; ring
      rw [h1sub_sq] at hsq0
      exact absurd hsq0 (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsinC0)) hζ_ne)
    have hsum0 : ∑ m ∈ Finset.range M, ζ ^ m = 0 := by
      have hg := geom_sum_mul ζ M
      rw [hζM, sub_self] at hg
      have hζ1 : ζ - 1 ≠ 0 := fun h ↦ h1sub_ne (by linear_combination -h)
      exact (mul_eq_zero.mp hg).resolve_right hζ1
    have hsum1 : (1 - ζ) ^ 2 * ∑ m ∈ Finset.range M, (m : ℂ) * ζ ^ m = -(M : ℂ) + (M : ℂ) * ζ := by
      have h1 := one_sub_sq_sum_mul_pow ζ M
      have hM1 : ζ ^ (M + 1) = ζ := by rw [pow_succ, hζM, one_mul]
      rw [hM1, hζM] at h1
      linear_combination h1
    have hsum2 : (1 - ζ) ^ 3 * ∑ m ∈ Finset.range M, (m : ℂ) ^ 2 * ζ ^ m =
        -(M : ℂ) ^ 2 + (2 * (M : ℂ) ^ 2 - 2 * (M : ℂ)) * ζ -
          ((M : ℂ) - 1) ^ 2 * ζ ^ 2 + ζ ^ 2 := by
      have h2 := one_sub_cube_sum_sq_mul_pow ζ M
      have hM1 : ζ ^ (M + 1) = ζ := by rw [pow_succ, hζM, one_mul]
      have hM2 : ζ ^ (M + 2) = ζ ^ 2 := by
        rw [show M + 2 = (M + 1) + 1 by omega, pow_succ, hM1, sq]
      rw [hM2, hM1, hζM] at h2
      linear_combination h2
    have hcomb_cube :
        (1 - ζ) ^ 3 * ∑ m ∈ Finset.range M,
            ((1 / 2 : ℂ) - (m : ℂ) / (M : ℂ) + (m : ℂ) ^ 2 / (M : ℂ) ^ 2) * ζ ^ m =
          (1 - ζ) * (-2 * ζ / (M : ℂ)) := by
      have hsplit : ∑ m ∈ Finset.range M,
            ((1 / 2 : ℂ) - (m : ℂ) / (M : ℂ) + (m : ℂ) ^ 2 / (M : ℂ) ^ 2) * ζ ^ m =
          (1 / 2 : ℂ) * (∑ m ∈ Finset.range M, ζ ^ m) -
            (1 / (M : ℂ)) * (∑ m ∈ Finset.range M, (m : ℂ) * ζ ^ m) +
            (1 / (M : ℂ) ^ 2) * (∑ m ∈ Finset.range M, (m : ℂ) ^ 2 * ζ ^ m) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [hsplit, hsum0, mul_zero, zero_sub]
      calc (1 - ζ) ^ 3 * (-(1 / (M : ℂ) * ∑ m ∈ Finset.range M, (m : ℂ) * ζ ^ m) +
              1 / (M : ℂ) ^ 2 * ∑ m ∈ Finset.range M, (m : ℂ) ^ 2 * ζ ^ m)
          = -(1 / (M : ℂ)) * (1 - ζ) * ((1 - ζ) ^ 2 * ∑ m ∈ Finset.range M, (m : ℂ) * ζ ^ m) +
              (1 / (M : ℂ) ^ 2) * ((1 - ζ) ^ 3 * ∑ m ∈ Finset.range M, (m : ℂ) ^ 2 * ζ ^ m) := by
            ring
        _ = (1 - ζ) * (-2 * ζ / (M : ℂ)) := by
            rw [hsum1, hsum2]
            field_simp [hMC0]
            ring
    have hcomb_sq :
        (1 - ζ) ^ 2 * ∑ m ∈ Finset.range M,
            ((1 / 2 : ℂ) - (m : ℂ) / (M : ℂ) + (m : ℂ) ^ 2 / (M : ℂ) ^ 2) * ζ ^ m =
          -2 * ζ / (M : ℂ) := by
      apply mul_left_cancel₀ h1sub_ne
      calc (1 - ζ) * ((1 - ζ) ^ 2 * ∑ m ∈ Finset.range M,
              ((1 / 2 : ℂ) - (m : ℂ) / (M : ℂ) + (m : ℂ) ^ 2 / (M : ℂ) ^ 2) * ζ ^ m)
          = (1 - ζ) ^ 3 * ∑ m ∈ Finset.range M,
              ((1 / 2 : ℂ) - (m : ℂ) / (M : ℂ) + (m : ℂ) ^ 2 / (M : ℂ) ^ 2) * ζ ^ m := by ring
        _ = (1 - ζ) * (-2 * ζ / (M : ℂ)) := hcomb_cube
    have hvalC : ∑ m ∈ Finset.range M,
          ((1 / 2 : ℂ) - (m : ℂ) / (M : ℂ) + (m : ℂ) ^ 2 / (M : ℂ) ^ 2) * ζ ^ m =
        1 / (2 * (M : ℂ) * (Real.sin θ : ℂ) ^ 2) := by
      have hsq_ne : (1 - ζ) ^ 2 ≠ 0 := pow_ne_zero 2 h1sub_ne
      apply mul_left_cancel₀ hsq_ne
      rw [hcomb_sq, h1sub_sq]
      have hsin_ne : (Real.sin θ : ℂ) ≠ 0 := hsinC0
      field_simp [hMC0, hsin_ne, hζ_ne]
      ring
    have heig := fourierEigenvalueC_eq_real (η := discrepancyEta)
      (fun s _ ↦ by simp [discrepancyEta_apply]; ring) hM (fun _ : Fin 1 ↦ fk)
    simp only [fourierEigenvalueC_def, fourierEigenvalue_def, Fin.prod_univ_one] at heig
    have hre : ((∑ m : Fin M,
          discrepancyEta ((m : ℝ) / (M : ℝ)) *
            Real.cos (2 * Real.pi * (fk : ℝ) * (m : ℝ) / (M : ℝ)) : ℝ) : ℂ) =
        1 / (2 * (M : ℂ) * (Real.sin θ : ℂ) ^ 2) := by
      rw [← heig, Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
        (discrepancyEta ((m : ℝ) / (M : ℝ)) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (fk : ℝ) * (m : ℝ) / (M : ℝ))), ← hvalC]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [discrepancyEta_apply, ← hζ_pow m]
      push_cast; ring
    have hreal : ∑ m : Fin M,
          discrepancyEta ((m : ℝ) / (M : ℝ)) *
            Real.cos (2 * Real.pi * (fk : ℝ) * (m : ℝ) / (M : ℝ)) =
        1 / (2 * (M : ℝ) * Real.sin θ ^ 2) :=
      Complex.ofReal_injective (by simpa [θ] using hre)
    rw [hreal]
    dsimp only [θ]
    field_simp [hM0, hsin_pos.ne']

/-- Exact evaluation of the scaled $d$-dimensional Fourier eigenvalue of `discrepancyEta`:
$M^{-d} \lambda_{\mathbf{f}} = \mu_{\mathbf{f}}$. -/
theorem zpow_neg_mul_fourierEigenvalue_discrepancyEta {d M : ℕ} (hM : 1 ≤ M)
    (f : Fin d → Fin M) :
    (M : ℝ) ^ (-(d : ℤ)) * fourierEigenvalue discrepancyEta f =
      discrepancyFourierWeight f := by
  have hprod : (M : ℝ) ^ (-(d : ℤ)) = ∏ _ : Fin d, (M : ℝ)⁻¹ := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [discrepancyFourierWeight_def, fourierEigenvalue_def, hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ sum_discrepancyEta_mul_cos_eq hM (f k)

/-- Discrete Fourier spectral formula for the squared weighted $L_2$ periodic discrepancy on the
$d$-dimensional discretized torus $G$:
$$L_2^{\mathrm{per}}(G, w)^2 = -\frac{1}{3^d}\left(\sum_{\mathbf{x} \in G} w(\mathbf{x})\right)^2 +
\sum_{\mathbf{f}} \mu_{\mathbf{f}}
\left|\sum_{\mathbf{x} \in G} w(\mathbf{x}) \exp(2\pi i \mathbf{f} \cdot \mathbf{x})\right|^2.$$ -/
theorem weightedL2PeriodicDiscrepancySq_discretizedTorus_eq_fourier {d M : ℕ} (hM : 1 ≤ M)
    (w : (Fin d → ℝ) → ℝ) :
    weightedL2PeriodicDiscrepancySq (discretizedTorus d M) w =
      -(1 / (3 : ℝ) ^ d) * (∑ x ∈ discretizedTorus d M, w x) ^ 2 +
        ∑ f : Fin d → Fin M, discrepancyFourierWeight f *
          ‖∑ x ∈ discretizedTorus d M, (w x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℝ) * x k)‖ ^ 2 := by
  have heq : discrepancyEtp = canonicalEtp discrepancyEta :=
    funext fun s ↦ funext fun t ↦ discrepancyEtp_eq_canonical s t
  rw [weightedL2PeriodicDiscrepancySq_discretizedTorus_eq hM w, heq,
    periodicEnergy_canonicalEtp_eq_fourier
      (fun s _ ↦ by simp [discrepancyEta_apply]; ring) hM w,
    Finset.mul_sum]
  have hsum :
      ∑ f : Fin d → Fin M, (M : ℝ) ^ (-(d : ℤ)) * (fourierEigenvalue discrepancyEta f *
          ‖∑ x ∈ discretizedTorus d M, (w x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℝ) * x k)‖ ^ 2) =
        ∑ f : Fin d → Fin M, discrepancyFourierWeight f *
          ‖∑ x ∈ discretizedTorus d M, (w x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℝ) * x k)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← mul_assoc, zpow_neg_mul_fourierEigenvalue_discrepancyEta hM f]
  rw [hsum]
  ring

/-! ### 2. Cosine Interpolation and Permutation-Set Specializations -/

/-- Inverse discrete Fourier cosine interpolation of $\frac{1}{2} - \frac{m}{M} + \frac{m^2}{M^2}$
at grid points $m \in \mathrm{Fin}\,M$:
$$\frac{1}{2} - \frac{m}{M} + \frac{m^2}{M^2} = \frac{1}{3} + \frac{1}{6 M^2} +
\frac{1}{2 M^2} \sum_{n \neq 0} \frac{\cos(2\pi m n / M)}{\sin^2(\pi n / M)}.$$ -/
theorem discrepancyEta_div_eq_cos_sum {M : ℕ} (hM : 1 ≤ M) (m : Fin M) :
    1 / 2 - (m : ℝ) / (M : ℝ) + (m : ℝ) ^ 2 / (M : ℝ) ^ 2 =
      1 / 3 + 1 / (6 * (M : ℝ) ^ 2) +
        1 / (2 * (M : ℝ) ^ 2) *
          ∑ n ∈ Finset.univ.filter (fun n : Fin M ↦ (n : ℕ) ≠ 0),
            Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ)) /
              Real.sin (Real.pi * (n : ℝ) / (M : ℝ)) ^ 2 := by
  classical
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  let zeroPt : Fin 1 → Fin M := fun _ ↦ ⟨0, hM⟩
  let mPt : Fin 1 → Fin M := fun _ ↦ m
  let w' : (Fin 1 → ℝ) → ℝ := fun x ↦
    (if x = torusPoint M zeroPt then (1 : ℝ) else 0) +
      (if x = torusPoint M mPt then (1 : ℝ) else 0)
  have hsum_single {α : Type} [AddCommMonoid α] (a : Fin 1 → Fin M) (g : (Fin 1 → ℝ) → α) :
      ∑ x ∈ discretizedTorus 1 M, (if x = torusPoint M a then g x else 0) =
        g (torusPoint M a) := by
    rw [sum_discretizedTorus hM, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      have hne : torusPoint M b ≠ torusPoint M a := fun h ↦ hb (torusPoint_injective hM h)
      simp [hne]
    · exact fun h ↦ (h (Finset.mem_univ a)).elim
  have hper : periodicEnergy (canonicalEtp discrepancyEta) 1 M w' =
      1 + 2 * (1 / 2 - (m : ℝ) / (M : ℝ) + (m : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
    rw [periodicEnergy_def]
    have hinner (x : Fin 1 → ℝ) :
        ∑ y ∈ discretizedTorus 1 M, w' x * w' y * etpVec (canonicalEtp discrepancyEta) x y =
          w' x * (etpVec (canonicalEtp discrepancyEta) x (torusPoint M zeroPt) +
            etpVec (canonicalEtp discrepancyEta) x (torusPoint M mPt)) := by
      have hsplit (y : Fin 1 → ℝ) :
          w' x * w' y * etpVec (canonicalEtp discrepancyEta) x y =
            (if y = torusPoint M zeroPt then
              w' x * etpVec (canonicalEtp discrepancyEta) x y else 0) +
            (if y = torusPoint M mPt then
              w' x * etpVec (canonicalEtp discrepancyEta) x y else 0) := by
        dsimp only [w']; split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, hsum_single zeroPt, hsum_single mPt, ← mul_add]
    simp_rw [hinner]
    have hout (x : Fin 1 → ℝ) :
        w' x * (etpVec (canonicalEtp discrepancyEta) x (torusPoint M zeroPt) +
            etpVec (canonicalEtp discrepancyEta) x (torusPoint M mPt)) =
          (if x = torusPoint M zeroPt then
            etpVec (canonicalEtp discrepancyEta) x (torusPoint M zeroPt) +
              etpVec (canonicalEtp discrepancyEta) x (torusPoint M mPt) else 0) +
          (if x = torusPoint M mPt then
            etpVec (canonicalEtp discrepancyEta) x (torusPoint M zeroPt) +
              etpVec (canonicalEtp discrepancyEta) x (torusPoint M mPt) else 0) := by
      dsimp only [w']; split_ifs <;> ring
    simp_rw [hout]
    rw [Finset.sum_add_distrib, hsum_single zeroPt, hsum_single mPt]
    simp only [etpVec_apply, Fin.prod_univ_one, canonicalEtp_apply, torusPoint_apply,
      torusCoord_apply, zeroPt, mPt, sub_self, abs_zero, discrepancyEta_apply]
    have hm_nonneg : 0 ≤ (m : ℝ) / (M : ℝ) := by positivity
    simp_rw [show ((0 : ℕ) : ℝ) / (M : ℝ) = 0 by simp, zero_sub, sub_zero, abs_neg,
      abs_of_nonneg hm_nonneg]
    ring
  have hdft (f : Fin 1 → Fin M) :
      ‖∑ x ∈ discretizedTorus 1 M, (w' x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 1, (f k : ℝ) * x k)‖ ^ 2 =
        2 + 2 * Real.cos (2 * Real.pi * (m : ℝ) * (f 0 : ℝ) / (M : ℝ)) := by
    have hsplit_c (x : Fin 1 → ℝ) :
        (w' x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 1, (f k : ℝ) * x k) =
          (if x = torusPoint M zeroPt then
            Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 1, (f k : ℝ) * x k) else 0) +
          (if x = torusPoint M mPt then
            Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 1, (f k : ℝ) * x k) else 0) := by
      dsimp only [w']
      split_ifs <;> push_cast <;> ring
    simp_rw [hsplit_c]
    rw [Finset.sum_add_distrib, hsum_single zeroPt, hsum_single mPt]
    simp only [Fin.sum_univ_one, torusPoint_apply, torusCoord_apply, zeroPt, mPt]
    have h0 : Complex.exp (2 * Real.pi * Complex.I *
        (((f 0 : ℝ) * (((0 : ℕ) : ℝ) / (M : ℝ)) : ℝ) : ℂ)) = 1 := by simp
    rw [h0]
    let θ : ℝ := 2 * Real.pi * (m : ℝ) * (f 0 : ℝ) / (M : ℝ)
    have hexp : Complex.exp (2 * Real.pi * Complex.I *
        (((f 0 : ℝ) * ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ)) =
        (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [show 2 * Real.pi * Complex.I * (((f 0 : ℝ) * ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) =
        (θ : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring, Complex.exp_ofReal_mul_I]
    rw [hexp, show (1 : ℂ) + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) =
      ((1 + Real.cos θ : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I by push_cast; ring,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    linear_combination Real.cos_sq_add_sin_sq θ
  have hfour := periodicEnergy_canonicalEtp_eq_fourier (η := discrepancyEta)
    (fun s _ ↦ by simp [discrepancyEta_apply]; ring) (d := 1) hM w'
  rw [hper, Finset.mul_sum] at hfour
  have hfour' : 1 + 2 * (1 / 2 - (m : ℝ) / (M : ℝ) + (m : ℝ) ^ 2 / (M : ℝ) ^ 2) =
      ∑ n : Fin M, discrepancyFourierWeight1D M n *
        (2 + 2 * Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ))) := by
    rw [hfour]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin M)) _ _ fun f ↦ ?_
    rw [← mul_assoc, zpow_neg_mul_fourierEigenvalue_discrepancyEta hM f,
      discrepancyFourierWeight_apply, Fin.prod_univ_one, hdft f]
    rfl
  have hsum_wt : ∑ n : Fin M, discrepancyFourierWeight1D M n = 1 / 2 := by
    let δ0 : (Fin 1 → ℝ) → ℝ := fun x ↦ if x = torusPoint M zeroPt then (1 : ℝ) else 0
    have h1 := periodicEnergy_canonicalEtp_eq_fourier (η := discrepancyEta)
      (fun s _ ↦ by simp [discrepancyEta_apply]; ring) (d := 1) hM δ0
    have hp0 : periodicEnergy (canonicalEtp discrepancyEta) 1 M δ0 = 1 / 2 := by
      rw [periodicEnergy_def]
      simp_rw [show ∀ x : Fin 1 → ℝ,
        ∑ y ∈ discretizedTorus 1 M, δ0 x * δ0 y * etpVec (canonicalEtp discrepancyEta) x y =
          if x = torusPoint M zeroPt then
            etpVec (canonicalEtp discrepancyEta) x (torusPoint M zeroPt) else 0 from fun x ↦ by
        have hy (y : Fin 1 → ℝ) :
            δ0 x * δ0 y * etpVec (canonicalEtp discrepancyEta) x y =
              if y = torusPoint M zeroPt then
                δ0 x * etpVec (canonicalEtp discrepancyEta) x y else 0 := by
          dsimp only [δ0]; split_ifs <;> ring
        simp_rw [hy]; rw [hsum_single zeroPt]; dsimp only [δ0]; split_ifs <;> ring]
      rw [hsum_single zeroPt]
      simp [etpVec_apply, canonicalEtp_apply, discrepancyEta_apply]
    have hd0 (f : Fin 1 → Fin M) :
        ‖∑ x ∈ discretizedTorus 1 M, (δ0 x : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 1, (f k : ℝ) * x k)‖ ^ 2 = 1 := by
      have hc (x : Fin 1 → ℝ) :
          (δ0 x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 1, (f k : ℝ) * x k) =
            if x = torusPoint M zeroPt then
              Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 1, (f k : ℝ) * x k) else 0 := by
        dsimp only [δ0]; split_ifs <;> simp
      simp_rw [hc]; rw [hsum_single zeroPt]
      simp [torusPoint_apply, torusCoord_apply, zeroPt]
    rw [hp0, Finset.mul_sum] at h1
    symm
    rw [h1]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin M)) _ _ fun f ↦ ?_
    rw [← mul_assoc, zpow_neg_mul_fourierEigenvalue_discrepancyEta hM f,
      discrepancyFourierWeight_apply, Fin.prod_univ_one, hd0 f, mul_one]
    rfl
  have hsplit_sum :
      ∑ n : Fin M, discrepancyFourierWeight1D M n *
          Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ)) =
        (1 / 3 + 1 / (6 * (M : ℝ) ^ 2)) +
          1 / (2 * (M : ℝ) ^ 2) *
            ∑ n ∈ Finset.univ.filter (fun n : Fin M ↦ (n : ℕ) ≠ 0),
              Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ)) /
                Real.sin (Real.pi * (n : ℝ) / (M : ℝ)) ^ 2 := by
    let n0 : Fin M := ⟨0, hM⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n0)]
    have hn0 : discrepancyFourierWeight1D M n0 *
        Real.cos (2 * Real.pi * (m : ℝ) * (n0 : ℝ) / (M : ℝ)) =
        1 / 3 + 1 / (6 * (M : ℝ) ^ 2) := by
      have hv : (n0 : ℕ) = 0 := rfl
      rw [discrepancyFourierWeight1D_of_val_eq_zero hv]
      simp [n0]
    have herase : (Finset.univ : Finset (Fin M)).erase n0 =
        Finset.univ.filter (fun n : Fin M ↦ (n : ℕ) ≠ 0) := by
      ext n
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
      exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩
    rw [hn0, herase, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hne : (n : ℕ) ≠ 0 := (Finset.mem_filter.mp hn).2
    rw [discrepancyFourierWeight1D_of_ne_zero hne]
    ring
  have hexp_sum :
      ∑ n : Fin M, discrepancyFourierWeight1D M n *
          (2 + 2 * Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ))) =
        2 * (∑ n : Fin M, discrepancyFourierWeight1D M n) +
          2 * ∑ n : Fin M, discrepancyFourierWeight1D M n *
            Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ)) := by
    have hterm (n : Fin M) :
        discrepancyFourierWeight1D M n *
            (2 + 2 * Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ))) =
          2 * discrepancyFourierWeight1D M n +
            2 * (discrepancyFourierWeight1D M n *
              Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ))) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp_sum, hsum_wt, hsplit_sum] at hfour'
  linarith

/-- `Finset.Ico 1 M` formulation of the cosine interpolation identity matching
$\sum_{n=1}^{M-1} \frac{\cos(2\pi m n / M)}{\sin^2(\pi n / M)}$ directly for $0 \le m < M$. -/
theorem discrepancyEta_div_eq_cos_sum_Ico {M m : ℕ} (hm : m < M) :
    1 / 2 - (m : ℝ) / (M : ℝ) + (m : ℝ) ^ 2 / (M : ℝ) ^ 2 =
      1 / 3 + 1 / (6 * (M : ℝ) ^ 2) +
        1 / (2 * (M : ℝ) ^ 2) *
          ∑ n ∈ Finset.Ico 1 M,
            Real.cos (2 * Real.pi * (m : ℝ) * (n : ℝ) / (M : ℝ)) /
              Real.sin (Real.pi * (n : ℝ) / (M : ℝ)) ^ 2 := by
  have hM : 1 ≤ M := by omega
  rw [discrepancyEta_div_eq_cos_sum hM ⟨m, hm⟩]
  congr 2
  refine Finset.sum_bij (fun (n : Fin M) _ ↦ (n : ℕ)) ?_ ?_ ?_ ?_
  · intro n hn
    have hne : (n : ℕ) ≠ 0 := (Finset.mem_filter.mp hn).2
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne, n.isLt⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, hkM⟩
    exact ⟨⟨k, hkM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, rfl⟩
  · intro n _; rfl

private noncomputable def permSetIndicator {M : ℕ} (sigma : Equiv.Perm (Fin M)) :
    (Fin 2 → ℝ) → ℝ := by
  classical exact Set.indicator (weakLHPointSet (permSetFinset sigma) : Set (Fin 2 → ℝ)) 1

private lemma permSetIndicator_eq_indicator {M : ℕ} (sigma : Equiv.Perm (Fin M)) (z : Fin 2 → ℝ)
    [Decidable (z ∈ (weakLHPointSet (permSetFinset sigma) : Set (Fin 2 → ℝ)))] :
    permSetIndicator sigma z =
      if z ∈ (weakLHPointSet (permSetFinset sigma) : Set (Fin 2 → ℝ)) then 1 else 0 := by
  unfold permSetIndicator
  by_cases hz : z ∈ (weakLHPointSet (permSetFinset sigma) : Set (Fin 2 → ℝ)) <;> simp [hz]

@[simp] private lemma permSetIndicator_of_mem {M : ℕ} (sigma : Equiv.Perm (Fin M))
    {x : Fin 2 → ℝ} (hx : x ∈ weakLHPointSet (permSetFinset sigma)) :
    permSetIndicator sigma x = 1 := by
  classical simp [permSetIndicator_eq_indicator, hx]

@[simp] private lemma permSetIndicator_of_notMem {M : ℕ} (sigma : Equiv.Perm (Fin M))
    {x : Fin 2 → ℝ} (hx : x ∉ weakLHPointSet (permSetFinset sigma)) :
    permSetIndicator sigma x = 0 := by
  classical simp [permSetIndicator_eq_indicator, hx]

private lemma sum_indicator_permSet_exp {M : ℕ} (hM : 1 ≤ M) (sigma : Equiv.Perm (Fin M))
    (f : Fin 2 → Fin M) :
    ∑ x ∈ discretizedTorus 2 M,
        (permSetIndicator sigma x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 2, (f k : ℝ) * x k) =
      ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
        ((f 0 : ℂ) * (m : ℂ) + (f 1 : ℂ) * (sigma m : ℂ))) := by
  classical
  have hsub := weakLHPointSet_subset_discretizedTorus (permSetFinset sigma)
  rw [← Finset.sum_subset hsub (fun x _ hx ↦ by simp [hx])]
  have h1 : ∀ x ∈ weakLHPointSet (permSetFinset sigma),
      (permSetIndicator sigma x : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 2, (f k : ℝ) * x k) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin 2, (f k : ℝ) * x k) := by
    intro x hx; simp [hx]
  rw [Finset.sum_congr rfl h1, weakLHPointSet_permSetFinset,
    Finset.sum_image (fun a _ b _ h ↦ permSetPoints_injective sigma h)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  simp only [permSetPoints_apply, Fin.sum_univ_two, torusPoint_apply, torusCoord_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hMC0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hMC0]

private lemma sum_fin_exp_two_pi_I_eq_zero {M : ℕ} (hM : 1 ≤ M) {fk : Fin M}
    (hfk : (fk : ℕ) ≠ 0) :
    ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) * ((fk : ℂ) * (m : ℂ))) = 0 := by
  have hMC0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let θ : ℝ := Real.pi * (fk : ℝ) / (M : ℝ)
  let ζ : ℂ := Complex.exp (2 * (θ : ℂ) * Complex.I)
  have hpow (m : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) * ((fk : ℂ) * (m : ℂ))) = ζ ^ m := by
    dsimp only [ζ, θ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hζM : ζ ^ M = 1 := by
    rw [← hpow M, show 2 * Real.pi * Complex.I / (M : ℂ) * ((fk : ℂ) * (M : ℂ)) =
      (fk : ℂ) * (2 * Real.pi * Complex.I) by field_simp]
    exact Complex.exp_nat_mul_two_pi_mul_I fk.1
  have hsinC0 : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_pi_mul_fin_div_pos hM hfk).ne'
  have h1sub_ne : 1 - ζ ≠ 0 := by
    intro h0
    have hsq : (1 - ζ) ^ 2 = 0 := by rw [h0]; ring
    rw [one_sub_exp_two_mul_I_sq θ] at hsq
    exact absurd hsq (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsinC0))
      (Complex.exp_ne_zero _))
  rw [Fin.sum_univ_eq_sum_range (fun m : ℕ ↦
    Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) * ((fk : ℂ) * (m : ℂ))))]
  simp_rw [hpow]
  have hg := geom_sum_mul ζ M
  rw [hζM, sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (fun h ↦ h1sub_ne (by linear_combination -h))

/-- Vanishing of the permutation exponential sum along horizontal nonzero axis frequencies
$(f_1, 0)$ with $f_1 \neq 0$. -/
theorem sum_permSet_exp_fst_eq_zero {M : ℕ} (hM : 1 ≤ M) (sigma : Equiv.Perm (Fin M))
    {f₁ : Fin M} (hf₁ : (f₁ : ℕ) ≠ 0) :
    ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
      ((f₁ : ℂ) * (m : ℂ) + ((0 : ℕ) : ℂ) * (sigma m : ℂ))) = 0 := by
  simpa using sum_fin_exp_two_pi_I_eq_zero hM hf₁

/-- Vanishing of the permutation exponential sum along vertical nonzero axis frequencies
$(0, f_2)$ with $f_2 \neq 0$. -/
theorem sum_permSet_exp_snd_eq_zero {M : ℕ} (hM : 1 ≤ M) (sigma : Equiv.Perm (Fin M))
    {f₂ : Fin M} (hf₂ : (f₂ : ℕ) ≠ 0) :
    ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
      (((0 : ℕ) : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ))) = 0 := by
  have h1 : ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
        (((0 : ℕ) : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ))) =
      ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
        ((f₂ : ℂ) * (sigma m : ℂ))) := by
    simp
  rw [h1]
  exact (Equiv.sum_comp sigma (fun k : Fin M ↦
    Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) * ((f₂ : ℂ) * (k : ℂ))))).trans
      (sum_fin_exp_two_pi_I_eq_zero hM hf₂)

/-- Exact discrete Fourier representation of the canonical periodic $\mathcal{T}$-energy of a
permutation set $X(\sigma)$:
$$E_{\mathcal{T}}^{\mathrm{per}}(\sigma) = T^2 + \frac{1}{M^2} \sum_{f_1, f_2 = 1}^{M-1}
\lambda_{\mathbf{f}} \left|\sum_{m=0}^{M-1}
\exp\Bigl(\frac{2\pi i}{M} [f_1 m + f_2 \sigma(m)]\Bigr)\right|^2.$$ -/
theorem periodicEnergy_permSet_eq {η : ℝ → ℝ}
    (hη : ∀ s ∈ Set.Ioo (0 : ℝ) 1, η s = η (1 - s)) {M : ℕ} (hM : 1 ≤ M)
    (sigma : Equiv.Perm (Fin M)) :
    periodicEnergy (canonicalEtp η) 2 M
        (by classical exact (weakLHPointSet (permSetFinset sigma) : Set (Fin 2 → ℝ)).indicator 1) =
      energyRowSum (canonicalEtp η) M ^ 2 +
        1 / (M : ℝ) ^ 2 *
          ∑ f₁ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
            ∑ f₂ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
              fourierEigenvalue η ![f₁, f₂] *
                ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
                  ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 := by
  classical
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  change periodicEnergy (canonicalEtp η) 2 M (permSetIndicator sigma) = _
  rw [periodicEnergy_canonicalEtp_eq_fourier hη hM]
  simp_rw [sum_indicator_permSet_exp hM sigma]
  let z0 : Fin M := ⟨0, hM⟩
  have hpair :
      ∑ f : Fin 2 → Fin M, fourierEigenvalue η f *
          ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
            ((f 0 : ℂ) * (m : ℂ) + (f 1 : ℂ) * (sigma m : ℂ)))‖ ^ 2 =
        ∑ f₁ : Fin M, ∑ f₂ : Fin M, fourierEigenvalue η ![f₁, f₂] *
          ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
            ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 := by
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin M)) _ _ fun f ↦ ?_
    have hf : ![f 0, f 1] = f := by
      ext i
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> rfl
    simp [finTwoArrowEquiv_apply, hf]
  rw [hpair]
  have herase : (Finset.univ : Finset (Fin M)).erase z0 =
      Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0) := by
    ext f
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    exact ⟨fun h h0 ↦ h (Fin.ext h0), fun h h0 ↦ h (congrArg Fin.val h0)⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), herase]
  have hrow0 :
      ∑ f₂ : Fin M, fourierEigenvalue η ![z0, f₂] *
          ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
            ((z0 : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 =
        energyRowSum (canonicalEtp η) M ^ 2 * (M : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), herase]
    have hrest :
        ∑ f₂ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
          fourierEigenvalue η ![z0, f₂] *
            ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
              ((z0 : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun f₂ hf₂ ↦ ?_
      have hne : (f₂ : ℕ) ≠ 0 := (Finset.mem_filter.mp hf₂).2
      have h0sum : ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
          ((z0 : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ))) = 0 := by
        simpa [z0] using sum_permSet_exp_snd_eq_zero hM sigma hne
      rw [h0sum, norm_zero, sq, mul_zero, mul_zero]
    rw [hrest, add_zero]
    have heig0 : fourierEigenvalue η ![z0, z0] = energyRowSum (canonicalEtp η) M ^ 2 := by
      rw [fourierEigenvalue_def, Fin.prod_univ_two]
      have h1d : ∑ m : Fin M, η ((m : ℝ) / (M : ℝ)) *
          Real.cos (2 * Real.pi * (z0 : ℝ) * (m : ℝ) / (M : ℝ)) =
          energyRowSum (canonicalEtp η) M := by
        rw [energyRowSum_def]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hm0 : 0 ≤ (m : ℝ) / (M : ℝ) := by positivity
        simp [z0, canonicalEtp_apply, abs_of_nonneg hm0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h1d]; ring
    have hnorm0 : ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
        ((z0 : ℂ) * (m : ℂ) + (z0 : ℂ) * (sigma m : ℂ)))‖ ^ 2 = (M : ℝ) ^ 2 := by
      simp [z0]
    rw [heig0, hnorm0]
  have hrows_ne :
      ∑ f₁ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
          ∑ f₂ : Fin M, fourierEigenvalue η ![f₁, f₂] *
            ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
              ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 =
        ∑ f₁ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
          ∑ f₂ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
            fourierEigenvalue η ![f₁, f₂] *
              ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
                ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 := by
    refine Finset.sum_congr rfl fun f₁ hf₁ ↦ ?_
    have hf₁_ne : (f₁ : ℕ) ≠ 0 := (Finset.mem_filter.mp hf₁).2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), herase]
    have hz0_sum : ∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
        ((f₁ : ℂ) * (m : ℂ) + (z0 : ℂ) * (sigma m : ℂ))) = 0 := by
      simpa [z0] using sum_permSet_exp_fst_eq_zero hM sigma hf₁_ne
    rw [hz0_sum, norm_zero, sq, mul_zero, mul_zero, zero_add]
  rw [hrow0, hrows_ne, zpow_neg, zpow_natCast]
  field_simp [hM0]

/-- Statement-discrepancy check for the $\mathbf{f} = (0, 0)$ constant term in the permutation
periodic energy formula: whenever $M \ge 2$ and $T(M) \neq 0$, replacing $T^2$ by $T^2 / M^2$
yields a strict inequality for every permutation $\sigma \in S_M$. -/
theorem periodicEnergy_permSet_ne_div_sq {η : ℝ → ℝ}
    (hη : ∀ s ∈ Set.Ioo (0 : ℝ) 1, η s = η (1 - s)) {M : ℕ} (hM : 2 ≤ M)
    (hT : energyRowSum (canonicalEtp η) M ≠ 0) (sigma : Equiv.Perm (Fin M)) :
    periodicEnergy (canonicalEtp η) 2 M
        (by classical exact (weakLHPointSet (permSetFinset sigma) : Set (Fin 2 → ℝ)).indicator 1) ≠
      energyRowSum (canonicalEtp η) M ^ 2 / (M : ℝ) ^ 2 +
        1 / (M : ℝ) ^ 2 *
          ∑ f₁ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
            ∑ f₂ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
              fourierEigenvalue η ![f₁, f₂] *
                ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
                  ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 := by
  have hM1 : 1 ≤ M := by omega
  rw [periodicEnergy_permSet_eq hη hM1 sigma]
  intro heq
  have hsub : energyRowSum (canonicalEtp η) M ^ 2 =
      energyRowSum (canonicalEtp η) M ^ 2 / (M : ℝ) ^ 2 := by linarith
  have hT2_pos : 0 < energyRowSum (canonicalEtp η) M ^ 2 := sq_pos_of_ne_zero hT
  have hM2_gt : (1 : ℝ) < (M : ℝ) ^ 2 := by
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have hmul : energyRowSum (canonicalEtp η) M ^ 2 * (M : ℝ) ^ 2 =
      energyRowSum (canonicalEtp η) M ^ 2 := by
    field_simp [hM2_pos.ne'] at hsub
    linarith
  nlinarith

/-- Specialization of `periodicEnergy_permSet_ne_div_sq` to the canonical discrepancy profile
`discrepancyEta` for all $M \ge 2$ and $\sigma \in S_M$. -/
theorem periodicEnergy_discrepancyEta_permSet_ne_div_sq {M : ℕ} (hM : 2 ≤ M)
    (sigma : Equiv.Perm (Fin M)) :
    periodicEnergy (canonicalEtp discrepancyEta) 2 M
        (by classical exact (weakLHPointSet (permSetFinset sigma) : Set (Fin 2 → ℝ)).indicator 1) ≠
      energyRowSum (canonicalEtp discrepancyEta) M ^ 2 / (M : ℝ) ^ 2 +
        1 / (M : ℝ) ^ 2 *
          ∑ f₁ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
            ∑ f₂ ∈ Finset.univ.filter (fun f : Fin M ↦ (f : ℕ) ≠ 0),
              fourierEigenvalue discrepancyEta ![f₁, f₂] *
                ‖∑ m : Fin M, Complex.exp (2 * Real.pi * Complex.I / (M : ℂ) *
                  ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 := by
  have hM1 : 1 ≤ M := by omega
  have heq : canonicalEtp discrepancyEta = discrepancyEtp :=
    funext fun s ↦ funext fun t ↦ (discrepancyEtp_eq_canonical s t).symm
  have hT : energyRowSum (canonicalEtp discrepancyEta) M ≠ 0 := by
    rw [heq, energyRowSum_discrepancyEtp hM1]
    positivity
  exact periodicEnergy_permSet_ne_div_sq
    (fun s _ ↦ by simp [discrepancyEta_apply]; ring) hM hT sigma

/-- Concrete witness at $M = 2$, $\sigma = \mathrm{id}$, and $\eta = \mathrm{discrepancyEta}$
showing that the permutation periodic energy does not equal the expression with leading term
$T^2 / M^2$. -/
theorem periodicEnergy_discrepancyEta_permSet_refl_two_ne_div_sq :
    periodicEnergy (canonicalEtp discrepancyEta) 2 2
        (by
          classical
          exact (weakLHPointSet (permSetFinset (Equiv.refl (Fin 2))) :
            Set (Fin 2 → ℝ)).indicator 1) ≠
      energyRowSum (canonicalEtp discrepancyEta) 2 ^ 2 / (2 : ℝ) ^ 2 +
        1 / (2 : ℝ) ^ 2 *
          ∑ f₁ ∈ Finset.univ.filter (fun f : Fin 2 ↦ (f : ℕ) ≠ 0),
            ∑ f₂ ∈ Finset.univ.filter (fun f : Fin 2 ↦ (f : ℕ) ≠ 0),
              fourierEigenvalue discrepancyEta ![f₁, f₂] *
                ‖∑ m : Fin 2, Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) *
                  ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (Equiv.refl (Fin 2) m : ℂ)))‖ ^ 2 :=
  periodicEnergy_discrepancyEta_permSet_ne_div_sq (by decide) (Equiv.refl (Fin 2))

/-- Discrete Fourier formula for the squared periodic $L_2$-discrepancy of any permutation set
$P_\sigma$ ($N \ge 1$, $\sigma \in S_N$):
$$L_2^{\mathrm{per}}(P_\sigma)^2 = \frac{1}{9} + \frac{1}{36 N^2} + \frac{1}{4 N^4}
\sum_{f_1, f_2 = 1}^{N-1} \frac{1}{\sin^2(\pi f_1 / N) \sin^2(\pi f_2 / N)}
\left|\sum_{m=0}^{N-1} \exp\Bigl(\frac{2\pi i}{N}[f_1 m + f_2 \sigma(m)]\Bigr)\right|^2.$$ -/
theorem l2PeriodicDiscrepancySq_permSet_eq_fourier {N : ℕ} (hN : 1 ≤ N)
    (sigma : Equiv.Perm (Fin N)) :
    l2PeriodicDiscrepancySq (permSetPoints sigma) =
      1 / 9 + 1 / (36 * (N : ℝ) ^ 2) +
        1 / (4 * (N : ℝ) ^ 4) *
          ∑ f₁ ∈ Finset.univ.filter (fun f : Fin N ↦ (f : ℕ) ≠ 0),
            ∑ f₂ ∈ Finset.univ.filter (fun f : Fin N ↦ (f : ℕ) ≠ 0),
              1 / (Real.sin (Real.pi * (f₁ : ℝ) / (N : ℝ)) ^ 2 *
                Real.sin (Real.pi * (f₂ : ℝ) / (N : ℝ)) ^ 2) *
                ‖∑ m : Fin N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ) *
                  ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 := by
  classical
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hXG := weakLHPointSet_subset_discretizedTorus (permSetFinset sigma)
  rw [l2PeriodicDiscrepancySq_eq_weakLH (permSetPoints_injective sigma)
    (weakLHPointSet_permSetFinset sigma).symm hXG]
  change weightedL2PeriodicDiscrepancySq (discretizedTorus 2 N) (permSetIndicator sigma) = _
  rw [weightedL2PeriodicDiscrepancySq_discretizedTorus_eq hN]
  have hsum_w :
      ∑ x ∈ discretizedTorus 2 N, permSetIndicator sigma x = (N : ℝ) := by
    rw [← Finset.sum_subset hXG (fun x _ hx ↦ permSetIndicator_of_notMem sigma hx)]
    have h1 : ∀ x ∈ weakLHPointSet (permSetFinset sigma),
        permSetIndicator sigma x = 1 := fun x hx ↦ permSetIndicator_of_mem sigma hx
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_weakLHPointSet hN,
      (isWeakLatinHypercube_permSetFinset sigma).card_eq (by decide : 1 ≤ 2)]
    simp
  have heq : discrepancyEtp = canonicalEtp discrepancyEta :=
    funext fun s ↦ funext fun t ↦ discrepancyEtp_eq_canonical s t
  rw [hsum_w, heq]
  have hp := periodicEnergy_permSet_eq (η := discrepancyEta)
    (fun s _ ↦ by simp [discrepancyEta_apply]; ring) hN sigma
  change periodicEnergy (canonicalEtp discrepancyEta) 2 N (permSetIndicator sigma) = _ at hp
  rw [hp, ← heq, energyRowSum_discrepancyEtp hN]
  have hfour_prod :
      1 / (N : ℝ) ^ 2 *
          ∑ f₁ ∈ Finset.univ.filter (fun f : Fin N ↦ (f : ℕ) ≠ 0),
            ∑ f₂ ∈ Finset.univ.filter (fun f : Fin N ↦ (f : ℕ) ≠ 0),
              fourierEigenvalue discrepancyEta ![f₁, f₂] *
                ‖∑ m : Fin N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ) *
                  ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 =
        1 / (4 * (N : ℝ) ^ 4) *
          ∑ f₁ ∈ Finset.univ.filter (fun f : Fin N ↦ (f : ℕ) ≠ 0),
            ∑ f₂ ∈ Finset.univ.filter (fun f : Fin N ↦ (f : ℕ) ≠ 0),
              1 / (Real.sin (Real.pi * (f₁ : ℝ) / (N : ℝ)) ^ 2 *
                Real.sin (Real.pi * (f₂ : ℝ) / (N : ℝ)) ^ 2) *
                ‖∑ m : Fin N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ) *
                  ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₁ hf₁ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f₂ hf₂ ↦ ?_
    have hf₁_ne : (f₁ : ℕ) ≠ 0 := (Finset.mem_filter.mp hf₁).2
    have hf₂_ne : (f₂ : ℕ) ≠ 0 := (Finset.mem_filter.mp hf₂).2
    have heig := zpow_neg_mul_fourierEigenvalue_discrepancyEta (d := 2) hN ![f₁, f₂]
    rw [zpow_neg, zpow_natCast, discrepancyFourierWeight_apply, Fin.prod_univ_two] at heig
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      discrepancyFourierWeight1D_of_ne_zero hf₁_ne,
      discrepancyFourierWeight1D_of_ne_zero hf₂_ne] at heig
    rw [show 1 / (N : ℝ) ^ 2 * (fourierEigenvalue discrepancyEta ![f₁, f₂] *
          ‖∑ m : Fin N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ) *
            ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2) =
        (((N : ℝ) ^ 2)⁻¹ * fourierEigenvalue discrepancyEta ![f₁, f₂]) *
          ‖∑ m : Fin N, Complex.exp (2 * Real.pi * Complex.I / (N : ℂ) *
            ((f₁ : ℂ) * (m : ℂ) + (f₂ : ℂ) * (sigma m : ℂ)))‖ ^ 2 by ring, heig]
    ring
  rw [hfour_prod]
  field_simp [hN0]
  ring

/-! ### 3. Discrepancy Lower Bounds for Weak Latin Hypercubes -/

private lemma add_pow_ge_add_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ d : ℕ, 1 ≤ d → a ^ d + (d : ℝ) * a ^ (d - 1) * b ≤ (a + b) ^ d
  | 0, hd => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := add_pow_ge_add_mul ha hb (k + 1) (by omega)
    have hpow : a ^ (k + 1) ≤ (a + b) ^ (k + 1) := by gcongr; linarith
    have hexp : (a + b) ^ (k + 2) = a * (a + b) ^ (k + 1) + b * (a + b) ^ (k + 1) := by
      rw [pow_succ']; ring
    rw [hexp]
    have h1 : a * (a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a ^ k * b) ≤ a * (a + b) ^ (k + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ ha
      simpa using ih
    have h2 : b * a ^ (k + 1) ≤ b * (a + b) ^ (k + 1) := mul_le_mul_of_nonneg_left hpow hb
    calc a ^ (k + 2) + ((k + 2 : ℕ) : ℝ) * a ^ (k + 1) * b
        = a * (a ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * a ^ k * b) + b * a ^ (k + 1) := by
          push_cast; simp only [pow_succ]; ring
      _ ≤ a * (a + b) ^ (k + 1) + b * (a + b) ^ (k + 1) := add_le_add h1 h2

private lemma sub_one_pow_le_quad {x : ℝ} (hx : 1 ≤ x) :
    ∀ d : ℕ, 2 ≤ d →
      (x - 1) ^ d ≤ x ^ d - (d : ℝ) * x ^ (d - 1) +
        (d : ℝ) * ((d : ℝ) - 1) / 2 * x ^ (d - 2)
  | 0, hd => by omega
  | 1, hd => by omega
  | 2, _ => by simp; linarith
  | k + 3, _ => by
    have ih := sub_one_pow_le_quad hx (k + 2) (by omega)
    have hx1 : 0 ≤ x - 1 := by linarith
    have hx0 : 0 ≤ x := by linarith
    have hmul : (x - 1) ^ (k + 3) ≤
        (x - 1) * (x ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) +
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 * x ^ k) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (by simpa using ih) hx1
    have hdrop : 0 ≤ ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 * x ^ k := by
      have hk1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
      have hk0 : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - 1 := by linarith
      positivity
    have hident :
        (x - 1) * (x ^ (k + 2) - ((k + 2 : ℕ) : ℝ) * x ^ (k + 1) +
            ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 * x ^ k) =
          (x ^ (k + 3) - ((k + 3 : ℕ) : ℝ) * x ^ (k + 2) +
            ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) / 2 * x ^ (k + 1)) -
            ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) / 2 * x ^ k := by
      push_cast; simp only [pow_succ]; ring
    change (x - 1) ^ (k + 3) ≤
      x ^ (k + 3) - ((k + 3 : ℕ) : ℝ) * x ^ (k + 2) +
        ((k + 3 : ℕ) : ℝ) * (((k + 3 : ℕ) : ℝ) - 1) / 2 * x ^ (k + 1)
    linarith

private lemma zero_freq_lower_bound_discretizedTorus {d M : ℕ} (hM : 1 ≤ M)
    (w : (Fin d → ℝ) → ℝ) :
    (-(1 / (3 : ℝ) ^ d) + (1 / 3 + 1 / (6 * (M : ℝ) ^ 2)) ^ d) *
        (∑ x ∈ discretizedTorus d M, w x) ^ 2 ≤
      weightedL2PeriodicDiscrepancySq (discretizedTorus d M) w := by
  rw [weightedL2PeriodicDiscrepancySq_discretizedTorus_eq_fourier hM w]
  let f0 : Fin d → Fin M := fun _ ↦ ⟨0, hM⟩
  have hf0_wt : discrepancyFourierWeight f0 = (1 / 3 + 1 / (6 * (M : ℝ) ^ 2)) ^ d := by
    rw [discrepancyFourierWeight_apply]
    have h1d (k : Fin d) : discrepancyFourierWeight1D M (f0 k) =
        1 / 3 + 1 / (6 * (M : ℝ) ^ 2) :=
      discrepancyFourierWeight1D_of_val_eq_zero (fk := f0 k) rfl
    simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hf0_dft :
      ‖∑ x ∈ discretizedTorus d M, (w x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f0 k : ℝ) * x k)‖ ^ 2 =
        (∑ x ∈ discretizedTorus d M, w x) ^ 2 := by
    have hexp (x : Fin d → ℝ) :
        (w x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f0 k : ℝ) * x k) =
          (w x : ℂ) := by
      simp [f0]
    simp_rw [hexp, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hle : discrepancyFourierWeight f0 *
        ‖∑ x ∈ discretizedTorus d M, (w x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f0 k : ℝ) * x k)‖ ^ 2 ≤
      ∑ f : Fin d → Fin M, discrepancyFourierWeight f *
        ‖∑ x ∈ discretizedTorus d M, (w x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℝ) * x k)‖ ^ 2 := by
    refine Finset.single_le_sum
      (f := fun f : Fin d → Fin M ↦ discrepancyFourierWeight f *
        ‖∑ x ∈ discretizedTorus d M, (w x : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ k : Fin d, (f k : ℝ) * x k)‖ ^ 2)
      (fun f _ ↦ mul_nonneg (discrepancyFourierWeight_pos hM f).le (sq_nonneg _))
      (Finset.mem_univ f0)
  rw [hf0_wt, hf0_dft] at hle
  linarith

private lemma sum_indicator_weakLH_discretizedTorus {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    ∑ x ∈ discretizedTorus d M,
        ((by
          classical
          exact Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) 1 :
            (Fin d → ℝ) → ℝ) x) =
      (M : ℝ) ^ (d - 1) := by
  classical
  have hXG := weakLHPointSet_subset_discretizedTorus H
  rw [← Finset.sum_subset hXG (fun x _ hx ↦ Set.indicator_of_notMem hx _)]
  have h1 : ∀ x ∈ weakLHPointSet H,
      Set.indicator (weakLHPointSet H : Set (Fin d → ℝ)) (1 : (Fin d → ℝ) → ℝ) x = 1 :=
    fun x hx ↦ Set.indicator_of_mem hx _
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_weakLHPointSet hM, hH.card_eq hd, Nat.cast_pow]

/-- Exact zero-frequency Fourier lower bound on $L_2^{\mathrm{per}}(X)^2$ for any weak $M$-Latin
hypercube ($d \ge 2$, $M \ge 1$):
$$L_2^{\mathrm{per}}(X)^2 \ge \frac{(2 M^2 + 1)^d - 2^d M^{2d}}{6^d M^2}.$$ -/
theorem weightedL2PeriodicDiscrepancySq_ge_zero_freq_of_weakLatinHypercube {d M : ℕ}
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    ((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) /
        ((6 : ℝ) ^ d * (M : ℝ) ^ 2) ≤
      weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) := by
  have hd1 : 1 ≤ d := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
  have h6d : (6 : ℝ) ^ d ≠ 0 := by positivity
  have hXG := weakLHPointSet_subset_discretizedTorus H
  rw [weightedL2PeriodicDiscrepancySq_eq_indicator_subset hXG]
  have hz := zero_freq_lower_bound_discretizedTorus hM
    (by classical exact (weakLHPointSet H : Set (Fin d → ℝ)).indicator 1)
  rw [sum_indicator_weakLH_discretizedTorus hd1 hM hH] at hz
  refine le_trans ?_ hz
  have h6 : (6 : ℝ) ^ d = (2 : ℝ) ^ d * (3 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  have hterm : 1 / 3 + 1 / (6 * (M : ℝ) ^ 2) = (2 * (M : ℝ) ^ 2 + 1) / (6 * (M : ℝ) ^ 2) := by
    field_simp [hM0]; ring
  have hpowM : ((M : ℝ) ^ (d - 1)) ^ 2 * (M : ℝ) ^ 2 = (M : ℝ) ^ (2 * d) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hpowM2 : ((M : ℝ) ^ 2) ^ d = (M : ℝ) ^ (2 * d) := by rw [← pow_mul]
  rw [hterm, div_pow, mul_pow, hpowM2]
  apply le_of_eq
  rw [h6]
  field_simp [hM0, h3d]
  rw [← hpowM]
  ring

/-- Squared periodic $L_2$-discrepancy lower bound for any weak $M$-Latin hypercube
($d \ge 2$, $M \ge 1$):
$$L_2^{\mathrm{per}}(X)^2 \ge \frac{d}{2 \cdot 3^d} M^{2d - 4}.$$ -/
theorem weightedL2PeriodicDiscrepancySq_ge_of_weakLatinHypercube {d M : ℕ}
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    (d : ℝ) / (2 * (3 : ℝ) ^ d) * (M : ℝ) ^ (2 * d - 4) ≤
      weightedL2PeriodicDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) := by
  have hd1 : 1 ≤ d := by omega
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hXG := weakLHPointSet_subset_discretizedTorus H
  rw [weightedL2PeriodicDiscrepancySq_eq_indicator_subset hXG]
  have hz := zero_freq_lower_bound_discretizedTorus hM
    (by classical exact (weakLHPointSet H : Set (Fin d → ℝ)).indicator 1)
  rw [sum_indicator_weakLH_discretizedTorus hd1 hM hH] at hz
  refine le_trans ?_ hz
  have hbern := add_pow_ge_add_mul (a := (1 / 3 : ℝ)) (b := 1 / (6 * (M : ℝ) ^ 2))
    (by positivity) (by positivity) d hd1
  have hsub : (d : ℝ) * (1 / 3 : ℝ) ^ (d - 1) * (1 / (6 * (M : ℝ) ^ 2)) ≤
      -(1 / (3 : ℝ) ^ d) + (1 / 3 + 1 / (6 * (M : ℝ) ^ 2)) ^ d := by
    rw [one_div_pow] at hbern
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsub (sq_nonneg ((M : ℝ) ^ (d - 1)))
  refine le_trans ?_ hmul
  apply le_of_eq
  have h3pow : (3 : ℝ) ^ d = 3 * (3 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
  have hMpow : ((M : ℝ) ^ (d - 1)) ^ 2 = (M : ℝ) ^ (2 * d - 4) * (M : ℝ) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [one_div_pow, h3pow, hMpow]
  field_simp [hM0]
  ring

private lemma rpow_card_weakLH {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    ((M : ℝ) ^ (d - 2) : ℝ) =
      ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_ne : (d : ℝ) - 1 ≠ 0 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := by positivity
  rw [card_weakLHPointSet hM, hH.card_eq hd1, Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) (d - 1),
    ← Real.rpow_natCast (M : ℝ) (d - 2), ← Real.rpow_mul hM_nonneg]
  congr 1
  rw [Nat.cast_sub hd1, Nat.cast_sub hd]
  push_cast
  field_simp [hd_ne]

/-- Unsquared periodic $L_2$-discrepancy lower bound for any weak $M$-Latin hypercube in terms of
$N = \#X = M^{d-1}$ ($d \ge 2$, $M \ge 1$):
$$L_2^{\mathrm{per}}(X) \ge \left(\frac{d}{2 \cdot 3^d}\right)^{1/2} N^{\frac{d-2}{d-1}}.$$ -/
theorem weightedL2PeriodicDiscrepancy_ge_of_weakLatinHypercube {d M : ℕ}
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) *
        ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ≤
      weightedL2PeriodicDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) := by
  have hc_nonneg : 0 ≤ (d : ℝ) / (2 * (3 : ℝ) ^ d) := by positivity
  rw [weightedL2PeriodicDiscrepancy_def, ← Real.sqrt_eq_rpow, ← rpow_card_weakLH hd hM hH,
    ← Real.sqrt_sq (pow_nonneg (Nat.cast_nonneg M) (d - 2)), ← Real.sqrt_mul hc_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [show ((M : ℝ) ^ (d - 2)) ^ 2 = (M : ℝ) ^ (2 * d - 4) by
    rw [← pow_mul]; congr 1; omega]
  exact weightedL2PeriodicDiscrepancySq_ge_of_weakLatinHypercube hd hM hH

/-- Unweighted configuration version of the periodic $L_2$-discrepancy lower bound for an
injective configuration `P : Fin N → Fin d → ℝ` enumerating a weak $M$-Latin hypercube. -/
theorem l2PeriodicDiscrepancy_ge_of_weakLatinHypercube {d N M : ℕ} [DecidableEq (Fin d → ℝ)]
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H)
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P)
    (hPX : Finset.univ.image P = weakLHPointSet H) :
    ((d : ℝ) / (2 * (3 : ℝ) ^ d)) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ≤
      l2PeriodicDiscrepancy P := by
  have hcard : (weakLHPointSet H).card = N := by
    rw [← hPX, Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin]
  rw [← weightedL2PeriodicDiscrepancy_image_one hP, hPX, ← hcard]
  exact weightedL2PeriodicDiscrepancy_ge_of_weakLatinHypercube hd hM hH

/-- Exact closed-form rational lower bound on the squared extreme $L_2$-discrepancy of any weak
$M$-Latin hypercube ($d \ge 2$, $M \ge 1$):
$$L_2^{\mathrm{extr}}(X)^2 \ge \frac{M^{2d} - (M^2 - 1)^d}{12^d M^2}.$$ -/
theorem weightedL2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube {d M : ℕ}
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d) / ((12 : ℝ) ^ d * (M : ℝ) ^ 2) ≤
      weightedL2ExtremeDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) := by
  have hdiff := weightedL2Periodic_sub_extreme_of_weakLatinHypercube hd hM hH
  have hper := weightedL2PeriodicDiscrepancySq_ge_zero_freq_of_weakLatinHypercube hd hM hH
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h6d : (6 : ℝ) ^ d ≠ 0 := by positivity
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have h2Le :
      ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) ≤
        (2 : ℝ) ^ d * weightedL2ExtremeDiscrepancySq (weakLHPointSet H) (fun _ ↦ 1) := by
    have halg :
        ((2 * (M : ℝ) ^ 2 + 1) ^ d - (2 : ℝ) ^ d * (M : ℝ) ^ (2 * d)) /
            ((6 : ℝ) ^ d * (M : ℝ) ^ 2) -
          ((2 * (M : ℝ) ^ 2 + 1) ^ d + ((M : ℝ) ^ 2 - 1) ^ d -
            (1 + (2 : ℝ) ^ d) * (M : ℝ) ^ (2 * d)) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) =
        ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d) / ((6 : ℝ) ^ d * (M : ℝ) ^ 2) := by
      ring
    linarith
  have h12 : (12 : ℝ) ^ d = (2 : ℝ) ^ d * (6 : ℝ) ^ d := by rw [← mul_pow]; norm_num
  rw [h12, div_le_iff₀ (by positivity)]
  have h6pos : (0 : ℝ) < (6 : ℝ) ^ d * (M : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ h6pos] at h2Le
  linarith

/-- Unweighted configuration version of the exact rational lower bound on
`l2ExtremeDiscrepancySq`. -/
theorem l2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube {d N M : ℕ}
    [DecidableEq (Fin d → ℝ)] (hd : 2 ≤ d) (hM : 1 ≤ M)
    {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H)
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P)
    (hPX : Finset.univ.image P = weakLHPointSet H) :
    ((M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d) / ((12 : ℝ) ^ d * (M : ℝ) ^ 2) ≤
      l2ExtremeDiscrepancySq P := by
  rw [← weightedL2ExtremeDiscrepancySq_image_one hP, hPX]
  exact weightedL2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube hd hM hH

/-- Explicit asymptotic $o(1)$ relative error profile
$\varepsilon_d(M) = 1 - \sqrt{\max\bigl(0, 1 - \frac{d - 1}{2 M^2}\bigr)}$ in the extreme
$L_2$-discrepancy lower bound for weak $M$-Latin hypercubes. -/
noncomputable def extremeLowerBoundErr (d M : ℕ) : ℝ :=
  1 - Real.sqrt (max 0 (1 - ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2)))

theorem extremeLowerBoundErr_def (d M : ℕ) :
    extremeLowerBoundErr d M =
      1 - Real.sqrt (max 0 (1 - ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2))) :=
  rfl

@[simp, grind =] theorem extremeLowerBoundErr_apply (d M : ℕ) :
    extremeLowerBoundErr d M =
      1 - Real.sqrt (max 0 (1 - ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2))) :=
  rfl

/-- For every fixed dimension $d$, `extremeLowerBoundErr d M → 0` as $M \to \infty$. -/
theorem tendsto_extremeLowerBoundErr_atTop (d : ℕ) :
    Tendsto (extremeLowerBoundErr d) atTop (𝓝 0) := by
  have hcast : Tendsto (fun M : ℕ ↦ (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ) ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (hcast.atTop_mul_atTop₀ hcast |>.congr fun M ↦
      (sq (M : ℝ)).symm)
  have hdiv : Tendsto (fun M : ℕ ↦ ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hcont : Continuous (fun u : ℝ ↦ 1 - Real.sqrt (max 0 (1 - u))) := by fun_prop
  have hcomp : Tendsto
      ((fun u : ℝ ↦ 1 - Real.sqrt (max 0 (1 - u))) ∘
        fun M : ℕ ↦ ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2))
      atTop (𝓝 (1 - Real.sqrt (max 0 (1 - 0)))) :=
    (hcont.tendsto 0).comp hdiv
  have hval : 1 - Real.sqrt (max (0 : ℝ) (1 - 0)) = 0 := by norm_num
  rw [hval] at hcomp
  exact hcomp.congr fun M ↦ rfl

/-- Asymptotic $1 - o(1)$ extreme $L_2$-discrepancy lower bound for any weak $M$-Latin hypercube
in terms of $N = \#X = M^{d-1}$ ($d \ge 2$, $M \ge 1$):
$$L_2^{\mathrm{extr}}(X) \ge \left(\frac{d}{12^d}\right)^{1/2} (1 - \varepsilon_d(M))
N^{\frac{d-2}{d-1}}.$$ -/
theorem weightedL2ExtremeDiscrepancy_ge_of_weakLatinHypercube {d M : ℕ}
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H) :
    ((d : ℝ) / (12 : ℝ) ^ d) ^ (1 / 2 : ℝ) * (1 - extremeLowerBoundErr d M) *
        ((weakLHPointSet H).card : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ≤
      weightedL2ExtremeDiscrepancy (weakLHPointSet H) (fun _ ↦ 1) := by
  have hfactor : 1 - extremeLowerBoundErr d M =
      Real.sqrt (max 0 (1 - ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2))) := by
    rw [extremeLowerBoundErr_def]; ring
  rw [hfactor, weightedL2ExtremeDiscrepancy_def, ← Real.sqrt_eq_rpow, ← rpow_card_weakLH hd hM hH]
  have hc0 : 0 ≤ (d : ℝ) / (12 : ℝ) ^ d := by positivity
  have hm0 : 0 ≤ max (0 : ℝ) (1 - ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2)) := le_max_left _ _
  have hp0 : 0 ≤ (M : ℝ) ^ (d - 2) := by positivity
  rw [← Real.sqrt_mul hc0, ← Real.sqrt_sq hp0, ← Real.sqrt_mul (mul_nonneg hc0 hm0)]
  refine Real.sqrt_le_sqrt ?_
  have hexact := weightedL2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube hd hM hH
  refine le_trans ?_ hexact
  rcases le_total (1 - ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2)) 0 with hneg | hpos
  · rw [max_eq_left hneg, mul_zero, zero_mul]
    have hx : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM; nlinarith
    have hpow_le : ((M : ℝ) ^ 2 - 1) ^ d ≤ ((M : ℝ) ^ 2) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    rw [← pow_mul] at hpow_le
    exact div_nonneg (sub_nonneg.mpr hpow_le) (by positivity)
  · rw [max_eq_right hpos]
    have hx : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM; nlinarith
    have hquad := sub_one_pow_le_quad hx d hd
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have h12d : (12 : ℝ) ^ d ≠ 0 := by positivity
    have hden_pos : (0 : ℝ) < (12 : ℝ) ^ d * (M : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos]
    have hpow0 : ((M : ℝ) ^ 2) ^ d = (M : ℝ) ^ (2 * d) := by rw [← pow_mul]
    have hpow1 : ((M : ℝ) ^ 2) ^ (d - 1) = (M : ℝ) ^ (2 * d - 4) * (M : ℝ) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hpow2 : ((M : ℝ) ^ 2) ^ (d - 2) = (M : ℝ) ^ (2 * d - 4) := by
      rw [← pow_mul]; congr 1; omega
    have hpow3 : ((M : ℝ) ^ (d - 2)) ^ 2 = (M : ℝ) ^ (2 * d - 4) := by
      rw [← pow_mul]; congr 1; omega
    rw [hpow0, hpow1, hpow2] at hquad
    have hdiff_ge :
        (d : ℝ) * (M : ℝ) ^ (2 * d - 4) * (M : ℝ) ^ 2 -
            (d : ℝ) * ((d : ℝ) - 1) / 2 * (M : ℝ) ^ (2 * d - 4) ≤
          (M : ℝ) ^ (2 * d) - ((M : ℝ) ^ 2 - 1) ^ d := by linarith
    have hlhs :
        (d : ℝ) / (12 : ℝ) ^ d * (1 - ((d : ℝ) - 1) / (2 * (M : ℝ) ^ 2)) *
            ((M : ℝ) ^ (d - 2)) ^ 2 * ((12 : ℝ) ^ d * (M : ℝ) ^ 2) =
          (d : ℝ) * (M : ℝ) ^ (2 * d - 4) * (M : ℝ) ^ 2 -
            (d : ℝ) * ((d : ℝ) - 1) / 2 * (M : ℝ) ^ (2 * d - 4) := by
      rw [hpow3]
      field_simp [h12d, hM0]
    linarith

/-- Unweighted configuration version of the asymptotic $1 - o(1)$ extreme $L_2$-discrepancy
lower bound for an injective configuration `P : Fin N → Fin d → ℝ` enumerating a weak $M$-Latin
hypercube. -/
theorem l2ExtremeDiscrepancy_ge_of_weakLatinHypercube {d N M : ℕ} [DecidableEq (Fin d → ℝ)]
    (hd : 2 ≤ d) (hM : 1 ≤ M) {H : Finset (Fin d → Fin M)} (hH : IsWeakLatinHypercube H)
    {P : Fin N → Fin d → ℝ} (hP : Function.Injective P)
    (hPX : Finset.univ.image P = weakLHPointSet H) :
    ((d : ℝ) / (12 : ℝ) ^ d) ^ (1 / 2 : ℝ) * (1 - extremeLowerBoundErr d M) *
        (N : ℝ) ^ (((d : ℝ) - 2) / ((d : ℝ) - 1)) ≤
      l2ExtremeDiscrepancy P := by
  have hcard : (weakLHPointSet H).card = N := by
    rw [← hPX, Finset.card_image_of_injective _ hP, Finset.card_univ, Fintype.card_fin]
  rw [← weightedL2ExtremeDiscrepancy_image_one hP, hPX, ← hcard]
  exact weightedL2ExtremeDiscrepancy_ge_of_weakLatinHypercube hd hM hH

/-! ### 4. Concrete Non-Vacuity Witnesses -/

/-- Concrete evaluation of the cosine interpolation formula at $M = 2, m = 1$:
$\frac{1}{2} - \frac{1}{2} + \frac{1}{4} = \frac{1}{4}$. -/
theorem discrepancyEta_div_eq_cos_sum_two_one :
    1 / 3 + 1 / (6 * (2 : ℝ) ^ 2) +
      1 / (2 * (2 : ℝ) ^ 2) *
        ∑ n ∈ Finset.Ico (1 : ℕ) 2,
          Real.cos (2 * Real.pi * (1 : ℝ) * (n : ℝ) / (2 : ℝ)) /
            Real.sin (Real.pi * (n : ℝ) / (2 : ℝ)) ^ 2 = 1 / 4 := by
  have h := discrepancyEta_div_eq_cos_sum_Ico (M := 2) (m := 1) (by decide)
  push_cast at h
  linarith

/-- Exact evaluation of $L_2^{\mathrm{per}}(P_{\mathrm{id}})^2 = \frac{13}{72}$ for the identity
permutation on `Fin 2` via `l2PeriodicDiscrepancySq_permSet_eq_fourier`. -/
theorem l2PeriodicDiscrepancySq_permSet_refl_two :
    l2PeriodicDiscrepancySq (permSetPoints (Equiv.refl (Fin 2))) = 13 / 72 := by
  rw [l2PeriodicDiscrepancySq_permSet_eq_fourier (by decide : 1 ≤ 2) (Equiv.refl (Fin 2))]
  have hfilt : Finset.univ.filter (fun f : Fin 2 ↦ (f : ℕ) ≠ 0) = {(1 : Fin 2)} := by
    ext f; fin_cases f <;> simp
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton]
  have hsin : Real.sin (Real.pi * ((1 : Fin 2) : ℝ) / ((2 : ℕ) : ℝ)) = 1 := by
    rw [show Real.pi * ((1 : Fin 2) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi / 2 by simp,
      Real.sin_pi_div_two]
  have hexp : ∑ m : Fin 2, Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ) *
      (((1 : Fin 2) : ℂ) * (m : ℂ) + ((1 : Fin 2) : ℂ) * (Equiv.refl (Fin 2) m : ℂ))) = 2 := by
    rw [Fin.sum_univ_two]
    have h1 : Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ) *
        (((1 : Fin 2) : ℂ) * ((1 : Fin 2) : ℂ) +
          ((1 : Fin 2) : ℂ) * (Equiv.refl (Fin 2) 1 : ℂ))) = 1 := by
      rw [show 2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ) *
          (((1 : Fin 2) : ℂ) * ((1 : Fin 2) : ℂ) +
            ((1 : Fin 2) : ℂ) * (Equiv.refl (Fin 2) 1 : ℂ)) =
          2 * Real.pi * Complex.I by simp; ring, Complex.exp_two_pi_mul_I]
    rw [h1]
    simp
    norm_num
  rw [hsin, hexp, show ‖(2 : ℂ)‖ = 2 by norm_num]
  norm_num

/-- Concrete specialization of the periodic and extreme $L_2$-discrepancy lower bounds to the
cyclic weak $2$-Latin hypercubes in dimension $d = 3$ ($N = 4$):
$L_2^{\mathrm{per}}(X)^2 \ge \frac{2}{9}$ (improving the excess-only bound $\frac{1}{6}$) and
$L_2^{\mathrm{extr}}(X)^2 \ge \frac{37}{6912}$. -/
theorem weightedL2LowerBounds_cyclic_three_two (c : Fin 2) :
    (2 / 9 : ℝ) ≤
      weightedL2PeriodicDiscrepancySq
        (weakLHPointSet (cyclicWeakLH (d := 3) (by decide) (by decide) c)) (fun _ ↦ 1) ∧
    (37 / 6912 : ℝ) ≤
      weightedL2ExtremeDiscrepancySq
        (weakLHPointSet (cyclicWeakLH (d := 3) (by decide) (by decide) c)) (fun _ ↦ 1) := by
  have hH := isWeakLatinHypercube_cyclicWeakLH (d := 3) (M := 2) (by decide) (by decide) c
  have h1 := weightedL2PeriodicDiscrepancySq_ge_of_weakLatinHypercube (d := 3) (M := 2)
    (by decide) (by decide) hH
  have h2 := weightedL2ExtremeDiscrepancySq_ge_exact_of_weakLatinHypercube (d := 3) (M := 2)
    (by decide) (by decide) hH
  norm_num at h1 h2
  exact ⟨h1, h2⟩

end Papers.arxiv_2502_20828
