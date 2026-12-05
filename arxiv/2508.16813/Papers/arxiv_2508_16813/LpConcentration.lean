module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingrong Huang, Stephen Lester, Igor
   Wigman, Nadav Yesha, "On the supremum of random cusp forms", arXiv:2508.16813v1,
   https://arxiv.org/abs/2508.16813v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.BergmanReproducing
public import Papers.arxiv_2508_16813.Setup

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# $L^p$ Norm Asymptotics and Spherical Concentration for Random Cusp Forms

This module formalizes the $L^p$ norm interpolation, spherical Lévy concentration around the
median, median–expectation comparisons, and expected $L^p$ norm asymptotics for random level-one
weight-$k$ cusp forms on $\mathrm{SL}_2(\mathbb{Z}) \backslash \mathbb{H}$:

1. **Diagonal covariance function (`covarDiag`)**: definition `r_{k,\mathrm{diag}}(z) =
   \mathrm{Re}\, r_k(z, z)`, orthonormal basis independence, connection to the normalized Bergman
   kernel, continuity, and finite-volume $L^p$ integrability of $\sqrt{r_{k,\mathrm{diag}}}$.
2. **$L^p$–$L^\infty$–$L^2$ interpolation and Lipschitz regularity on the sphere**: bounding
   `‖h_1 - h_2‖_{p, D'} ≤ L^{1 - 2/p} ‖f_1 - f_2‖_2` from a uniform supremum-to-$L^2$ bound `L`,
   exact isometric Parseval identity `peterssonNorm (randomCuspForm k B u - randomCuspForm k B v)
   = dist u v`, reverse triangle inequality for `lpNormOn`, and Lipschitz continuity of both
   `lpNormOn p D'` and `supNormOn D'` on `SphereSample (dimCuspForm k)`.
3. **Exponential concentration around the median and median–mean gap**: sub-Gaussian tail bounds
   and $O(L^{1 - 2/p} / \sqrt{k})$ expectation-to-median bounds for `lpNormOn p D'`, together with
   compact and global supremum concentration around the median.
4. **Exact $L^p$ moment formula and expected $L^p$ norm asymptotics**: Fubini–Tonelli evaluation of
   `(\mathbb{E}[‖h_k‖_{p, D'}^p])^{1/p}` via complex unit-sphere linear-form moments, Stirling
   comparison with the median, unconditional specialization to compact subsets `K ⊆ ModularGroup.fd`
   via Rudnick's truncated-domain bound, and global specialization on `ModularGroup.fd` from a
   global $O(k^{3/4})$ supremum bound.

## Main declarations

* `Papers.arxiv_2508_16813.covarDiag`, `covarDiag_apply`, `covarDiag_eq_sum`,
  `covarDiag_nonneg`, `covarDiag_indep_of_ONB`, `covarDiag_eq_normBergmanKernel`,
  `continuous_covarDiag`, `integrableOn_sqrt_covarDiag_rpow`: diagonal covariance API.
* `Papers.arxiv_2508_16813.lpNormOn_sub_normalizedCuspForm_le`,
  `peterssonNorm_randomCuspForm_sub_eq_dist`,
  `lipschitzWith_lpNormOn_normalizedRandomCuspForm`,
  `lipschitzWith_supNormOn_normalizedRandomCuspForm`: interpolation and sphere Lipschitz bounds.
* `Papers.arxiv_2508_16813.lpNormOn_concentration_around_median`,
  `abs_expectation_lpNormOn_sub_median_le`: concentration and median–mean gap for $L^p$ norms.
* `Papers.arxiv_2508_16813.expectation_setIntegral_norm_rpow_eq`,
  `rpow_expectation_lpNormOn_rpow_eq`, `lpAsymp_unrepaired_gamma_ne_at_two`,
  `abs_lpNormOn_moment_sub_median_le`: exact $p$-th moment identity, source-formula comparison at
  $p = 2$, and $L^p$-moment-to-median bound.
* `Papers.arxiv_2508_16813.thm_expectation_lpNorm_of_sup_bound`,
  `thm_expectation_lpNorm_compact`, `thm_expectation_lpNorm_global_of_sup_bound`: expected $L^p$
  norm asymptotics in general, on compact sets, and on `ModularGroup.fd`.
* `Papers.arxiv_2508_16813.thm_compact_sup_concentration`,
  `thm_global_sup_concentration_of_sup_bound`: supremum median–mean gap and exponential
  concentration on compact sets and on `ModularGroup.fd`.

## Source correspondence

Formalizes Section 5 and the concentration halves of the two main
theorems of `random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`):
* `\label{eq:rkdiagdef}`: `covarDiag`, `covarDiag_apply`, `covarDiag_eq_sum`.
* `\label{lem:LpBound}`: `lpNormOn_sub_normalizedCuspForm_le`,
  `lipschitzWith_lpNormOn_normalizedRandomCuspForm`.
* `\label{lem:Concen}`: `lpNormOn_concentration_around_median`,
  `lpNormOn_concentration_around_median_gt_le`, `lpNormOn_concentration_around_median_ge_le`.
* `\label{cor:Exp_Med_diff}`: `abs_expectation_lpNormOn_sub_median_le`,
  `abs_expectation_lpNormOn_sub_median_le_explicit`.
* `\label{thm:mean mag exp conc}` (ii):
  `thm_compact_sup_concentration`.
* `\label{thm:sup bnd glob}` (ii): `thm_global_sup_concentration_of_sup_bound`.
* `\label{lem:LpAsymp}`: `expectation_setIntegral_norm_rpow_eq`,
  `rpow_expectation_lpNormOn_rpow_eq`.
* `\label{lem:Distance}`: `rpow_two_mul_gamma_half_add_one_le`,
  `abs_lpNormOn_moment_sub_median_le`, `abs_lpNormOn_moment_sub_median_le_explicit`.
* `\label{thm:expectationlpnorm}` (i)–(ii): `thm_expectation_lpNorm_compact`,
  `thm_expectation_lpNorm_global_of_sup_bound`.

## Formalization Notes

In `random_mod_forms_sup24b.tex` (`arXiv:2508.16813v1`), the proof of `\label{lem:LpAsymp}`
(lines 1430 and 1451) writes $\mathbb{P}(|a_1| > \cos\theta) = (\sin\theta)^{2N-3}$ on the complex
unit sphere $S_{\mathbb{C}}^{2N-1} \subset \mathbb{C}^N$ (whose real dimension is $2N - 1$, whereas
$|a_1|^2 \sim \mathrm{Beta}(1, N - 1)$ has tail $(\sin\theta)^{2N-2}$, matching real codimension
$2$ rather than $1$). Substituting $(\sin\theta)^{2N-2}$ into the layer-cake integral on line 1464
gives $\int_0^{\pi/2} (\cos\theta)^{p-1} (\sin\theta)^{2N-1}\,d\theta = \frac{1}{2} B(p/2, N)$, so
the exact Gamma factor in `\label{lem:LpAsymp}` and `\label{thm:expectationlpnorm}` is
$\Gamma(p/2 + 1)\Gamma(N) / \Gamma(p/2 + N)$ rather than
$\Gamma(p/2 + 1)\Gamma((2N - 1)/2) / \Gamma((p + 2N - 1)/2)$ (both have identical large-$N$
Stirling asymptotics, leaving downstream bounds unaffected). At $p = 2$ on `ModularGroup.fd`,
Parseval's identity forces $(\mathbb{E}[\|h_k\|_{2,\mathcal{D}}^2])^{1/2} = 1$ and
$\|\sqrt{r_{k,\mathrm{diag}}}\|_{2,\mathcal{D}} = 1$, matching $\sqrt{N}(\Gamma(2)\Gamma(N) /
\Gamma(1 + N))^{1/2} = 1$ whereas $\sqrt{N}(\Gamma(2)\Gamma((2N - 1)/2) /
\Gamma((2 + 2N - 1)/2))^{1/2} = \sqrt{2N / (2N - 1)} \neq 1$
(`lpAsymp_unrepaired_gamma_ne_at_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16813

open Complex MeasureTheory Metric Module ProbabilityTheory Set
open UpperHalfPlane hiding I
open PaperLib TauCeti.Probability
open scoped ComplexOrder ENNReal Matrix MatrixGroups ModularForm NNReal Real

/-! ### 1. Diagonal Covariance Function `covarDiag` (`eq:rkdiagdef`) -/

section CovarDiag

/-- Diagonal covariance function `r_{k,\mathrm{diag}}(z) = \mathrm{Re}\, r_k(z, z)` of the
normalized random weight-`k` cusp form field. -/
def covarDiag (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) : ℝ :=
  (covarKernel k B z z).re

/-- Unfolding lemma for `covarDiag`. -/
theorem covarDiag_def (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    covarDiag k B = fun z ↦ (covarKernel k B z z).re := by rfl

/-- Pointwise evaluation of `covarDiag`. -/
@[simp, grind =]
theorem covarDiag_apply (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    covarDiag k B z = (covarKernel k B z z).re := by rfl

/-- Explicit basis-sum formula for `covarDiag`:
`covarDiag k B z = (1 / dimCuspForm k) * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2`. -/
theorem covarDiag_eq_sum (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    covarDiag k B z = (1 / (dimCuspForm k : ℝ)) * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 := by
  rw [covarDiag_apply, covarKernel_diag_re]

/-- Nonnegativity of `covarDiag`. -/
theorem covarDiag_nonneg (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) (z : ℍ) :
    0 ≤ covarDiag k B z :=
  covarKernel_diag_re_nonneg k B z

/-- Independence of `covarDiag` from the choice of Petersson-orthonormal basis. -/
theorem covarDiag_indep_of_ONB {k : ℕ}
    {B₁ B₂ : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}
    (hB₁ : IsPeterssonONB B₁) (hB₂ : IsPeterssonONB B₂) (z : ℍ) :
    covarDiag k B₁ z = covarDiag k B₂ z := by
  simp [covarKernel_indep_of_ONB hB₁ hB₂ z z]

/-- Relation between `covarDiag` and the diagonal normalized Bergman kernel `R_k(z, z)` for `k ≥ 4`
and any Petersson-orthonormal basis `B`. -/
theorem covarDiag_eq_normBergmanKernel {k : ℕ} (hk : 4 ≤ k)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) (z : ℍ) :
    covarDiag k B z =
      (((k : ℝ) - 1) / (8 * Real.pi * (dimCuspForm k : ℝ))) *
        (CuspForm.normBergmanKernel k z z).re := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcard : Fintype.card (Fin (dimCuspForm k)) = Module.finrank ℂ (CuspForm 𝒮ℒ (k : ℤ)) :=
    (Fintype.card_fin _).trans (dimCuspForm_def k)
  have hberg := CuspForm.normBergmanKernel_eq_sum hk B (isPeterssonONB_iff B |>.mp hB) hcard z z
  have hsum_eq :
      ∑ i, ((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * B i z *
          star (((z.im ^ ((k : ℝ) / 2) : ℝ) : ℂ) * B i z) =
        ((∑ i, ‖normalizedCuspForm k (B i) z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← normalizedCuspForm_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hre : (CuspForm.normBergmanKernel k z z).re =
      (8 * Real.pi / ((k : ℝ) - 1)) * ∑ i, ‖normalizedCuspForm k (B i) z‖ ^ 2 := by
    rw [hberg, hsum_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [covarDiag_eq_sum, hre]
  field_simp [hk1.ne', Real.pi_pos.ne']

/-- Continuity of `covarDiag k B` on `ℍ`. -/
theorem continuous_covarDiag (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    Continuous (covarDiag k B) := by
  have heq : covarDiag k B =
      fun z ↦ (1 / (dimCuspForm k : ℝ)) * ∑ j, ‖normalizedCuspForm k (B j) z‖ ^ 2 :=
    funext (covarDiag_eq_sum k B)
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    (continuous_normalizedCuspForm k (B j)).norm.pow 2)

private lemma exists_bound_covarDiag (k : ℕ) (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, covarDiag k B z ≤ C := by
  choose C hC_nn hC_bd using fun j ↦ exists_bound_normalizedCuspForm k (B j)
  refine ⟨(1 / (dimCuspForm k : ℝ)) * ∑ j, C j ^ 2,
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _), fun z ↦ ?_⟩
  rw [covarDiag_eq_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
    (one_div_nonneg.mpr (Nat.cast_nonneg _))
  exact pow_le_pow_left₀ (norm_nonneg _) (hC_bd j z) 2

/-- Integrability of `z ↦ (Real.sqrt (covarDiag k B z)) ^ p` on any finite-volume subset `D' ⊆ ℍ`
for `p ≥ 0`. -/
theorem integrableOn_sqrt_covarDiag_rpow (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 0 ≤ p)
    {D' : Set ℍ} (hD' : (volume : Measure ℍ) D' < ⊤) :
    IntegrableOn (fun z ↦ Real.sqrt (covarDiag k B z) ^ p) D' (volume : Measure ℍ) := by
  obtain ⟨C, _, hC_bd⟩ := exists_bound_covarDiag k B
  have hcont : Continuous (fun z ↦ Real.sqrt (covarDiag k B z) ^ p) :=
    (Real.continuous_sqrt.comp (continuous_covarDiag k B)).rpow_const fun _ ↦ Or.inr hp
  refine IntegrableOn.of_bound hD' hcont.aestronglyMeasurable (Real.sqrt C ^ p) ?_
  refine ae_of_all _ fun z ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
  exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hC_bd z)) hp

/-- Integrability of `z ↦ (Real.sqrt (covarDiag k B z)) ^ p` on any subset `D' ⊆ ModularGroup.fd`
for `p ≥ 0`. -/
theorem integrableOn_sqrt_covarDiag_rpow_of_subset_fd (k : ℕ)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 0 ≤ p)
    {D' : Set ℍ} (hD' : D' ⊆ ModularGroup.fd) :
    IntegrableOn (fun z ↦ Real.sqrt (covarDiag k B z) ^ p) D' (volume : Measure ℍ) :=
  integrableOn_sqrt_covarDiag_rpow k B hp
    (lt_of_le_of_lt (measure_mono hD') ModularGroup.volume_fd_lt_top)

end CovarDiag

/-! ### 2. $L^p$ Interpolation and Lipschitz Regularity on the Sphere (`lem:LpBound`) -/

section LpBoundAndLipschitz

private lemma integrableOn_norm_rpow_of_continuous_bounded {h : ℍ → ℂ} (hh : Continuous h)
    {C : ℝ} (hbd : ∀ z : ℍ, ‖h z‖ ≤ C) {p : ℝ} (hp : 0 ≤ p)
    {D' : Set ℍ} (hD' : (volume : Measure ℍ) D' < ⊤) :
    IntegrableOn (fun z ↦ ‖h z‖ ^ p) D' (volume : Measure ℍ) := by
  refine IntegrableOn.of_bound hD'
    (hh.norm.rpow_const fun _ ↦ Or.inr hp).aestronglyMeasurable (max C 0 ^ p) ?_
  refine ae_of_all _ fun z ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((hbd z).trans (le_max_left _ _)) hp

private lemma setIntegral_fd_norm_sq_normalizedCuspForm (k : ℕ) (f : CuspForm 𝒮ℒ (k : ℤ)) :
    ∫ z in ModularGroup.fd, ‖normalizedCuspForm k f z‖ ^ (2 : ℝ) ∂(volume : Measure ℍ) =
      peterssonNorm f ^ (2 : ℝ) := by
  have h2 := lpNormOn_normalizedCuspForm_eq_peterssonNorm_at_two k f
  rw [lpNormOn_def] at h2
  have hint_nn : 0 ≤ ∫ z in ModularGroup.fd,
      ‖normalizedCuspForm k f z‖ ^ (2 : ℝ) ∂(volume : Measure ℍ) :=
    MeasureTheory.setIntegral_nonneg_of_ae_restrict
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hsq := congrArg (fun x : ℝ ↦ x ^ (2 : ℝ)) h2
  rwa [← Real.rpow_mul hint_nn, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at hsq

/-- $L^p$–$L^\infty$–$L^2$ interpolation for a normalized cusp form on measurable
`D' ⊆ ModularGroup.fd`: if `supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f` (`L ≥ 0`),
then `lpNormOn p D' (normalizedCuspForm k f) ≤ L ^ (1 - 2 / p) * peterssonNorm f` for `p ≥ 2`. -/
theorem lpNormOn_normalizedCuspForm_le {k : ℕ} {D' : Set ℍ} (hD'_meas : MeasurableSet D')
    (hD' : D' ⊆ ModularGroup.fd) {L : ℝ} (hL : 0 ≤ L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    (f : CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 2 ≤ p) :
    lpNormOn p D' (normalizedCuspForm k f) ≤ L ^ (1 - 2 / p) * peterssonNorm f := by
  have hvol_D' : (volume : Measure ℍ) D' < ⊤ :=
    lt_of_le_of_lt (measure_mono hD') ModularGroup.volume_fd_lt_top
  obtain ⟨C, _, hC⟩ := exists_bound_normalizedCuspForm k f
  have hint_fd2 : IntegrableOn (fun z ↦ ‖normalizedCuspForm k f z‖ ^ (2 : ℝ))
      ModularGroup.fd (volume : Measure ℍ) :=
    integrableOn_norm_rpow_of_continuous_bounded (continuous_normalizedCuspForm k f) hC
      zero_le_two ModularGroup.volume_fd_lt_top
  have hmono2 : ∫ z in D', ‖normalizedCuspForm k f z‖ ^ (2 : ℝ) ∂(volume : Measure ℍ) ≤
      peterssonNorm f ^ (2 : ℝ) := by
    rw [← setIntegral_fd_norm_sq_normalizedCuspForm k f]
    exact MeasureTheory.setIntegral_mono_set hint_fd2
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (ae_of_all _ fun _ hz ↦ hD' hz)
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [show (1 : ℝ) - 2 / 2 = 0 by norm_num, Real.rpow_zero, one_mul, lpNormOn_def]
    have hpow := Real.rpow_le_rpow
      (MeasureTheory.setIntegral_nonneg_of_ae_restrict
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      hmono2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul (peterssonNorm_nonneg f),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hpow
  · have hp0 : 0 < p := by linarith
    have hpm2 : 0 < p - 2 := by linarith
    have hint_p : IntegrableOn (fun z ↦ ‖normalizedCuspForm k f z‖ ^ p) D'
        (volume : Measure ℍ) :=
      integrableOn_norm_rpow_of_continuous_bounded (continuous_normalizedCuspForm k f) hC hp0.le
        hvol_D'
    have hint_2 : IntegrableOn (fun z ↦ ‖normalizedCuspForm k f z‖ ^ (2 : ℝ)) D'
        (volume : Measure ℍ) :=
      integrableOn_norm_rpow_of_continuous_bounded (continuous_normalizedCuspForm k f) hC
        zero_le_two hvol_D'
    have hpt (z : ℍ) (hz : z ∈ D') :
        ‖normalizedCuspForm k f z‖ ^ p ≤
          (L * peterssonNorm f) ^ (p - 2) * ‖normalizedCuspForm k f z‖ ^ (2 : ℝ) := by
      have hz_le : ‖normalizedCuspForm k f z‖ ≤ L * peterssonNorm f :=
        (norm_normalizedCuspForm_le_supNormOn hz).trans (hsup f)
      rcases eq_or_lt_of_le (norm_nonneg (normalizedCuspForm k f z)) with h0 | hpos
      · rw [← h0, Real.zero_rpow hp0.ne', Real.zero_rpow two_ne_zero, mul_zero]
      · conv_lhs => rw [show p = (p - 2) + 2 by ring, Real.rpow_add hpos]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hpos.le hz_le hpm2.le)
          (Real.rpow_nonneg hpos.le _)
    have hnorm_pow : peterssonNorm f ^ (p - 2) * peterssonNorm f ^ (2 : ℝ) =
        peterssonNorm f ^ p := by
      rcases eq_or_lt_of_le (peterssonNorm_nonneg f) with hf0 | hf_pos
      · rw [← hf0, Real.zero_rpow hpm2.ne', Real.zero_rpow hp0.ne', zero_mul]
      · rw [← Real.rpow_add hf_pos, sub_add_cancel]
    have hint_le : ∫ z in D', ‖normalizedCuspForm k f z‖ ^ p ∂(volume : Measure ℍ) ≤
        L ^ (p - 2) * peterssonNorm f ^ p := by
      calc
        ∫ z in D', ‖normalizedCuspForm k f z‖ ^ p ∂(volume : Measure ℍ)
            ≤ ∫ z in D', (L * peterssonNorm f) ^ (p - 2) *
                ‖normalizedCuspForm k f z‖ ^ (2 : ℝ) ∂(volume : Measure ℍ) :=
              MeasureTheory.setIntegral_mono_on hint_p (hint_2.const_mul _) hD'_meas hpt
        _ = (L * peterssonNorm f) ^ (p - 2) *
              ∫ z in D', ‖normalizedCuspForm k f z‖ ^ (2 : ℝ) ∂(volume : Measure ℍ) :=
            integral_const_mul _ _
        _ ≤ (L * peterssonNorm f) ^ (p - 2) * peterssonNorm f ^ (2 : ℝ) :=
              mul_le_mul_of_nonneg_left hmono2
                (Real.rpow_nonneg (mul_nonneg hL (peterssonNorm_nonneg f)) _)
        _ = L ^ (p - 2) * (peterssonNorm f ^ (p - 2) * peterssonNorm f ^ (2 : ℝ)) := by
            rw [Real.mul_rpow hL (peterssonNorm_nonneg f), mul_assoc]
        _ = L ^ (p - 2) * peterssonNorm f ^ p := by rw [hnorm_pow]
    rw [lpNormOn_def]
    have hpow := Real.rpow_le_rpow
      (MeasureTheory.setIntegral_nonneg_of_ae_restrict
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      hint_le (one_div_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (Real.rpow_nonneg hL _) (Real.rpow_nonneg (peterssonNorm_nonneg f) _),
      ← Real.rpow_mul hL, ← Real.rpow_mul (peterssonNorm_nonneg f),
      mul_one_div_cancel hp0.ne', Real.rpow_one,
      show (p - 2) * (1 / p) = 1 - 2 / p by field_simp [hp0.ne']] at hpow
    exact hpow

/-- Difference $L^p$ interpolation bound (`lem:LpBound`): for measurable
`D' ⊆ ModularGroup.fd` with uniform supremum-to-$L^2$ constant `L ≥ 0` and any `p ≥ 2`,
`lpNormOn p D' (normalizedCuspForm k f₁ - normalizedCuspForm k f₂) ≤
  L ^ (1 - 2 / p) * peterssonNorm (f₁ - f₂)`. -/
theorem lpNormOn_sub_normalizedCuspForm_le {k : ℕ} {D' : Set ℍ} (hD'_meas : MeasurableSet D')
    (hD' : D' ⊆ ModularGroup.fd) {L : ℝ} (hL : 0 ≤ L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    (f₁ f₂ : CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 2 ≤ p) :
    lpNormOn p D' (fun z ↦ normalizedCuspForm k f₁ z - normalizedCuspForm k f₂ z) ≤
      L ^ (1 - 2 / p) * peterssonNorm (f₁ - f₂) := by
  have hsub : (fun z ↦ normalizedCuspForm k f₁ z - normalizedCuspForm k f₂ z) =
      normalizedCuspForm k (f₁ - f₂) :=
    (funext (normalizedCuspForm_sub k f₁ f₂)).symm
  rw [hsub]
  exact lpNormOn_normalizedCuspForm_le hD'_meas hD' hL hsup (f₁ - f₂) hp

private theorem peterssonInnerFd_sum_right' {k : ℤ} {ι : Type*} (s : Finset ι)
    (f : CuspForm 𝒮ℒ k) (g : ι → CuspForm 𝒮ℒ k) :
    CuspForm.peterssonInnerFd f (∑ i ∈ s, g i) = ∑ i ∈ s, CuspForm.peterssonInnerFd f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CuspForm.peterssonInnerFd_add_right, ih]

/-- Isometric Parseval identity on `SphereSample (dimCuspForm k)`: for any Petersson ONB `B`,
the Petersson distance between `randomCuspForm k B u` and `randomCuspForm k B v` equals the
ambient Euclidean chordal distance `dist u v`. -/
theorem peterssonNorm_randomCuspForm_sub_eq_dist {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    (u v : SphereSample (dimCuspForm k)) :
    peterssonNorm (randomCuspForm k B u - randomCuspForm k B v) = dist u v := by
  have hdiff : randomCuspForm k B u - randomCuspForm k B v =
      ∑ j, (complexSphereSample u j - complexSphereSample v j) • B j := by
    simp only [randomCuspForm_def, ← Finset.sum_sub_distrib, sub_smul]
  have hcoeff (i : Fin (dimCuspForm k)) :
      CuspForm.peterssonInnerFd (B i) (randomCuspForm k B u - randomCuspForm k B v) =
        complexSphereSample u i - complexSphereSample v i := by
    rw [hdiff, peterssonInnerFd_sum_right']
    simp [CuspForm.peterssonInnerFd_smul_right, (isPeterssonONB_iff B).mp hB i]
  have hp_sq : peterssonNorm (randomCuspForm k B u - randomCuspForm k B v) ^ 2 =
      ∑ i, ‖complexSphereSample u i - complexSphereSample v i‖ ^ 2 := by
    rw [peterssonNorm_sq, hB.peterssonNormSq_eq_sum]
    simp_rw [hcoeff]
  have hd_sq : dist u v ^ 2 =
      ∑ i, ‖complexSphereSample u i - complexSphereSample v i‖ ^ 2 := by
    rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, Complex.sub_re, Complex.sub_im,
      complexSphereSample_re, complexSphereSample_im, sq, abs_mul_abs_self]
  exact (sq_eq_sq₀ (peterssonNorm_nonneg _) dist_nonneg).mp (hp_sq.trans hd_sq.symm)

private lemma eLpNorm_toReal_eq_lpNormOn {D' : Set ℍ} (hD' : (volume : Measure ℍ) D' < ⊤)
    {g : ℍ → ℂ} (hg_cont : Continuous g) {C : ℝ} (hg_bd : ∀ z : ℍ, ‖g z‖ ≤ C)
    {p : ℝ} (hp0 : 0 < p) :
    MemLp g (ENNReal.ofReal p) ((volume : Measure ℍ).restrict D') ∧
      (eLpNorm g (ENNReal.ofReal p) ((volume : Measure ℍ).restrict D')).toReal =
        lpNormOn p D' g := by
  let μ : Measure ℍ := (volume : Measure ℍ).restrict D'
  have : Fact ((volume : Measure ℍ) D' < ⊤) := ⟨hD'⟩
  have hg_mem : MemLp g (ENNReal.ofReal p) μ :=
    MemLp.of_bound hg_cont.aestronglyMeasurable C (ae_of_all _ hg_bd)
  refine ⟨hg_mem, ?_⟩
  have hp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal p := ENNReal.ofReal_pos.mpr hp0
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun z ↦ ‖g z‖ ^ p) μ :=
    integrableOn_norm_rpow_of_continuous_bounded hg_cont hg_bd hp0.le hD'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' hp_top hg_mem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  have hlin : ∫⁻ z, ‖g z‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ z, ‖g z‖ ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine lintegral_congr fun z ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hlin, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    lpNormOn_def]

/-- Reverse Minkowski triangle inequality for `lpNormOn` of normalized cusp forms (`1 ≤ p`,
`volume D' < ⊤`). -/
theorem abs_lpNormOn_normalizedCuspForm_sub_le (k : ℕ) (f₁ f₂ : CuspForm 𝒮ℒ (k : ℤ))
    {p : ℝ} (hp : 1 ≤ p) {D' : Set ℍ} (hD' : (volume : Measure ℍ) D' < ⊤) :
    |lpNormOn p D' (normalizedCuspForm k f₁) - lpNormOn p D' (normalizedCuspForm k f₂)| ≤
      lpNormOn p D' (fun z ↦ normalizedCuspForm k f₁ z - normalizedCuspForm k f₂ z) := by
  have hp0 : 0 < p := by linarith
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let μ : Measure ℍ := (volume : Measure ℍ).restrict D'
  let h₁ : ℍ → ℂ := normalizedCuspForm k f₁
  let h₂ : ℍ → ℂ := normalizedCuspForm k f₂
  obtain ⟨C₁, _, hC₁⟩ := exists_bound_normalizedCuspForm k f₁
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_normalizedCuspForm k f₂
  have ⟨hm₁, heq₁⟩ := eLpNorm_toReal_eq_lpNormOn hD' (continuous_normalizedCuspForm k f₁) hC₁ hp0
  have ⟨hm₂, heq₂⟩ := eLpNorm_toReal_eq_lpNormOn hD' (continuous_normalizedCuspForm k f₂) hC₂ hp0
  have ⟨hmd, heqd⟩ := eLpNorm_toReal_eq_lpNormOn hD'
    ((continuous_normalizedCuspForm k f₁).sub (continuous_normalizedCuspForm k f₂))
    (fun z ↦ (norm_sub_le _ _).trans (add_le_add (hC₁ z) (hC₂ z))) hp0
  have htri₁ : eLpNorm h₁ (ENNReal.ofReal p) μ ≤
      eLpNorm (h₁ - h₂) (ENNReal.ofReal p) μ + eLpNorm h₂ (ENNReal.ofReal p) μ := by
    have hsum : h₁ = (h₁ - h₂) + h₂ := by ext z; simp
    conv_lhs => rw [hsum]
    exact eLpNorm_add_le hp_enn
  have htri₂ : eLpNorm h₂ (ENNReal.ofReal p) μ ≤
      eLpNorm h₁ (ENNReal.ofReal p) μ + eLpNorm (h₁ - h₂) (ENNReal.ofReal p) μ := by
    have hsum : h₂ = h₁ + -(h₁ - h₂) := by ext z; simp
    conv_lhs => rw [hsum]
    exact (eLpNorm_add_le hp_enn).trans_eq (by rw [eLpNorm_neg])
  have hr₁ : lpNormOn p D' h₁ ≤ lpNormOn p D' (h₁ - h₂) + lpNormOn p D' h₂ := by
    rw [← heq₁, ← heqd, ← heq₂, ← ENNReal.toReal_add hmd.eLpNorm_ne_top hm₂.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hmd.eLpNorm_ne_top, hm₂.eLpNorm_ne_top⟩)
      htri₁
  have hr₂ : lpNormOn p D' h₂ ≤ lpNormOn p D' h₁ + lpNormOn p D' (h₁ - h₂) := by
    rw [← heq₂, ← heq₁, ← heqd, ← ENNReal.toReal_add hm₁.eLpNorm_ne_top hmd.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hm₁.eLpNorm_ne_top, hmd.eLpNorm_ne_top⟩)
      htri₂
  change |lpNormOn p D' h₁ - lpNormOn p D' h₂| ≤ lpNormOn p D' (h₁ - h₂)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lipschitz continuity of `u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)` on
`SphereSample (dimCuspForm k)` with constant `L ^ (1 - 2 / p)` (`p ≥ 2`). -/
theorem lipschitzWith_lpNormOn_normalizedRandomCuspForm {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    {D' : Set ℍ} (hD'_meas : MeasurableSet D') (hD' : D' ⊆ ModularGroup.fd)
    {L : ℝ} (hL : 0 ≤ L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    {p : ℝ} (hp : 2 ≤ p) :
    LipschitzWith ⟨L ^ (1 - 2 / p), Real.rpow_nonneg hL _⟩
      (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) := by
  have hvol_D' : (volume : Measure ℍ) D' < ⊤ :=
    lt_of_le_of_lt (measure_mono hD') ModularGroup.volume_fd_lt_top
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, normalizedRandomCuspForm_def, normalizedRandomCuspForm_def]
  change |lpNormOn p D' (normalizedCuspForm k (randomCuspForm k B u)) -
      lpNormOn p D' (normalizedCuspForm k (randomCuspForm k B v))| ≤
    L ^ (1 - 2 / p) * dist u v
  calc
    |lpNormOn p D' (normalizedCuspForm k (randomCuspForm k B u)) -
        lpNormOn p D' (normalizedCuspForm k (randomCuspForm k B v))|
        ≤ lpNormOn p D' (fun z ↦
            normalizedCuspForm k (randomCuspForm k B u) z -
              normalizedCuspForm k (randomCuspForm k B v) z) :=
          abs_lpNormOn_normalizedCuspForm_sub_le k _ _ (by linarith) hvol_D'
    _ ≤ L ^ (1 - 2 / p) * peterssonNorm (randomCuspForm k B u - randomCuspForm k B v) :=
          lpNormOn_sub_normalizedCuspForm_le hD'_meas hD' hL hsup _ _ hp
    _ = L ^ (1 - 2 / p) * dist u v := by rw [peterssonNorm_randomCuspForm_sub_eq_dist hB]

private lemma abs_supNormOn_normalizedCuspForm_sub_le (k : ℕ) (f₁ f₂ : CuspForm 𝒮ℒ (k : ℤ))
    (D' : Set ℍ) :
    |supNormOn D' (normalizedCuspForm k f₁) - supNormOn D' (normalizedCuspForm k f₂)| ≤
      supNormOn D' (normalizedCuspForm k (f₁ - f₂)) := by
  have hle (a b : CuspForm 𝒮ℒ (k : ℤ)) :
      supNormOn D' (normalizedCuspForm k a) ≤
        supNormOn D' (normalizedCuspForm k (a - b)) + supNormOn D' (normalizedCuspForm k b) := by
    refine supNormOn_normalizedCuspForm_le
      (add_nonneg (supNormOn_nonneg _ _) (supNormOn_nonneg _ _)) fun z hz ↦ ?_
    have hsum : normalizedCuspForm k a z =
        normalizedCuspForm k (a - b) z + normalizedCuspForm k b z := by
      rw [normalizedCuspForm_sub, sub_add_cancel]
    calc
      ‖normalizedCuspForm k a z‖
          ≤ ‖normalizedCuspForm k (a - b) z‖ + ‖normalizedCuspForm k b z‖ := by
            rw [hsum]; exact norm_add_le _ _
      _ ≤ supNormOn D' (normalizedCuspForm k (a - b)) +
            supNormOn D' (normalizedCuspForm k b) :=
          add_le_add (norm_normalizedCuspForm_le_supNormOn hz)
            (norm_normalizedCuspForm_le_supNormOn hz)
  have hsymm : supNormOn D' (normalizedCuspForm k (f₂ - f₁)) =
      supNormOn D' (normalizedCuspForm k (f₁ - f₂)) := by
    rw [supNormOn_def, supNormOn_def]
    congr 2; ext z
    rw [normalizedCuspForm_sub, normalizedCuspForm_sub, norm_sub_rev]
  have h1 := hle f₁ f₂
  have h2 := hsymm ▸ hle f₂ f₁
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Lipschitz continuity of `u ↦ supNormOn D' (normalizedRandomCuspForm k B u)` on
`SphereSample (dimCuspForm k)` with constant `L` when
`∀ f, supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f`. -/
theorem lipschitzWith_supNormOn_normalizedRandomCuspForm {k : ℕ}
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    {D' : Set ℍ} {L : ℝ} (hL : 0 ≤ L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ),
      supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f) :
    LipschitzWith ⟨L, hL⟩ (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B u)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [Real.dist_eq, normalizedRandomCuspForm_def, normalizedRandomCuspForm_def]
  change |supNormOn D' (normalizedCuspForm k (randomCuspForm k B u)) -
      supNormOn D' (normalizedCuspForm k (randomCuspForm k B v))| ≤ L * dist u v
  calc
    |supNormOn D' (normalizedCuspForm k (randomCuspForm k B u)) -
        supNormOn D' (normalizedCuspForm k (randomCuspForm k B v))|
        ≤ supNormOn D' (normalizedCuspForm k (randomCuspForm k B u - randomCuspForm k B v)) :=
          abs_supNormOn_normalizedCuspForm_sub_le k _ _ D'
    _ ≤ L * peterssonNorm (randomCuspForm k B u - randomCuspForm k B v) := hsup _
    _ = L * dist u v := by rw [peterssonNorm_randomCuspForm_sub_eq_dist hB]

end LpBoundAndLipschitz

/-! ### 3. Concentration Around the Median and Median–Mean Gap (`lem:Concen`, `cor:Exp_Med_diff`) -/

section ConcentrationAndMedianMean

private theorem nontrivial_sphereSpace {k : ℕ} (hN : 1 ≤ dimCuspForm k) :
    Nontrivial (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) := by
  refine ⟨⟨EuclideanSpace.single (Sum.inl ⟨0, hN⟩) 1, 0, fun h ↦ ?_⟩⟩
  simpa using congrArg
    (fun x : EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k)) ↦ x (Sum.inl ⟨0, hN⟩)) h

private theorem finrank_sphereSpace (k : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) =
      2 * dimCuspForm k := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]

private theorem div_13_le_finrank_sphereSpace {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k)
    (hk14 : k ≠ 14) :
    (k : ℝ) / 13 ≤
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ) := by
  rw [finrank_sphereSpace, Nat.cast_mul, Nat.cast_ofNat]
  linarith [div_26_le_dimCuspForm hk hk12 hk14]

private lemma eq_median_of_lipschitzWith_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : sphere (0 : E) 1 → ℝ} (hf : LipschitzWith 0 f) {m : ℝ}
    (hm : IsMedian (uniformSphereMeasure E) f m) (u : sphere (0 : E) 1) :
    f u = m := by
  rw [isMedian_iff] at hm
  have hne₁ : {v : sphere (0 : E) 1 | f v ≤ m}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hm
    linarith [hm.1]
  have hne₂ : {v : sphere (0 : E) 1 | m ≤ f v}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hm
    linarith [hm.2]
  obtain ⟨u₁, hu₁⟩ := hne₁
  obtain ⟨u₂, hu₂⟩ := hne₂
  have h1 : |f u - f u₁| ≤ 0 := by
    simpa [Real.dist_eq] using hf.dist_le_mul u u₁
  have h2 : |f u - f u₂| ≤ 0 := by
    simpa [Real.dist_eq] using hf.dist_le_mul u u₂
  have heq₁ : f u = f u₁ := sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  have heq₂ : f u = f u₂ := sub_eq_zero.mp (abs_nonpos_iff.mp h2)
  linarith [show f u₁ ≤ m from hu₁, show m ≤ f u₂ from hu₂]

private lemma sqrt_8192_pi_div_finrank_le {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k) (hk14 : k ≠ 14) :
    Real.sqrt (8192 * Real.pi /
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ)) ≤
      654 / Real.sqrt k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hdf : (k : ℝ) / 13 ≤
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ) :=
    div_13_le_finrank_sphereSpace hk hk12 hk14
  have hdiv : 8192 * Real.pi /
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ) ≤
      654 ^ 2 / (k : ℝ) := by
    calc
      8192 * Real.pi /
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ)
          ≤ 8192 * Real.pi / ((k : ℝ) / 13) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hdf
      _ = (106496 * Real.pi) / (k : ℝ) := by ring
      _ ≤ 654 ^ 2 / (k : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hk_pos.le
            linarith [Real.pi_lt_four]
  calc
    Real.sqrt (8192 * Real.pi /
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ))
        ≤ Real.sqrt (654 ^ 2 / (k : ℝ)) := Real.sqrt_le_sqrt hdiv
    _ = 654 / Real.sqrt k := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]

private lemma abs_integral_sub_median_le_sphere {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k)
    (hk14 : k ≠ 14) {L : ℝ≥0} {f : SphereSample (dimCuspForm k) → ℝ} (hf : LipschitzWith L f)
    {m : ℝ} (hm : IsMedian (sphereProb (dimCuspForm k)) f m) :
    |(∫ u, f u ∂sphereProb (dimCuspForm k)) - m| ≤ 654 * (L : ℝ) / Real.sqrt k := by
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) :=
    nontrivial_sphereSpace hN
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ≥0) ≤ L) with hL0 | hL_pos
  · rw [← hL0] at hf ⊢
    have hconst : ∀ u, f u = m := eq_median_of_lipschitzWith_zero hf hm
    simp [integral_congr_ae (ae_of_all _ hconst)]
  · calc
      |(∫ u, f u ∂sphereProb (dimCuspForm k)) - m|
          ≤ (L : ℝ) * Real.sqrt (8192 * Real.pi /
              (Module.finrank ℝ
                (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ)) :=
            abs_integral_sub_median_le_of_lipschitzWith_uniformSphereMeasure hL_pos hf hm
      _ ≤ (L : ℝ) * (654 / Real.sqrt k) :=
            mul_le_mul_of_nonneg_left (sqrt_8192_pi_div_finrank_le hk hk12 hk14) L.coe_nonneg
      _ = 654 * (L : ℝ) / Real.sqrt k := by ring

/-- Explicit-constant closed-tail concentration of `lpNormOn p D'` around a median (`c = 1/106496`):
for even `k ≥ 12` (`k ≠ 14`), Petersson ONB `B`, measurable `D' ⊆ ModularGroup.fd`, `L > 0`
bounding `supNormOn D' ≤ L * peterssonNorm`, `p ≥ 2`, median `m`, and `r ≥ 0`. -/
theorem lpNormOn_concentration_around_median_ge_le {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k)
    (hk14 : k ≠ 14) {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    {D' : Set ℍ} (hD'_meas : MeasurableSet D') (hD' : D' ⊆ ModularGroup.fd)
    {L : ℝ} (hL : 0 < L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    {p : ℝ} (hp : 2 ≤ p) {m : ℝ}
    (hm : IsMedian (sphereProb (dimCuspForm k))
      (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) m)
    {r : ℝ} (hr : 0 ≤ r) :
    (sphereProb (dimCuspForm k)).real
        {u | r ≤ |lpNormOn p D' (normalizedRandomCuspForm k B u) - m|} ≤
      2 * Real.exp (-(1 / 106496 : ℝ) * (k : ℝ) * L ^ (4 / p - 2) * r ^ 2) := by
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) :=
    nontrivial_sphereSpace hN
  let L_lip : ℝ≥0 := ⟨L ^ (1 - 2 / p), Real.rpow_nonneg hL.le _⟩
  have hL_lip_pos : 0 < L_lip := NNReal.coe_pos.mp (Real.rpow_pos_of_pos hL _)
  have hlip := lipschitzWith_lpNormOn_normalizedRandomCuspForm hB hD'_meas hD' hL.le hsup hp
  have hconc := uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith hL_lip_pos hlip hm hr
  refine hconc.trans ?_
  gcongr
  have hdf := div_13_le_finrank_sphereSpace hk hk12 hk14
  have hcoe : (L_lip : ℝ) = L ^ (1 - 2 / p) := rfl
  have hL_pow : ((L_lip : ℝ) ^ 2)⁻¹ = L ^ (4 / p - 2) := by
    rw [hcoe, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
    congr 1; push_cast; ring
  calc
    -(1 / 8192 : ℝ) *
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ) *
        r ^ 2 / (L_lip : ℝ) ^ 2
        = -((Module.finrank ℝ
            (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ) / 8192 *
            (L ^ (4 / p - 2) * r ^ 2)) := by
          rw [div_eq_mul_inv, hL_pow]; ring
    _ ≤ -(((k : ℝ) / 13) / 8192 * (L ^ (4 / p - 2) * r ^ 2)) := by
          have hnn : 0 ≤ L ^ (4 / p - 2) * r ^ 2 :=
            mul_nonneg (Real.rpow_nonneg hL.le _) (sq_nonneg r)
          have hmul := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hdf (by norm_num : (0 : ℝ) ≤ 8192)) hnn
          linarith
    _ = -(1 / 106496 : ℝ) * (k : ℝ) * L ^ (4 / p - 2) * r ^ 2 := by ring

/-- Explicit-constant strict-tail concentration of `lpNormOn p D'` around a median (`c = 1/106496`).
-/
theorem lpNormOn_concentration_around_median_gt_le {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k)
    (hk14 : k ≠ 14) {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    {D' : Set ℍ} (hD'_meas : MeasurableSet D') (hD' : D' ⊆ ModularGroup.fd)
    {L : ℝ} (hL : 0 < L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    {p : ℝ} (hp : 2 ≤ p) {m : ℝ}
    (hm : IsMedian (sphereProb (dimCuspForm k))
      (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) m)
    {r : ℝ} (hr : 0 ≤ r) :
    (sphereProb (dimCuspForm k)).real
        {u | r < |lpNormOn p D' (normalizedRandomCuspForm k B u) - m|} ≤
      2 * Real.exp (-(1 / 106496 : ℝ) * (k : ℝ) * L ^ (4 / p - 2) * r ^ 2) :=
  (measureReal_mono
    (s₁ := {u | r < |lpNormOn p D' (normalizedRandomCuspForm k B u) - m|})
    (s₂ := {u | r ≤ |lpNormOn p D' (normalizedRandomCuspForm k B u) - m|})
    fun _ hu ↦ le_of_lt (Set.mem_ofPred_eq.mp hu)).trans
    (lpNormOn_concentration_around_median_ge_le hk hk12 hk14 hB hD'_meas hD' hL hsup hp hm hr)

/-- Exponential concentration of `lpNormOn p D'` around its median (`lem:Concen`):
there exists an absolute constant `c > 0` bounding both strict and closed deviation tails by
`2 * exp (-c * k * L ^ (4 / p - 2) * r ^ 2)` for all `r > 0`. -/
theorem lpNormOn_concentration_around_median :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {D' : Set ℍ}, MeasurableSet D' → D' ⊆ ModularGroup.fd →
      ∀ {L : ℝ}, 0 < L →
      (∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f) →
      ∀ {p : ℝ}, 2 ≤ p →
      ∀ {m : ℝ},
        IsMedian (sphereProb (dimCuspForm k))
          (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) m →
      ∀ {r : ℝ}, 0 < r →
      (sphereProb (dimCuspForm k)).real
          {u | r < |lpNormOn p D' (normalizedRandomCuspForm k B u) - m|} ≤
        2 * Real.exp (-c * (k : ℝ) * L ^ (4 / p - 2) * r ^ 2) ∧
      (sphereProb (dimCuspForm k)).real
          {u | r ≤ |lpNormOn p D' (normalizedRandomCuspForm k B u) - m|} ≤
        2 * Real.exp (-c * (k : ℝ) * L ^ (4 / p - 2) * r ^ 2) :=
  ⟨1 / 106496, by norm_num,
    fun {_} hk hk12 hk14 {_} hB {_} hD'_m hD' {_} hL hsup {_} hp {_} hm {_} hr ↦
      ⟨by simpa only [neg_div] using
            lpNormOn_concentration_around_median_gt_le hk hk12 hk14 hB hD'_m hD' hL hsup hp hm
              hr.le,
       by simpa only [neg_div] using
            lpNormOn_concentration_around_median_ge_le hk hk12 hk14 hB hD'_m hD' hL hsup hp hm
              hr.le⟩⟩

/-- Explicit-constant expectation–median gap for `lpNormOn p D'` (`C = 654`, `L ≥ 0`). -/
theorem abs_expectation_lpNormOn_sub_median_le_explicit {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k)
    (hk14 : k ≠ 14) {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    {D' : Set ℍ} (hD'_meas : MeasurableSet D') (hD' : D' ⊆ ModularGroup.fd)
    {L : ℝ} (hL : 0 ≤ L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    {p : ℝ} (hp : 2 ≤ p) {m : ℝ}
    (hm : IsMedian (sphereProb (dimCuspForm k))
      (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) m) :
    |(∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)) - m| ≤
      654 * L ^ (1 - 2 / p) / Real.sqrt k :=
  abs_integral_sub_median_le_sphere hk hk12 hk14
    (lipschitzWith_lpNormOn_normalizedRandomCuspForm hB hD'_meas hD' hL hsup hp) hm

/-- Expectation–median gap for `lpNormOn p D'` (`cor:Exp_Med_diff`): there exists an
absolute constant `C > 0` such that `|E[‖h_k‖_{p, D'}] - m| ≤ C * L ^ (1 - 2 / p) / √k`. -/
theorem abs_expectation_lpNormOn_sub_median_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {D' : Set ℍ}, MeasurableSet D' → D' ⊆ ModularGroup.fd →
      ∀ {L : ℝ}, 0 ≤ L →
      (∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f) →
      ∀ {p : ℝ}, 2 ≤ p →
      ∀ {m : ℝ},
        IsMedian (sphereProb (dimCuspForm k))
          (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) m →
      |(∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)) - m| ≤
        C * L ^ (1 - 2 / p) / Real.sqrt k :=
  ⟨654, by norm_num, fun {_} hk hk12 hk14 {_} hB {_} hD'_m hD' {_} hL hsup {_} hp {_} hm ↦
    abs_expectation_lpNormOn_sub_median_le_explicit hk hk12 hk14 hB hD'_m hD' hL hsup hp hm⟩

end ConcentrationAndMedianMean

/-! ### 4. Exact $L^p$ Moment Identity (`lem:LpAsymp`) and Source-Formula Comparison -/

section LpAsymp

/-- Exact Fubini–Tonelli evaluation of the expected `p`-th moment of `normalizedRandomCuspForm`
over any finite-volume domain `D' ⊆ ℍ` (`1 ≤ dimCuspForm k`, `0 < p`). -/
theorem expectation_setIntegral_norm_rpow_eq {k : ℕ} (hN : 1 ≤ dimCuspForm k)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 0 < p)
    {D' : Set ℍ} (hD' : (volume : Measure ℍ) D' < ⊤) :
    ∫ u, (∫ z in D', ‖normalizedRandomCuspForm k B u z‖ ^ p ∂(volume : Measure ℍ))
        ∂sphereProb (dimCuspForm k) =
      (dimCuspForm k : ℝ) ^ (p / 2) *
        (Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
          Real.Gamma (p / 2 + (dimCuspForm k : ℝ))) *
        ∫ z in D', Real.sqrt (covarDiag k B z) ^ p ∂(volume : Measure ℍ) := by
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
  have : Fact ((volume : Measure ℍ) D' < ⊤) := ⟨hD'⟩
  have : Nonempty (Fin (dimCuspForm k)) := Fin.pos_iff_nonempty.mp hN
  have hN_pos : (0 : ℝ) < dimCuspForm k := Nat.cast_pos.mpr hN
  obtain ⟨C, _, hC⟩ := exists_bound_normalizedRandomCuspForm k B
  let μ₁ := sphereProb (dimCuspForm k)
  let μ₂ := (volume : Measure ℍ).restrict D'
  have hF_int : Integrable (fun q : SphereSample (dimCuspForm k) × ℍ ↦
      ‖normalizedRandomCuspForm k B q.1 q.2‖ ^ p) (μ₁.prod μ₂) := by
    refine Integrable.of_bound
      ((continuous_normalizedRandomCuspForm k B).norm.rpow_const
        fun _ ↦ Or.inr hp.le).aestronglyMeasurable
      (C ^ p) (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hC q.1 q.2) hp.le
  rw [MeasureTheory.integral_integral_swap hF_int]
  have hinner (z : ℍ) :
      ∫ u, ‖normalizedRandomCuspForm k B u z‖ ^ p ∂sphereProb (dimCuspForm k) =
        ((dimCuspForm k : ℝ) ^ (p / 2) *
          (Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
            Real.Gamma (p / 2 + (dimCuspForm k : ℝ)))) *
          Real.sqrt (covarDiag k B z) ^ p := by
    simp_rw [normalizedRandomCuspForm_apply]
    rw [ProbabilityTheory.integral_norm_sum_mul_rpow_complexSphereSample
      (fun j ↦ normalizedCuspForm k (B j) z) hp, Fintype.card_fin]
    have hsum : ∑ i, ‖normalizedCuspForm k (B i) z‖ ^ 2 =
        (dimCuspForm k : ℝ) * covarDiag k B z := by
      rw [covarDiag_eq_sum]; field_simp [hN_pos.ne']
    have hcov_pow : (covarDiag k B z) ^ (p / 2) = Real.sqrt (covarDiag k B z) ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (covarDiag_nonneg k B z)]
      congr 1; ring
    rw [hsum, Real.mul_rpow hN_pos.le (covarDiag_nonneg k B z), hcov_pow]
    ring
  rw [integral_congr_ae (ae_of_all _ hinner)]
  exact integral_const_mul _ _

/-- Sharp repaired exact $L^p$ moment formula (`lem:LpAsymp`): for `1 ≤ dimCuspForm k`,
`0 < p`, and any finite-volume `D' ⊆ ℍ`,
`(E[‖h_k‖_{p, D'} ^ p]) ^ (1 / p) = ‖√(covarDiag k B)‖_{p, D'} * √(dimCuspForm k) *
  (Γ(p / 2 + 1) * Γ(dimCuspForm k) / Γ(p / 2 + dimCuspForm k)) ^ (1 / p)`. -/
theorem rpow_expectation_lpNormOn_rpow_eq {k : ℕ} (hN : 1 ≤ dimCuspForm k)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 0 < p)
    {D' : Set ℍ} (hD' : (volume : Measure ℍ) D' < ⊤) :
    (∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ^ p
        ∂sphereProb (dimCuspForm k)) ^ (1 / p) =
      lpNormOn p D' (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
        Real.sqrt (dimCuspForm k) *
        (Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
          Real.Gamma (p / 2 + (dimCuspForm k : ℝ))) ^ (1 / p) := by
  have hN_pos : (0 : ℝ) < dimCuspForm k := Nat.cast_pos.mpr hN
  have hlhs_congr (u : SphereSample (dimCuspForm k)) :
      lpNormOn p D' (normalizedRandomCuspForm k B u) ^ p =
        ∫ z in D', ‖normalizedRandomCuspForm k B u z‖ ^ p ∂(volume : Measure ℍ) := by
    rw [lpNormOn_def, ← Real.rpow_mul (MeasureTheory.setIntegral_nonneg_of_ae_restrict
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  simp_rw [hlhs_congr]
  rw [expectation_setIntegral_norm_rpow_eq hN B hp hD']
  have hG_pos : 0 < Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
      Real.Gamma (p / 2 + (dimCuspForm k : ℝ)) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hN_pos))
      (Real.Gamma_pos_of_pos (by positivity))
  have hint_nn : 0 ≤ ∫ z in D', Real.sqrt (covarDiag k B z) ^ p ∂(volume : Measure ℍ) :=
    MeasureTheory.setIntegral_nonneg_of_ae_restrict
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hcov_norm : (∫ z in D', Real.sqrt (covarDiag k B z) ^ p ∂(volume : Measure ℍ)) ^ (1 / p) =
      lpNormOn p D' (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) := by
    rw [lpNormOn_def]
    congr 1
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hN_sqrt : ((dimCuspForm k : ℝ) ^ (p / 2)) ^ (1 / p) = Real.sqrt (dimCuspForm k) := by
    rw [← Real.rpow_mul hN_pos.le, show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp.ne'],
      ← Real.sqrt_eq_rpow]
  rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hN_pos.le _) hG_pos.le) hint_nn,
    Real.mul_rpow (Real.rpow_nonneg hN_pos.le _) hG_pos.le, hN_sqrt, hcov_norm]
  ring

/-- Specialization of `rpow_expectation_lpNormOn_rpow_eq` to any subset `D' ⊆ ModularGroup.fd`. -/
theorem rpow_expectation_lpNormOn_rpow_eq_of_subset_fd {k : ℕ} (hN : 1 ≤ dimCuspForm k)
    (B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)) {p : ℝ} (hp : 0 < p)
    {D' : Set ℍ} (hD' : D' ⊆ ModularGroup.fd) :
    (∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ^ p
        ∂sphereProb (dimCuspForm k)) ^ (1 / p) =
      lpNormOn p D' (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
        Real.sqrt (dimCuspForm k) *
        (Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
          Real.Gamma (p / 2 + (dimCuspForm k : ℝ))) ^ (1 / p) :=
  rpow_expectation_lpNormOn_rpow_eq hN B hp
    (lt_of_le_of_lt (measure_mono hD') ModularGroup.volume_fd_lt_top)

/-- Genuine-carrier comparison at `p = 2` on `ModularGroup.fd`: for every even `k ≥ 12` (`k ≠ 14`)
and Petersson ONB `B`, Parseval gives `(E[‖h_k‖_{2, fd} ^ 2]) ^ (1 / 2) = 1` and
`‖√(covarDiag k B)‖_{2, fd} = 1`, whereas the literal `Γ((2N - 1)/2) / Γ((2 + 2N - 1)/2)`
expression evaluates to `√(2N / (2N - 1)) ≠ 1`. -/
theorem lpAsymp_unrepaired_gamma_ne_at_two {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k) (hk14 : k ≠ 14)
    {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B) :
    (∫ u, lpNormOn 2 ModularGroup.fd (normalizedRandomCuspForm k B u) ^ (2 : ℝ)
        ∂sphereProb (dimCuspForm k)) ^ (1 / (2 : ℝ)) = 1 ∧
      lpNormOn 2 ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) = 1 ∧
      (∫ u, lpNormOn 2 ModularGroup.fd (normalizedRandomCuspForm k B u) ^ (2 : ℝ)
          ∂sphereProb (dimCuspForm k)) ^ (1 / (2 : ℝ)) ≠
        lpNormOn 2 ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
          Real.sqrt (dimCuspForm k) *
          (Real.Gamma ((2 : ℝ) / 2 + 1) * Real.Gamma ((2 * (dimCuspForm k : ℝ) - 1) / 2) /
            Real.Gamma (((2 : ℝ) + 2 * (dimCuspForm k : ℝ) - 1) / 2)) ^ (1 / (2 : ℝ)) := by
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
  have hN1 : (1 : ℝ) ≤ dimCuspForm k := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < dimCuspForm k := by linarith
  have hunit (u : SphereSample (dimCuspForm k)) :
      lpNormOn 2 ModularGroup.fd (normalizedRandomCuspForm k B u) = 1 := by
    rw [normalizedRandomCuspForm_def, lpNormOn_normalizedCuspForm_eq_peterssonNorm_at_two,
      peterssonNorm_randomCuspForm_eq_one hB u]
  have hlhs : (∫ u, lpNormOn 2 ModularGroup.fd (normalizedRandomCuspForm k B u) ^ (2 : ℝ)
      ∂sphereProb (dimCuspForm k)) ^ (1 / (2 : ℝ)) = 1 := by
    simp_rw [hunit, Real.one_rpow, integral_const, probReal_univ, one_smul, Real.one_rpow]
  have hrep := rpow_expectation_lpNormOn_rpow_eq_of_subset_fd hN B zero_lt_two Subset.rfl
  have hG_rep : Real.sqrt (dimCuspForm k) *
      (Real.Gamma ((2 : ℝ) / 2 + 1) * Real.Gamma (dimCuspForm k) /
        Real.Gamma ((2 : ℝ) / 2 + (dimCuspForm k : ℝ))) ^ (1 / (2 : ℝ)) = 1 := by
    have hratio : Real.Gamma ((2 : ℝ) / 2 + 1) * Real.Gamma (dimCuspForm k) /
        Real.Gamma ((2 : ℝ) / 2 + (dimCuspForm k : ℝ)) = 1 / (dimCuspForm k : ℝ) := by
      rw [show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, one_mul,
        show (2 : ℝ) / 2 + (dimCuspForm k : ℝ) = (dimCuspForm k : ℝ) + 1 by ring,
        Real.Gamma_add_one hN_pos.ne']
      field_simp [(Real.Gamma_pos_of_pos hN_pos).ne', hN_pos.ne']
    rw [hratio, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hN_pos).ne']
  have hcov1 : lpNormOn 2 ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) = 1 := by
    rw [hlhs, mul_assoc, hG_rep, mul_one] at hrep
    exact hrep.symm
  refine ⟨hlhs, hcov1, ?_⟩
  rw [hlhs, hcov1, one_mul]
  set a : ℝ := (2 * (dimCuspForm k : ℝ) - 1) / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith
  have hshift : ((2 : ℝ) + 2 * (dimCuspForm k : ℝ) - 1) / 2 = a + 1 := by dsimp [a]; ring
  have hunrep_ratio : Real.Gamma ((2 : ℝ) / 2 + 1) * Real.Gamma a / Real.Gamma (a + 1) =
      1 / a := by
    rw [show (2 : ℝ) / 2 + 1 = 2 by norm_num, Real.Gamma_two, one_mul,
      Real.Gamma_add_one ha_pos.ne']
    field_simp [(Real.Gamma_pos_of_pos ha_pos).ne', ha_pos.ne']
  rw [hshift, hunrep_ratio, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hN_pos.le, mul_one_div]
  have hgt1 : 1 < (dimCuspForm k : ℝ) / a := (one_lt_div ha_pos).mpr (by dsimp [a]; linarith)
  have hsqrt_gt : 1 < Real.sqrt ((dimCuspForm k : ℝ) / a) := by
    rwa [Real.lt_sqrt zero_le_one, one_pow]
  exact hsqrt_gt.ne

end LpAsymp

/-! ### 5. $L^p$ Moment-to-Median Distance (`lem:Distance`) -/

section MomentMedianDistance

private lemma median_nonneg_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {m : ℝ} (hm : IsMedian μ f m) :
    0 ≤ m := by
  rw [isMedian_iff] at hm
  by_contra hlt
  push Not at hlt
  have hemp : {ω : Ω | f ω ≤ m} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hlt.trans_le (hf ω)
  rw [hemp, measureReal_empty] at hm
  linarith [hm.1]

/-- Stirling upper bound `(2 * Γ(p / 2 + 1)) ^ (1 / p) ≤ 3 * √p` for all `p ≥ 2`. -/
theorem rpow_two_mul_gamma_half_add_one_le {p : ℝ} (hp : 2 ≤ p) :
    (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) ≤ 3 * Real.sqrt p := by
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / 2
  have hq1 : 1 ≤ q := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith
  have hG_rec : Real.Gamma (p / 2 + 1) = q * Real.Gamma q := Real.Gamma_add_one hq0.ne'
  have hst := (Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp hq0).le
  have hsqrt2pi : Real.sqrt (2 * Real.pi) ≤ 3 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hq_exp : q ^ (1 / 2 : ℝ) * Real.exp (-q) ≤ 1 := by
    have hsq_le : q ^ (1 / 2 : ℝ) ≤ q := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left hq0.le]
      nlinarith
    have hle_exp : q ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
    calc
      q ^ (1 / 2 : ℝ) * Real.exp (-q)
          ≤ Real.exp q * Real.exp (-q) :=
            mul_le_mul_of_nonneg_right (hsq_le.trans hle_exp) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp12 : Real.exp (1 / (12 * q)) ≤ 3 := by
    have hle1 : 1 / (12 * q) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact (Real.exp_le_exp.mpr hle1).trans (by linarith [Real.exp_one_lt_d9])
  have hq_pow : q * q ^ (q - 1 / 2) = q ^ (1 / 2 : ℝ) * q ^ q := by
    calc
      q * q ^ (q - 1 / 2) = q ^ (1 : ℝ) * q ^ (q - 1 / 2) := by rw [Real.rpow_one]
      _ = q ^ (1 + (q - 1 / 2)) := (Real.rpow_add hq0 _ _).symm
      _ = q ^ (1 / 2 + q) := by congr 1; ring
      _ = q ^ (1 / 2 : ℝ) * q ^ q := Real.rpow_add hq0 _ _
  have h2G_le : 2 * Real.Gamma (p / 2 + 1) ≤ (9 * p) ^ (p / 2) := by
    calc
      2 * Real.Gamma (p / 2 + 1)
          = 2 * (q * Real.Gamma q) := by rw [hG_rec]
      _ ≤ 2 * (q * (Real.sqrt (2 * Real.pi) * q ^ (q - 1 / 2) * Real.exp (-q) *
            Real.exp (1 / (12 * q)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst hq0.le) zero_le_two
      _ = 2 * Real.sqrt (2 * Real.pi) * (q ^ (1 / 2 : ℝ) * Real.exp (-q)) *
            Real.exp (1 / (12 * q)) * q ^ q := by
            calc
              2 * (q * (Real.sqrt (2 * Real.pi) * q ^ (q - 1 / 2) * Real.exp (-q) *
                  Real.exp (1 / (12 * q))))
                  = 2 * Real.sqrt (2 * Real.pi) * (q * q ^ (q - 1 / 2)) * Real.exp (-q) *
                      Real.exp (1 / (12 * q)) := by ring
              _ = 2 * Real.sqrt (2 * Real.pi) * (q ^ (1 / 2 : ℝ) * Real.exp (-q)) *
                    Real.exp (1 / (12 * q)) * q ^ q := by rw [hq_pow]; ring
      _ ≤ (2 * 3 * 1 * 3) * q ^ q := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hq0.le _)
            have h1 : 2 * Real.sqrt (2 * Real.pi) ≤ 2 * 3 := by linarith
            have h2 : 2 * Real.sqrt (2 * Real.pi) * (q ^ (1 / 2 : ℝ) * Real.exp (-q)) ≤
                2 * 3 * 1 :=
              mul_le_mul h1 hq_exp (by positivity) (by norm_num)
            exact mul_le_mul h2 hexp12 (Real.exp_pos _).le (by norm_num)
      _ = (18 : ℝ) ^ (1 : ℝ) * q ^ q := by rw [Real.rpow_one]; norm_num
      _ ≤ (18 : ℝ) ^ q * q ^ q :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1) (Real.rpow_nonneg hq0.le _)
      _ = (18 * q) ^ q := (Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 18) hq0.le).symm
      _ = (9 * p) ^ (p / 2) := by dsimp [q]; congr 1; ring
  have hpow := Real.rpow_le_rpow
    (mul_nonneg zero_le_two (Real.Gamma_pos_of_pos (by positivity)).le)
    h2G_le (one_div_nonneg.mpr hp0.le)
  rw [← Real.rpow_mul (by positivity), show (p / 2) * (1 / p) = 1 / 2 by field_simp [hp0.ne'],
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
    show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hpow
  exact hpow

/-- Explicit-constant $L^p$ moment-to-median bound (`C = 981`). -/
theorem abs_lpNormOn_moment_sub_median_le_explicit {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k)
    (hk14 : k ≠ 14) {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    {D' : Set ℍ} (hD'_meas : MeasurableSet D') (hD' : D' ⊆ ModularGroup.fd)
    {L : ℝ} (hL : 0 ≤ L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    {p : ℝ} (hp : 2 ≤ p) {m : ℝ}
    (hm : IsMedian (sphereProb (dimCuspForm k))
      (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) m) :
    |(∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ^ p
          ∂sphereProb (dimCuspForm k)) ^ (1 / p) - m| ≤
      981 * L ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k := by
  have hp0 : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) :=
    nontrivial_sphereSpace hN
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
  let f : SphereSample (dimCuspForm k) → ℝ :=
    fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)
  have hf_nn (u : SphereSample (dimCuspForm k)) : 0 ≤ f u := lpNormOn_nonneg _ _ _
  have hm_nn : 0 ≤ m := median_nonneg_of_nonneg hf_nn hm
  let L_lip : ℝ≥0 := ⟨L ^ (1 - 2 / p), Real.rpow_nonneg hL _⟩
  have hcoe : (L_lip : ℝ) = L ^ (1 - 2 / p) := rfl
  have hlip : LipschitzWith L_lip f :=
    lipschitzWith_lpNormOn_normalizedRandomCuspForm hB hD'_meas hD' hL hsup hp
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ≥0) ≤ L_lip) with hL0 | hL_pos
  · rw [← hL0] at hlip
    have hconst : ∀ u, f u = m := eq_median_of_lipschitzWith_zero hlip hm
    have hlhs : (∫ u, f u ^ p ∂sphereProb (dimCuspForm k)) ^ (1 / p) = m := by
      simp_rw [hconst]
      rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul hm_nn,
        mul_one_div_cancel hp0.ne', Real.rpow_one]
    change |(∫ u, f u ^ p ∂sphereProb (dimCuspForm k)) ^ (1 / p) - m| ≤ _
    rw [hlhs, sub_self, abs_zero]
    positivity
  · have htr :=
      abs_rpow_integral_abs_rpow_sub_abs_median_le_of_lipschitzWith_uniformSphereMeasure
        hL_pos hlip hm (by linarith : 1 ≤ p)
    have habs_f : (∫ u, |f u| ^ p ∂sphereProb (dimCuspForm k)) =
        ∫ u, f u ^ p ∂sphereProb (dimCuspForm k) := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (hf_nn u)]
    rw [habs_f, abs_of_nonneg hm_nn] at htr
    have hdf := div_13_le_finrank_sphereSpace hk hk12 hk14
    have hrad : Real.sqrt (8192 /
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ)) ≤
        327 / Real.sqrt k := by
      have hdiv : 8192 /
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ) ≤
          327 ^ 2 / (k : ℝ) := by
        calc
          8192 /
              (Module.finrank ℝ
                (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ)
              ≤ 8192 / ((k : ℝ) / 13) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hdf
          _ = 106496 / (k : ℝ) := by ring
          _ ≤ 327 ^ 2 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) hk_pos.le
      calc
        Real.sqrt (8192 /
            (Module.finrank ℝ
              (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ))
            ≤ Real.sqrt (327 ^ 2 / (k : ℝ)) := Real.sqrt_le_sqrt hdiv
        _ = 327 / Real.sqrt k := by
              rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    have hgamma := rpow_two_mul_gamma_half_add_one_le hp
    calc
      |(∫ u, f u ^ p ∂sphereProb (dimCuspForm k)) ^ (1 / p) - m|
          ≤ (2 * Real.Gamma (p / 2 + 1)) ^ (1 / p) *
              ((L_lip : ℝ) * Real.sqrt (8192 /
                (Module.finrank ℝ
                  (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ))) := htr
      _ ≤ (3 * Real.sqrt p) * ((L_lip : ℝ) * (327 / Real.sqrt k)) :=
            mul_le_mul hgamma (mul_le_mul_of_nonneg_left hrad L_lip.coe_nonneg)
              (by positivity) (by positivity)
      _ = 981 * L ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k := by rw [hcoe]; ring

/-- $L^p$ moment-to-median comparison (`lem:Distance`): there exists an absolute constant
`C > 0` such that `|(E[‖h_k‖_{p, D'} ^ p]) ^ (1 / p) - m| ≤ C * L ^ (1 - 2 / p) * √p / √k`. -/
theorem abs_lpNormOn_moment_sub_median_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {D' : Set ℍ}, MeasurableSet D' → D' ⊆ ModularGroup.fd →
      ∀ {L : ℝ}, 0 ≤ L →
      (∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f) →
      ∀ {p : ℝ}, 2 ≤ p →
      ∀ {m : ℝ},
        IsMedian (sphereProb (dimCuspForm k))
          (fun u ↦ lpNormOn p D' (normalizedRandomCuspForm k B u)) m →
      |(∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ^ p
            ∂sphereProb (dimCuspForm k)) ^ (1 / p) - m| ≤
        C * L ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k :=
  ⟨981, by norm_num, fun {_} hk hk12 hk14 {_} hB {_} hD'_m hD' {_} hL hsup {_} hp {_} hm ↦
    abs_lpNormOn_moment_sub_median_le_explicit hk hk12 hk14 hB hD'_m hD' hL hsup hp hm⟩

end MomentMedianDistance

/-! ### 6. Expected $L^p$ Norm Asymptotics (`thm:expectationlpnorm`) -/

section ExpectationLpNormAsymptotics

/-- General `(D', L)` expected $L^p$ norm asymptotic (`C = 1635`) combining median–mean
concentration, `rpow_expectation_lpNormOn_rpow_eq`, and `abs_lpNormOn_moment_sub_median_le`. -/
theorem thm_expectation_lpNorm_of_sup_bound {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k)
    (hk14 : k ≠ 14) {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    {D' : Set ℍ} (hD'_meas : MeasurableSet D') (hD' : D' ⊆ ModularGroup.fd)
    {L : ℝ} (hL : 0 ≤ L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    {p : ℝ} (hp : 2 ≤ p) :
    |(∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)) -
        lpNormOn p D' (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
          Real.sqrt (dimCuspForm k) *
          (Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
            Real.Gamma (p / 2 + (dimCuspForm k : ℝ))) ^ (1 / p)| ≤
      1635 * L ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k := by
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : IsProbabilityMeasure (sphereProb (dimCuspForm k)) := isProbabilityMeasure_sphereProb hN
  obtain ⟨m, hm⟩ := exists_isMedian (sphereProb (dimCuspForm k))
    (measurable_lpNormOn_normalizedRandomCuspForm k B p D')
  have h1 := abs_expectation_lpNormOn_sub_median_le_explicit hk hk12 hk14 hB hD'_meas hD' hL hsup
    hp hm
  have h2 := abs_lpNormOn_moment_sub_median_le_explicit hk hk12 hk14 hB hD'_meas hD' hL hsup hp hm
  rw [rpow_expectation_lpNormOn_rpow_eq_of_subset_fd hN B (by linarith) hD'] at h2
  have h1' : 654 * L ^ (1 - 2 / p) / Real.sqrt k ≤
      654 * L ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k := by
    have hsqrt_p : 1 ≤ Real.sqrt p := by
      rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg k)
    calc
      654 * L ^ (1 - 2 / p) = 654 * L ^ (1 - 2 / p) * 1 := (mul_one _).symm
      _ ≤ 654 * L ^ (1 - 2 / p) * Real.sqrt p :=
            mul_le_mul_of_nonneg_left hsqrt_p (mul_nonneg (by norm_num) (Real.rpow_nonneg hL _))
  set E := ∫ u, lpNormOn p D' (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)
  set A := lpNormOn p D' (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
    Real.sqrt (dimCuspForm k) *
    (Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
      Real.Gamma (p / 2 + (dimCuspForm k : ℝ))) ^ (1 / p)
  have htri : |E - A| ≤ |E - m| + |A - m| := by
    rw [show E - A = (E - m) - (A - m) by ring]
    exact abs_sub _ _
  calc
    |E - A| ≤ |E - m| + |A - m| := htri
    _ ≤ 654 * L ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k +
          981 * L ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k := add_le_add (h1.trans h1') h2
    _ = 1635 * L ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k := by ring

/-- Rudnick's uniform supremum-to-$L^2$ bound on `fdTrunc Y` (`k ≥ 4`):
`supNormOn (fdTrunc Y) (normalizedCuspForm k f) ≤ (8 * √Y * √k) * peterssonNorm f`. -/
theorem supNormOn_fdTrunc_normalizedCuspForm_le {k : ℕ} (hk : 4 ≤ k) (Y : ℝ)
    (f : CuspForm 𝒮ℒ (k : ℤ)) :
    supNormOn (fdTrunc Y) (normalizedCuspForm k f) ≤
      (8 * Real.sqrt Y * Real.sqrt k) * peterssonNorm f := by
  refine supNormOn_normalizedCuspForm_le (by positivity [peterssonNorm_nonneg f])
    fun z hz ↦ ?_
  rw [norm_normalizedCuspForm, peterssonNorm_def, peterssonNormSq_def]
  rw [fdTrunc_eq_truncatedFundamentalDomain] at hz
  exact CuspForm.norm_weighted_le_of_mem_truncatedFundamentalDomain hk f hz

/-- Compact-subdomain supremum-to-$L^2$ bound (`eq:Lbd1`): for every compact
`K ⊆ ModularGroup.fd`, there exists `C_K ≥ 1` such that for all `k ≥ 4` and all cusp forms `f`,
`supNormOn K (normalizedCuspForm k f) ≤ (C_K * √k) * peterssonNorm f`. -/
theorem supNormOn_compact_normalizedCuspForm_le {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) :
    ∃ C_K : ℝ, 1 ≤ C_K ∧
      ∀ {k : ℕ}, 4 ≤ k → ∀ f : CuspForm 𝒮ℒ (k : ℤ),
        supNormOn K (normalizedCuspForm k f) ≤ (C_K * Real.sqrt k) * peterssonNorm f := by
  obtain ⟨Y, hY2, hKY⟩ := subset_fdTrunc_of_isCompact hK hK_fd
  have h1Y : 1 ≤ 8 * Real.sqrt Y := by
    have : 1 ≤ Real.sqrt Y := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    linarith
  refine ⟨8 * Real.sqrt Y, h1Y, fun hk f ↦ ?_⟩
  exact (supNormOn_mono_normalizedCuspForm f hKY).trans
    (supNormOn_fdTrunc_normalizedCuspForm_le hk Y f)

/-- Expected $L^p$ norm asymptotic on compact subdomains (`thm:expectationlpnorm` i):
for every compact `K ⊆ ModularGroup.fd`, there exists `C_K > 0` depending only on `K` such that
for all even `k ≥ 12` (`k ≠ 14`), Petersson ONBs `B`, and `p ≥ 2`, the expected $L^p$ norm on `K`
agrees with the Gamma-weighted covariance $L^p$ norm up to `C_K * √p / k ^ (1 / p)`. -/
theorem thm_expectation_lpNorm_compact {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      |(∫ u, lpNormOn p K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)) -
          lpNormOn p K (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
            Real.sqrt (dimCuspForm k) *
            (Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
              Real.Gamma (p / 2 + (dimCuspForm k : ℝ))) ^ (1 / p)| ≤
        C_K * Real.sqrt p / (k : ℝ) ^ (1 / p) := by
  obtain ⟨A, hA1, hsupK⟩ := supNormOn_compact_normalizedCuspForm_le hK hK_fd
  have hA_pos : 0 < A := by linarith
  refine ⟨1635 * A, by positivity, fun {k} hk hk12 hk14 {B} hB {p} hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hbd := thm_expectation_lpNorm_of_sup_bound hk hk12 hk14 hB hK.measurableSet hK_fd
    (by positivity : 0 ≤ A * Real.sqrt k) (hsupK (by omega)) hp
  refine hbd.trans ?_
  have hexp_nn : 0 ≤ 1 - 2 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  have hexp_le1 : 1 - 2 / p ≤ 1 := sub_le_self 1 (by positivity)
  have hA_rpow : A ^ (1 - 2 / p) ≤ A := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hA1 hexp_le1
  have hk_rpow : (Real.sqrt k) ^ (1 - 2 / p) / Real.sqrt k = ((k : ℝ) ^ (1 / p))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk_pos.le, ← Real.rpow_sub hk_pos,
      ← Real.rpow_neg hk_pos.le]
    congr 1; ring
  calc
    1635 * (A * Real.sqrt k) ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k
        = 1635 * A ^ (1 - 2 / p) * Real.sqrt p *
            ((Real.sqrt k) ^ (1 - 2 / p) / Real.sqrt k) := by
          rw [Real.mul_rpow hA_pos.le (Real.sqrt_nonneg k)]; ring
    _ = 1635 * A ^ (1 - 2 / p) * Real.sqrt p / (k : ℝ) ^ (1 / p) := by
          rw [hk_rpow, ← div_eq_mul_inv]
    _ ≤ (1635 * A) * Real.sqrt p / (k : ℝ) ^ (1 / p) := by
          gcongr

/-- Global expected $L^p$ norm asymptotic on `ModularGroup.fd` (`thm:expectationlpnorm` ii),
parameterized by a global $O(k^{3/4})$ supremum-to-$L^2$ constant `C_S > 0`. -/
theorem thm_expectation_lpNorm_global_of_sup_bound {C_S : ℝ} (hC_S : 0 < C_S) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      (∀ f : CuspForm 𝒮ℒ (k : ℤ),
        supNormOn ModularGroup.fd (normalizedCuspForm k f) ≤
          C_S * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f) →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {p : ℝ}, 2 ≤ p →
      |(∫ u, lpNormOn p ModularGroup.fd (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k)) -
        lpNormOn p ModularGroup.fd (fun z ↦ (Real.sqrt (covarDiag k B z) : ℂ)) *
          Real.sqrt (dimCuspForm k) *
          (Real.Gamma (p / 2 + 1) * Real.Gamma (dimCuspForm k) /
            Real.Gamma (p / 2 + (dimCuspForm k : ℝ))) ^ (1 / p)| ≤
        C * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * Real.sqrt p := by
  let M : ℝ := max C_S 1
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨1635 * M, by positivity, fun {k} hk hk12 hk14 hSteiner {B} hB {p} hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hbd := thm_expectation_lpNorm_of_sup_bound hk hk12 hk14 hB
    ModularGroup.isClosed_fd.measurableSet Subset.rfl
    (by positivity : 0 ≤ C_S * (k : ℝ) ^ (3 / 4 : ℝ)) hSteiner hp
  refine hbd.trans ?_
  have hexp_nn : 0 ≤ 1 - 2 / p := by
    rw [sub_nonneg, div_le_one hp0]; exact hp
  have hexp_le1 : 1 - 2 / p ≤ 1 := sub_le_self 1 (by positivity)
  have hCS_rpow : C_S ^ (1 - 2 / p) ≤ M := by
    calc
      C_S ^ (1 - 2 / p) ≤ M ^ (1 - 2 / p) :=
        Real.rpow_le_rpow hC_S.le (le_max_left _ _) hexp_nn
      _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 hexp_le1
      _ = M := Real.rpow_one M
  have hk_rpow : ((k : ℝ) ^ (3 / 4 : ℝ)) ^ (1 - 2 / p) / Real.sqrt k =
      (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk_pos.le, ← Real.rpow_sub hk_pos]
    congr 1; ring
  calc
    1635 * (C_S * (k : ℝ) ^ (3 / 4 : ℝ)) ^ (1 - 2 / p) * Real.sqrt p / Real.sqrt k
        = 1635 * C_S ^ (1 - 2 / p) *
            (((k : ℝ) ^ (3 / 4 : ℝ)) ^ (1 - 2 / p) / Real.sqrt k) * Real.sqrt p := by
          rw [Real.mul_rpow hC_S.le (Real.rpow_nonneg hk_pos.le _)]; ring
    _ = 1635 * C_S ^ (1 - 2 / p) * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * Real.sqrt p := by
          rw [hk_rpow]
    _ ≤ (1635 * M) * (k : ℝ) ^ (1 / 4 - 3 / (2 * p)) * Real.sqrt p := by
          gcongr

end ExpectationLpNormAsymptotics

/-! ### 7. Compact and Global Supremum Concentration Around the Median -/

section SupremumConcentration

/-- General `(D', L)` median–mean gap and sub-Gaussian tail concentration for `supNormOn D'`. -/
theorem supNormOn_concentration_of_sup_bound {k : ℕ} (hk : Even k) (hk12 : 12 ≤ k)
    (hk14 : k ≠ 14) {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)} (hB : IsPeterssonONB B)
    {D' : Set ℍ} {L : ℝ} (hL : 0 < L)
    (hsup : ∀ f : CuspForm 𝒮ℒ (k : ℤ), supNormOn D' (normalizedCuspForm k f) ≤ L * peterssonNorm f)
    {μ_k : ℝ}
    (hm : IsMedian (sphereProb (dimCuspForm k))
      (fun u ↦ supNormOn D' (normalizedRandomCuspForm k B u)) μ_k) :
    |(∫ u, supNormOn D' (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)) - μ_k| ≤
        654 * L / Real.sqrt k ∧
      ∀ {r : ℝ}, 0 ≤ r →
        (sphereProb (dimCuspForm k)).real
            {u | r ≤ |supNormOn D' (normalizedRandomCuspForm k B u) - μ_k|} ≤
          2 * Real.exp (-(1 / 106496 : ℝ) * (k : ℝ) * r ^ 2 / L ^ 2) := by
  have hN : 1 ≤ dimCuspForm k := (dimCuspForm_pos_iff hk).mpr ⟨hk12, hk14⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) :=
    nontrivial_sphereSpace hN
  let L_lip : ℝ≥0 := ⟨L, hL.le⟩
  have hL_pos : 0 < L_lip := NNReal.coe_pos.mp hL
  have hlip := lipschitzWith_supNormOn_normalizedRandomCuspForm hB hL.le hsup
  refine ⟨abs_integral_sub_median_le_sphere hk hk12 hk14 hlip hm, fun {r} hr ↦ ?_⟩
  have hconc := uniformSphereMeasure_abs_sub_median_ge_le_of_lipschitzWith hL_pos hlip hm hr
  refine hconc.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hcoe : (L_lip : ℝ) = L := rfl
  rw [hcoe]
  have hdf := div_13_le_finrank_sphereSpace hk hk12 hk14
  have hnn : 0 ≤ r ^ 2 / L ^ 2 := div_nonneg (sq_nonneg r) (sq_nonneg L)
  have hmul := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hdf (by norm_num : (0 : ℝ) ≤ 8192)) hnn
  linarith [show -(1 / 8192 : ℝ) *
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ) *
      r ^ 2 / L ^ 2 =
    -((Module.finrank ℝ (EuclideanSpace ℝ (Fin (dimCuspForm k) ⊕ Fin (dimCuspForm k))) : ℝ) /
      8192 * (r ^ 2 / L ^ 2)) by ring,
    show -(1 / 106496 : ℝ) * (k : ℝ) * r ^ 2 / L ^ 2 =
      -(((k : ℝ) / 13) / 8192 * (r ^ 2 / L ^ 2)) by ring]

/-- Supremum median–mean gap and exponential concentration on compact sets
(`thm:mean mag exp conc` ii): for any compact `K ⊆ ModularGroup.fd`, there exist constants
`C_K > 0` and `c_K > 0` depending only on `K` such that `|E[M_k] - μ_k| ≤ C_K` and
`P(|M_k - μ_k| > r) ≤ 2 * exp (-c_K * r ^ 2)` for all `r > 0`. -/
theorem thm_compact_sup_concentration {K : Set ℍ} (hK : IsCompact K)
    (hK_fd : K ⊆ ModularGroup.fd) :
    ∃ C_K c_K : ℝ, 0 < C_K ∧ 0 < c_K ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {μ_k : ℝ},
        IsMedian (sphereProb (dimCuspForm k))
          (fun u ↦ supNormOn K (normalizedRandomCuspForm k B u)) μ_k →
      |(∫ u, supNormOn K (normalizedRandomCuspForm k B u) ∂sphereProb (dimCuspForm k)) - μ_k| ≤
          C_K ∧
        ∀ {r : ℝ}, 0 < r →
          (sphereProb (dimCuspForm k)).real
              {u | r < |supNormOn K (normalizedRandomCuspForm k B u) - μ_k|} ≤
            2 * Real.exp (-c_K * r ^ 2) := by
  obtain ⟨A, hA1, hsupK⟩ := supNormOn_compact_normalizedCuspForm_le hK hK_fd
  have hA_pos : 0 < A := by linarith
  refine ⟨654 * A, 1 / (106496 * A ^ 2), by positivity, by positivity,
    fun {k} hk hk12 hk14 {B} hB {μ_k} hm ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrt_k : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  obtain ⟨hgap, htail⟩ := supNormOn_concentration_of_sup_bound hk hk12 hk14 hB
    (mul_pos hA_pos hsqrt_k) (hsupK (by omega)) hm
  refine ⟨hgap.trans_eq ?_, fun {r} hr ↦ ?_⟩
  · field_simp [hsqrt_k.ne']
  · refine (measureReal_mono
      (s₁ := {u | r < |supNormOn K (normalizedRandomCuspForm k B u) - μ_k|})
      (s₂ := {u | r ≤ |supNormOn K (normalizedRandomCuspForm k B u) - μ_k|})
      fun _ hu ↦ le_of_lt (Set.mem_ofPred_eq.mp hu)).trans ((htail hr.le).trans_eq ?_)
    congr 2
    rw [mul_pow, Real.sq_sqrt hk_pos.le]
    field_simp [hA_pos.ne', hk_pos.ne']

/-- Global supremum median–mean gap and exponential concentration on `ModularGroup.fd`
(`thm:sup bnd glob` ii), parameterized by a global $O(k^{3/4})$ supremum-to-$L^2$ constant
`C_S > 0`. -/
theorem thm_global_sup_concentration_of_sup_bound {C_S : ℝ} (hC_S : 0 < C_S) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {k : ℕ}, Even k → 12 ≤ k → k ≠ 14 →
      (∀ f : CuspForm 𝒮ℒ (k : ℤ),
        supNormOn ModularGroup.fd (normalizedCuspForm k f) ≤
          C_S * (k : ℝ) ^ (3 / 4 : ℝ) * peterssonNorm f) →
      ∀ {B : Fin (dimCuspForm k) → CuspForm 𝒮ℒ (k : ℤ)}, IsPeterssonONB B →
      ∀ {μ_g : ℝ},
        IsMedian (sphereProb (dimCuspForm k))
          (fun u ↦ supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)) μ_g →
      |(∫ u, supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u)
          ∂sphereProb (dimCuspForm k)) - μ_g| ≤ C * (k : ℝ) ^ (1 / 4 : ℝ) ∧
        ∀ {r : ℝ}, 0 < r →
          (sphereProb (dimCuspForm k)).real
              {u | r < |supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u) - μ_g|} ≤
            2 * Real.exp (-c * r ^ 2 / Real.sqrt k) := by
  refine ⟨654 * C_S, 1 / (106496 * C_S ^ 2), by positivity, by positivity,
    fun {k} hk hk12 hk14 hSteiner {B} hB {μ_g} hm ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk34 : 0 < (k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  obtain ⟨hgap, htail⟩ := supNormOn_concentration_of_sup_bound hk hk12 hk14 hB
    (mul_pos hC_S hk34) hSteiner hm
  refine ⟨hgap.trans_eq ?_, fun {r} hr ↦ ?_⟩
  · rw [Real.sqrt_eq_rpow,
      show 654 * (C_S * (k : ℝ) ^ (3 / 4 : ℝ)) / (k : ℝ) ^ (1 / 2 : ℝ) =
        654 * C_S * ((k : ℝ) ^ (3 / 4 : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ)) by ring,
      ← Real.rpow_sub hk_pos]
    congr 2; norm_num
  · refine (measureReal_mono
      (s₁ := {u | r < |supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u) - μ_g|})
      (s₂ := {u | r ≤ |supNormOn ModularGroup.fd (normalizedRandomCuspForm k B u) - μ_g|})
      fun _ hu ↦ le_of_lt (Set.mem_ofPred_eq.mp hu)).trans ((htail hr.le).trans_eq ?_)
    congr 2
    have hsq : ((k : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (k : ℝ) * Real.sqrt k := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le,
        show (3 / 4 : ℝ) * (2 : ℕ) = (1 : ℝ) + 1 / 2 by push_cast; ring,
        Real.rpow_add hk_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [mul_pow, hsq]
    field_simp [hC_S.ne', hk_pos.ne', (Real.sqrt_pos.mpr hk_pos).ne']

end SupremumConcentration

end Papers.arxiv_2508_16813
