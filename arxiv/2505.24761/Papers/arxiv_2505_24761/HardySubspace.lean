module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On Strong Markushevich bases
   $\{t^{\lambda_n}\}_{n=1}^{\infty}$ in their closed span in $L^2 (0, 1)$ and characterizing a
   subspace of $H^2 (\mathbb{D})$", arXiv:2505.24761, https://arxiv.org/abs/2505.24761. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24761.Biorthogonal

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Characterization of the Lacunary Hardy Subspace $H^2(\mathbb{D}, \Lambda)$

Proves the radial $L^2(0, 1)$ membership lemma (`Lemma \ref{L2}`) together with its explicit
Cauchy--Schwarz / Tonelli upper bound, establishes power-series coefficient uniqueness on
`Metric.ball 0 (1 / 2)` and analytic continuation from `(0, 1)` to `Metric.ball 0 1`, and proves
all four formulations of the main characterization theorem (`Theorem \ref{HS}`) for
$H^2(\mathbb{D}, \Lambda)$ across analytic functions on `𝔻`, `Complex.DiskHardySpace 2`,
`Lp ℂ 2 unitOpenMeasure`, and `TauCeti.HardySpace`, along with coefficient/Parseval identities and
verification on the quadratic-exponent example `exampleHardySq`.

## Main declarations

* `hasSum_of_mem_hardyLambdaSubmodule`: lacunary Taylor-series expansion on `Metric.ball 0 1`.
* `memLp_radialSlice_of_mem_hardyLambdaSubmodule`,
  `integrableOn_radialSlice_norm_sq_of_mem_hardyLambdaSubmodule`,
  `integral_radialSlice_norm_sq_le_of_mem_hardyLambdaSubmodule`,
  `memLp_ofReal_of_mem_hardyLambdaSubmodule`, `hardyLambdaToLp`: radial $L^2(0, 1)$ integrability
  and explicit integral bound (`Lemma \ref{L2}`).
* `taylorCoeffCLM_eq_of_hasSum`, `eqOn_ball_of_ae_eq_Ioo`,
  `taylorCoeffCLM_eq_inner_muntzDual`, `norm_sq_eq_tsum_inner_muntzDual`: coefficient uniqueness,
  analytic identification, and Parseval identity in biorthogonal coordinates.
* `theorem_HS_analyticOnNhd`, `mem_hardyLambdaSubmodule_iff_exists_muntzSpanClosure`,
  `mem_muntzSpanClosure_and_summable_iff_exists_hardyLambda`,
  `mem_tauCetiHardyLambdaSubmodule_iff_exists_muntzSpanClosure`: all four formulations of
  `Theorem \ref{HS}` (noting `mem_hardyLambdaSubmodule_iff` and
  `mem_tauCetiHardyLambdaSubmodule_iff` are already used for submodule membership in `Defs.lean`).
* `exampleHardySq_satisfies_HS_characterization`: witness verification for `exampleHardySq`.

## Source correspondence

* `EliasZikkos2025_H2DLambda_May30.tex` (`arXiv:2505.24761`):
  - `Lemma \ref{L2}` (L284-318): `memLp_radialSlice_of_mem_hardyLambdaSubmodule`,
    `integrableOn_radialSlice_norm_sq_of_mem_hardyLambdaSubmodule`,
    `integral_radialSlice_norm_sq_le_of_mem_hardyLambdaSubmodule`,
    `memLp_ofReal_of_mem_hardyLambdaSubmodule`.
  - `Theorem \ref{HS}` & Eq. `\ref{frame}` (L266-278, L750-768): `theorem_HS_analyticOnNhd`,
    `mem_hardyLambdaSubmodule_iff_exists_muntzSpanClosure`,
    `mem_muntzSpanClosure_and_summable_iff_exists_hardyLambda`,
    `mem_tauCetiHardyLambdaSubmodule_iff_exists_muntzSpanClosure`,
    `taylorCoeffCLM_eq_inner_muntzDual`, `norm_sq_eq_tsum_inner_muntzDual`.
  - Example (L249-252): `exampleHardySq_satisfies_HS_characterization`.

## Formalization Notes

* `EliasZikkos2025_H2DLambda_May30.tex` L290, L305, L314, L316:
  the paper writes `|f(te^{i\theta}|^2` (missing closing parenthesis `)`); formalized faithfully
  with `‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2`.
-/

public noncomputable section

namespace Papers.arxiv_2505_24761

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Radial Slice $L^2(0, 1)$ Membership (`Lemma \ref{L2}`) -/

section RadialSliceL2

/-- Lacunary Taylor series expansion on `Metric.ball (0 : ℂ) 1` for every function in
`hardyLambdaSubmodule Λ` when `Λ` is injective. -/
theorem hasSum_of_mem_hardyLambdaSubmodule {Λ : ℕ → ℕ} (hΛ : Function.Injective Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f * z ^ (Λ n)) (f z) := by
  have hfull := Complex.DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f hz
  have hcomp :
      ((fun k : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 k f * z ^ k) ∘ Λ) =
        fun n : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f * z ^ (Λ n) := rfl
  rw [← hcomp]
  refine (Function.Injective.hasSum_iff hΛ ?_).mpr hfull
  intro k hk
  rw [(mem_hardyLambdaSubmodule_iff Λ f).mp hf k hk, zero_mul]

private lemma summable_two_mul_add_one_inv {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ) :
    Summable (fun n : ℕ ↦ (2 * (Λ n : ℝ) + 1)⁻¹) := by
  refine hΛ.summable_inv.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have hpos : (0 : ℝ) < (Λ n : ℝ) := Nat.cast_pos.mpr (hΛ.pos n)
  exact inv_anti₀ hpos (by linarith)

private lemma summable_pow_two_mul_of_mem_Ioo {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Summable (fun n : ℕ ↦ t ^ (2 * Λ n)) := by
  have hsq_lt : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have hgeom : Summable (fun n : ℕ ↦ (t ^ 2) ^ n) :=
    summable_geometric_of_lt_one (sq_nonneg t) hsq_lt
  refine hgeom.of_nonneg_of_le (fun n ↦ pow_nonneg ht.1.le _) fun n ↦ ?_
  have hn : n ≤ Λ n := hΛ.strictMono.id_le n
  rw [← pow_mul]
  exact pow_le_pow_of_le_one ht.1.le ht.2.le (by omega)

private lemma norm_sq_radialSlice_le {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ) (θ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤
      (∑' n : ℕ, ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2) *
        ∑' n : ℕ, t ^ (2 * Λ n) := by
  let c : ℕ → ℂ := fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f
  have hc_sq : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) :=
    (Complex.WeightedHardySpace.parseval_diskHardySpace_two f).summable.comp_injective
      hΛ.strictMono.injective
  have ht_pow : Summable (fun n : ℕ ↦ t ^ (2 * Λ n)) := summable_pow_two_mul_of_mem_Ioo hΛ ht
  let z : ℂ := (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = t := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, mul_comm Complex.I (θ : ℂ),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz_norm]
    exact ht.2
  have hz_sum := hasSum_of_mem_hardyLambdaSubmodule hΛ.strictMono.injective hf hz_ball
  have h_abs_sum : Summable (fun n : ℕ ↦ ‖c n‖ * t ^ (Λ n)) := by
    refine ((hc_sq.add ht_pow).div_const 2).of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg ht.1.le _)) fun n ↦ ?_
    have hpow2 : (t ^ (Λ n)) ^ 2 = t ^ (2 * Λ n) := by rw [← pow_mul, mul_comm]
    nlinarith [sq_nonneg (‖c n‖ - t ^ (Λ n)), hpow2]
  have h_norm_sum : Summable (fun n : ℕ ↦ ‖c n * z ^ (Λ n)‖) := by
    refine h_abs_sum.congr fun n ↦ ?_
    rw [norm_mul, norm_pow, hz_norm]
  have hnorm_le : ‖f z‖ ≤ ∑' n : ℕ, ‖c n‖ * t ^ (Λ n) := by
    rw [← hz_sum.tsum_eq]
    refine (norm_tsum_le_tsum_norm h_norm_sum).trans_eq (tsum_congr fun n ↦ ?_)
    rw [norm_mul, norm_pow, hz_norm]
  have hsq_le : ‖f z‖ ^ 2 ≤ (∑' n : ℕ, ‖c n‖ * t ^ (Λ n)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs : (∑' n : ℕ, ‖c n‖ * t ^ (Λ n)) ^ 2 ≤
      (∑' n : ℕ, ‖c n‖ ^ 2) * ∑' n : ℕ, t ^ (2 * Λ n) := by
    have hfin : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, ‖c n‖ * t ^ (Λ n)) ^ 2 ≤
          (∑ n ∈ Finset.range N, ‖c n‖ ^ 2) * ∑ n ∈ Finset.range N, t ^ (2 * Λ n) := by
      intro N
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun n ↦ ‖c n‖)
        (fun n ↦ t ^ (Λ n))
      refine h.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← pow_mul, mul_comm]
    exact le_of_tendsto_of_tendsto (h_abs_sum.hasSum.tendsto_sum_nat.pow 2)
      (hc_sq.hasSum.tendsto_sum_nat.mul ht_pow.hasSum.tendsto_sum_nat)
      (Eventually.of_forall hfin)
  exact hsq_le.trans hcs

private lemma aestronglyMeasurable_radialSlice {f : Complex.DiskHardySpace 2} (θ : ℝ) :
    AEStronglyMeasurable (fun t : ℝ ↦ f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      unitOpenMeasure := by
  have hmaps : Set.MapsTo (fun t : ℝ ↦ (t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
      (Set.Ioo (0 : ℝ) 1) (Metric.ball (0 : ℂ) 1) := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
      mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ht.2
  have hcont : ContinuousOn (fun t : ℝ ↦ f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
      (Set.Ioo (0 : ℝ) 1) :=
    f.continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn) hmaps
  exact hcont.aestronglyMeasurable measurableSet_Ioo

private lemma lintegral_radialSlice_enorm_sq_le {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ) (θ : ℝ) :
    ∫⁻ t : ℝ, ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ ^ (2 : ℝ) ∂unitOpenMeasure ≤
      ENNReal.ofReal
        ((∑' n : ℕ, ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2) *
          ∑' n : ℕ, (2 * (Λ n : ℝ) + 1)⁻¹) := by
  let C : ℝ := ∑' n : ℕ, ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2
  let D : ℝ := ∑' n : ℕ, (2 * (Λ n : ℝ) + 1)⁻¹
  have hC_nn : 0 ≤ C := tsum_nonneg fun _ ↦ sq_nonneg _
  have hD_sum : Summable (fun n : ℕ ↦ (2 * (Λ n : ℝ) + 1)⁻¹) :=
    summable_two_mul_add_one_inv hΛ
  have hD_nn : 0 ≤ D := tsum_nonneg fun _ ↦ by positivity
  have hterm_lint : ∀ n : ℕ,
      ∫⁻ t : ℝ, ENNReal.ofReal (t ^ (2 * Λ n)) ∂unitOpenMeasure =
        ENNReal.ofReal ((2 * (Λ n : ℝ) + 1)⁻¹) := fun n ↦ by
    have hint_on : IntegrableOn (fun t : ℝ ↦ t ^ (2 * Λ n)) (Set.Ioo (0 : ℝ) 1) volume :=
      ((continuous_id.pow (2 * Λ n)).continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hnn_ae : ∀ᵐ t ∂unitOpenMeasure, 0 ≤ t ^ (2 * Λ n) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact pow_nonneg ht.1.le _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, one_div]
    push_cast
    rfl
  have htsum_lint :
      ∫⁻ t : ℝ, ∑' n : ℕ, ENNReal.ofReal (t ^ (2 * Λ n)) ∂unitOpenMeasure =
        ENNReal.ofReal D := by
    rw [MeasureTheory.lintegral_tsum
      (f := fun n t ↦ ENNReal.ofReal (t ^ (2 * Λ n)))
      (fun n ↦ (Measurable.ennreal_ofReal (measurable_id.pow_const _)).aemeasurable)]
    simp_rw [hterm_lint]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hD_sum).symm
  have hae_le :
      (fun t : ℝ ↦ ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ ^ (2 : ℝ)) ≤ᵐ[
        unitOpenMeasure]
        fun t : ℝ ↦ ∑' n : ℕ, ENNReal.ofReal C * ENNReal.ofReal (t ^ (2 * Λ n)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpt := norm_sq_radialSlice_le hΛ hf θ ht
    have ht_pow := summable_pow_two_mul_of_mem_Ioo hΛ ht
    have heq1 : ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    have heq2 : ENNReal.ofReal (C * ∑' n : ℕ, t ^ (2 * Λ n)) =
        ∑' n : ℕ, ENNReal.ofReal C * ENNReal.ofReal (t ^ (2 * Λ n)) := by
      rw [ENNReal.ofReal_mul hC_nn,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg ht.1.le _) ht_pow,
        ENNReal.tsum_mul_left]
    rw [heq1, ← heq2]
    exact ENNReal.ofReal_le_ofReal hpt
  calc ∫⁻ t : ℝ, ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ ^ (2 : ℝ) ∂unitOpenMeasure
      ≤ ∫⁻ t : ℝ, ∑' n : ℕ, ENNReal.ofReal C * ENNReal.ofReal (t ^ (2 * Λ n))
          ∂unitOpenMeasure := lintegral_mono_ae hae_le
    _ = ∑' n : ℕ, ∫⁻ t : ℝ, ENNReal.ofReal C * ENNReal.ofReal (t ^ (2 * Λ n))
          ∂unitOpenMeasure := MeasureTheory.lintegral_tsum
            (f := fun n t ↦ ENNReal.ofReal C * ENNReal.ofReal (t ^ (2 * Λ n)))
            (fun n ↦ (Measurable.const_mul
              (Measurable.ennreal_ofReal (measurable_id.pow_const _)) _).aemeasurable)
    _ = ∑' n : ℕ, ENNReal.ofReal C *
          ∫⁻ t : ℝ, ENNReal.ofReal (t ^ (2 * Λ n)) ∂unitOpenMeasure := by
        refine tsum_congr fun n ↦ ?_
        exact lintegral_const_mul _ (Measurable.ennreal_ofReal (measurable_id.pow_const _))
    _ = ENNReal.ofReal C *
          ∑' n : ℕ, ∫⁻ t : ℝ, ENNReal.ofReal (t ^ (2 * Λ n)) ∂unitOpenMeasure := by
        rw [ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal C * ENNReal.ofReal D := by
        rw [← MeasureTheory.lintegral_tsum
          (f := fun n t ↦ ENNReal.ofReal (t ^ (2 * Λ n)))
          (fun n ↦ (Measurable.ennreal_ofReal (measurable_id.pow_const _)).aemeasurable),
          htsum_lint]
    _ = ENNReal.ofReal (C * D) := (ENNReal.ofReal_mul hC_nn).symm

/-- **Radial slice `L²(0, 1)` membership (`Lemma \ref{L2}`)**: for `f ∈ H²(𝔻, Λ)` and every
`θ : ℝ`, the radial slice `t ↦ f(t e^{iθ})` belongs to `L²((0, 1), ℂ)`. -/
theorem memLp_radialSlice_of_mem_hardyLambdaSubmodule {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ) (θ : ℝ) :
    MemLp (fun t : ℝ ↦ f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 2 unitOpenMeasure := by
  have haesm := aestronglyMeasurable_radialSlice (f := f) θ
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, memLp_iff,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal (by norm_num)]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ne_of_lt ((lintegral_radialSlice_enorm_sq_le hΛ hf θ).trans_lt ENNReal.ofReal_lt_top))

/-- **Radial slice integrability (`Lemma \ref{L2}`)**: for `f ∈ H²(𝔻, Λ)` and `θ : ℝ`,
`t ↦ ‖f(t e^{iθ})‖ ^ 2` is integrable on `(0, 1)`. -/
theorem integrableOn_radialSlice_norm_sq_of_mem_hardyLambdaSubmodule {Λ : ℕ → ℕ}
    (hΛ : IsNatLKCondition Λ) {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ)
    (θ : ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_radialSlice (f := f) θ)).mp
    (memLp_radialSlice_of_mem_hardyLambdaSubmodule hΛ hf θ)

/-- **Explicit radial `L²(0, 1)` bound (`Lemma \ref{L2}`)**:
`∫₀¹ ‖f(t e^{iθ})‖² dt ≤ (∑' n, ‖c_{Λ_n}‖²) * ∑' n, (2 λ_n + 1)⁻¹`. -/
theorem integral_radialSlice_norm_sq_le_of_mem_hardyLambdaSubmodule {Λ : ℕ → ℕ}
    (hΛ : IsNatLKCondition Λ) {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ)
    (θ : ℝ) :
    ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 ≤
      (∑' n : ℕ, ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2) *
        ∑' n : ℕ, (2 * (Λ n : ℝ) + 1)⁻¹ := by
  have hint := integrableOn_radialSlice_norm_sq_of_mem_hardyLambdaSubmodule hΛ hf θ
  have hlint :
      ENNReal.ofReal (∫ t : ℝ in Set.Ioo (0 : ℝ) 1,
        ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) ≤
        ENNReal.ofReal
          ((∑' n : ℕ, ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2) *
            ∑' n : ℕ, (2 * (Λ n : ℝ) + 1)⁻¹) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    calc ∫⁻ t : ℝ, ENNReal.ofReal
            (‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) ∂unitOpenMeasure
        = ∫⁻ t : ℝ, ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ₑ ^ (2 : ℝ)
            ∂unitOpenMeasure := lintegral_congr fun t ↦ by
          rw [← Real.rpow_two ‖f ((t : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖,
            ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm]
      _ ≤ _ := lintegral_radialSlice_enorm_sq_le hΛ hf θ
  have hC_nn : 0 ≤ ∑' n : ℕ, ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2 :=
    tsum_nonneg fun _ ↦ sq_nonneg _
  have hD_nn : 0 ≤ ∑' n : ℕ, (2 * (Λ n : ℝ) + 1)⁻¹ := tsum_nonneg fun _ ↦ by positivity
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn hD_nn)).mp hlint

/-- Specialization of `Lemma \ref{L2}` at `θ = 0`: the restriction `t ↦ f (t : ℂ)` lies in
`L²((0, 1), ℂ)` whenever `f ∈ hardyLambdaSubmodule Λ`. -/
theorem memLp_ofReal_of_mem_hardyLambdaSubmodule {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ) :
    MemLp (fun t : ℝ ↦ f (t : ℂ)) 2 unitOpenMeasure := by
  simpa using memLp_radialSlice_of_mem_hardyLambdaSubmodule hΛ hf 0

/-- Canonical `L²((0, 1), ℂ)` element associated with `f ∈ hardyLambdaSubmodule Λ` by restriction
to `(0, 1)`. -/
def hardyLambdaToLp {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ) :
    Lp ℂ 2 unitOpenMeasure :=
  (memLp_ofReal_of_mem_hardyLambdaSubmodule hΛ hf).toLp (fun t : ℝ ↦ f (t : ℂ))

/-- Definitional unfolding of `hardyLambdaToLp`. -/
theorem hardyLambdaToLp_def {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ) :
    hardyLambdaToLp hΛ hf =
      (memLp_ofReal_of_mem_hardyLambdaSubmodule hΛ hf).toLp (fun t : ℝ ↦ f (t : ℂ)) := by
  rfl

/-- Almost-everywhere evaluation of `hardyLambdaToLp hΛ hf` on `(0, 1)`. -/
theorem coeFn_hardyLambdaToLp_ae {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ) :
    (hardyLambdaToLp hΛ hf : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ f (t : ℂ) :=
  MemLp.coeFn_toLp (memLp_ofReal_of_mem_hardyLambdaSubmodule hΛ hf)

end RadialSliceL2

/-! ### 2. Analytic Identification and Coefficient Uniqueness -/

section AnalyticUniqueness

/-- **Identity theorem from `(0, 1)` to `𝔻`**: two functions analytic on `Metric.ball (0 : ℂ) 1`
that agree a.e. on `(0, 1)` agree everywhere on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_ball_of_ae_eq_Ioo {G₁ G₂ : ℂ → ℂ}
    (hG₁ : AnalyticOnNhd ℂ G₁ (Metric.ball (0 : ℂ) 1))
    (hG₂ : AnalyticOnNhd ℂ G₂ (Metric.ball (0 : ℂ) 1))
    (hae : (fun t : ℝ ↦ G₁ (t : ℂ)) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ G₂ (t : ℂ)) :
    Set.EqOn G₁ G₂ (Metric.ball (0 : ℂ) 1) := by
  let u₀ : ℝ := 1 / 2
  have hu₀_mem : (u₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    norm_num [u₀]
  have hfreq : ∃ᶠ z in 𝓝[≠] (u₀ : ℂ), G₁ z = G₂ z := by
    rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
    intro δ hδ
    let δ' : ℝ := min δ (1 / 4)
    have hδ' : 0 < δ' := lt_min hδ (by norm_num)
    have hsub : Set.Ioo u₀ (u₀ + δ') ⊆ Set.Ioo (0 : ℝ) 1 := fun u ⟨hu1, hu2⟩ ↦ by
      have hle : δ' ≤ 1 / 4 := min_le_right _ _
      dsimp only [u₀] at hu1 hu2
      exact ⟨by linarith, by linarith⟩
    have hpos_vol : unitOpenMeasure (Set.Ioo u₀ (u₀ + δ')) ≠ 0 := by
      rw [unitOpenMeasure_eq_Icc, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (hsub.trans Set.Ioo_subset_Icc_self), Real.volume_Ioo,
        add_sub_cancel_left]
      exact (ENNReal.ofReal_pos.mpr hδ').ne'
    have hnot_sub : ¬ (Set.Ioo u₀ (u₀ + δ') ⊆ {t : ℝ | G₁ (t : ℂ) ≠ G₂ (t : ℂ)}) := by
      intro hsub_bad
      exact hpos_vol (measure_mono_null hsub_bad (ae_iff.mp hae))
    obtain ⟨t, ht_mem, ht_eq⟩ := Set.not_subset.mp hnot_sub
    have heq : G₁ (t : ℂ) = G₂ (t : ℂ) := by_contra ht_eq
    have ht_dist : dist (t : ℂ) (u₀ : ℂ) < δ := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ht_mem.1)]
      exact lt_of_lt_of_le (sub_lt_iff_lt_add'.mpr ht_mem.2) (min_le_left _ _)
    have ht_ne : (t : ℂ) ≠ (u₀ : ℂ) := by
      intro h
      have h' : t = u₀ := Complex.ofReal_injective h
      linarith [ht_mem.1]
    exact ⟨(t : ℂ), Metric.mem_ball.mpr ht_dist, heq, ht_ne⟩
  exact hG₁.eqOn_of_preconnected_of_frequently_eq hG₂ (convex_ball (0 : ℂ) 1).isPreconnected
    hu₀_mem hfreq

/-- **Lacunary power-series coefficient uniqueness**: if `G(z) = ∑' n, b n * z ^ Λ n` on
`Metric.ball 0 1` agrees with `f ∈ Complex.DiskHardySpace 2` on `Metric.ball 0 1` (with `Λ`
injective), then `b n = taylorCoeffCLM 2 (Λ n) f` for all `n : ℕ`. -/
theorem taylorCoeffCLM_eq_of_hasSum {Λ : ℕ → ℕ} (hΛ : Function.Injective Λ)
    {b : ℕ → ℂ} {G : ℂ → ℂ}
    (hG : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b n * z ^ (Λ n)) (G z))
    {f : Complex.DiskHardySpace 2}
    (hGf : ∀ z ∈ Metric.ball (0 : ℂ) 1, G z = f z) (n : ℕ) :
    b n = Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f := by
  classical
  let a : ℕ → ℂ := fun k ↦ if hk : ∃ m : ℕ, Λ m = k then b hk.choose else 0
  have ha_val : ∀ m : ℕ, a (Λ m) = b m := fun m ↦ by
    dsimp only [a]
    have hex : ∃ m' : ℕ, Λ m' = Λ m := ⟨m, rfl⟩
    rw [dite_eq_left hex, hΛ hex.choose_spec]
  have ha_not : ∀ k : ℕ, k ∉ Set.range Λ → a k = 0 := fun k hk ↦ by
    dsimp only [a]
    have hneg : ¬ ∃ m : ℕ, Λ m = k := fun ⟨m, hm⟩ ↦ hk ⟨m, hm⟩
    exact dite_eq_right hneg
  let w₀ : ℂ := ((3 / 4 : ℝ) : ℂ)
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    norm_num [w₀]
  have hw₀_sum : Summable (fun m : ℕ ↦ b m * w₀ ^ (Λ m)) := (hG w₀ hw₀_ball).summable
  have hw₀_tend : Tendsto (fun m : ℕ ↦ ‖b m * w₀ ^ (Λ m)‖) atTop (𝓝 0) := by
    simpa [tendsto_zero_iff_norm_tendsto_zero] using hw₀_sum.tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hw₀_tend 1 one_pos
  let C : ℝ := (∑ m ∈ Finset.range N₀, ‖b m * w₀ ^ (Λ m)‖) + 1
  have hC_pos : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hC_bd : ∀ m : ℕ, ‖b m * w₀ ^ (Λ m)‖ ≤ C := fun m ↦ by
    by_cases hm : m < N₀
    · have hle := Finset.single_le_sum (f := fun j ↦ ‖b j * w₀ ^ (Λ j)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hm)
      linarith
    · have h1 := hN₀ m (not_lt.mp hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N₀, ‖b j * w₀ ^ (Λ j)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖FormalMultilinearSeries.ofScalars ℂ a k‖ *
      ((1 / 2 : ℝ≥0) : ℝ) ^ k) := by
    simp_rw [FormalMultilinearSeries.ofScalars_norm]
    have hcomp : (fun k : ℕ ↦ ‖a k‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ k) ∘ Λ =
        fun m : ℕ ↦ ‖b m‖ * (1 / 2 : ℝ) ^ (Λ m) := by
      ext m
      simp [ha_val m]
    refine (Function.Injective.summable_iff hΛ fun k hk ↦ by
      rw [ha_not k hk, norm_zero, zero_mul]).mp ?_
    rw [hcomp]
    have hgeom : Summable (fun m : ℕ ↦ C * (2 / 3 : ℝ) ^ (Λ m)) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left
        C).comp_injective hΛ
    refine hgeom.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (by positivity)) fun m ↦ ?_
    have hw₀_norm : ‖w₀ ^ (Λ m)‖ = (3 / 4 : ℝ) ^ (Λ m) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hpow : (1 / 2 : ℝ) ^ (Λ m) = (3 / 4 : ℝ) ^ (Λ m) * (2 / 3 : ℝ) ^ (Λ m) := by
      rw [← mul_pow]
      norm_num
    calc ‖b m‖ * (1 / 2 : ℝ) ^ (Λ m)
        = (‖b m‖ * ‖w₀ ^ (Λ m)‖) * (2 / 3 : ℝ) ^ (Λ m) := by rw [hw₀_norm, hpow]; ring
      _ = ‖b m * w₀ ^ (Λ m)‖ * (2 / 3 : ℝ) ^ (Λ m) := by rw [norm_mul]
      _ ≤ C * (2 / 3 : ℝ) ^ (Λ m) :=
          mul_le_mul_of_nonneg_right (hC_bd m) (by positivity)
  have hrad : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius :=
    FormalMultilinearSeries.le_radius_of_summable_norm _ hnorm_sum
  have hps_raw := ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by positivity) hrad)).mono (by positivity) hrad
  have hps_f : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    refine hps_raw.congr fun z hz ↦ ?_
    rw [Metric.eball_coe] at hz
    have hz_half : z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      simpa only [NNReal.coe_inv, NNReal.coe_ofNat, one_div] using hz
    have hz_one : z ∈ Metric.ball (0 : ℂ) 1 :=
      Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz_half
    have hcomp_z : (fun k : ℕ ↦ a k * z ^ k) ∘ Λ = fun m : ℕ ↦ b m * z ^ (Λ m) := by
      ext m
      simp [ha_val m]
    have hsum_full : HasSum (fun k : ℕ ↦ a k * z ^ k) (G z) := by
      refine (Function.Injective.hasSum_iff hΛ fun k hk ↦ by
        rw [ha_not k hk, zero_mul]).mp ?_
      rw [hcomp_z]
      exact hG z hz_one
    rw [FormalMultilinearSeries.sum]
    calc ∑' k : ℕ, (FormalMultilinearSeries.ofScalars ℂ a k) (fun _ ↦ z)
        = ∑' k : ℕ, a k * z ^ k := by
          refine tsum_congr fun k ↦ ?_
          simp [mul_comm]
      _ = G z := hsum_full.tsum_eq
      _ = f z := hGf z hz_one
  have hps_at1 : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 :=
    hps_f.hasFPowerSeriesAt
  have hps_at2 : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars ℂ
        (fun k : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 k f)) 0 := by
    have hw :=
      (Complex.WeightedHardySpace.diskHardyTwoEquiv f).hasFPowerSeriesOnBall.hasFPowerSeriesAt
    have hcoeff_eq : (Complex.WeightedHardySpace.diskHardyTwoEquiv f).coeff =
        fun k : ℕ ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 k f :=
      funext (Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv f)
    rw [Complex.WeightedHardySpace.diskHardyTwoEquiv_def, hcoeff_eq] at hw
    exact hw
  have heq := hps_at1.eq_formalMultilinearSeries hps_at2
  have happ := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦
    p (Λ n) (fun _ : Fin (Λ n) ↦ (1 : ℂ))) heq
  simpa [ha_val n] using happ

/-- Membership of `hardyLambdaToLp hΛ hf` in `muntzSpanClosure` when
`f ∈ hardyLambdaSubmodule Λ`. -/
theorem hardyLambdaToLp_mem_muntzSpanClosure {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ) :
    hardyLambdaToLp hΛ hf ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
      (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) := by
  let c : ℕ → ℂ := fun n ↦ Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f
  have hunif : ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ico (0 : ℝ) 1 →
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ ((Λ n : ℝ) : ℂ))
        (fun t : ℝ ↦ f (t : ℂ)) atTop K := by
    intro K hK hK_sub
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact tendstoUniformlyOn_empty
    · obtain ⟨t₀, ht₀K, ht₀max⟩ := hK.exists_isMaxOn hKne continuous_id.continuousOn
      have ht₀_mem : t₀ ∈ Set.Ico (0 : ℝ) 1 := hK_sub ht₀K
      have hfull_sum :
          Summable (fun k : ℕ ↦ ‖Complex.DiskHardySpace.taylorCoeffCLM 2 k f‖ * t₀ ^ k) :=
        Complex.DiskHardySpace.summable_norm_taylorCoeff_mul_pow f ht₀_mem.1 ht₀_mem.2
      have hsub_sum : Summable (fun n : ℕ ↦ ‖c n‖ * t₀ ^ (Λ n)) :=
        hfull_sum.comp_injective hΛ.strictMono.injective
      have hunif_tsum :
          TendstoUniformlyOn
            (fun N : ℕ ↦ fun t : ℝ ↦ ∑ n ∈ Finset.range N, c n * (t : ℂ) ^ ((Λ n : ℝ) : ℂ))
            (fun t : ℝ ↦ ∑' n : ℕ, c n * (t : ℂ) ^ ((Λ n : ℝ) : ℂ)) atTop K := by
        refine tendstoUniformlyOn_tsum_nat hsub_sum fun n t htK ↦ ?_
        have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := hK_sub htK
        have htle : t ≤ t₀ := ht₀max htK
        rw [Complex.ofReal_natCast, Complex.cpow_natCast, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg ht_mem.1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_mem.1 htle _) (norm_nonneg _)
      refine hunif_tsum.congr_right fun t htK ↦ ?_
      have ht_mem : t ∈ Set.Ico (0 : ℝ) 1 := hK_sub htK
      have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_mem.1]
        exact ht_mem.2
      have hhas := hasSum_of_mem_hardyLambdaSubmodule hΛ.strictMono.injective hf ht_ball
      have hhas' : HasSum (fun n : ℕ ↦ c n * (t : ℂ) ^ ((Λ n : ℝ) : ℂ)) (f (t : ℂ)) :=
        hhas.congr_fun fun n ↦ by rw [Complex.ofReal_natCast, Complex.cpow_natCast]
      exact hhas'.tsum_eq
  exact mem_muntzSpanClosure_of_tendstoUniformlyOn_Ico hΛ.isMuntzExpCondition hunif
    (coeFn_hardyLambdaToLp_ae hΛ hf)

/-- **Coefficient identification**: when `f ∈ hardyLambdaSubmodule Λ` and `fL2` agrees a.e. on
`(0, 1)` with `t ↦ f (t : ℂ)`, the `Λ n`-th Taylor coefficient of `f` equals `⟪r_n, fL2⟫_ℂ`. -/
theorem taylorCoeffCLM_eq_inner_muntzDual {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ)
    {fL2 : Lp ℂ 2 unitOpenMeasure}
    (hfl2 : (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ f (t : ℂ)) (n : ℕ) :
    Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f =
      ⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
        (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
        fL2⟫_ℂ := by
  have hf_eq : fL2 = hardyLambdaToLp hΛ hf :=
    Lp.ext (hfl2.trans (coeFn_hardyLambdaToLp_ae hΛ hf).symm)
  have hf_muntz : fL2 ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
      (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) := by
    rw [hf_eq]
    exact hardyLambdaToLp_mem_muntzSpanClosure hΛ hf
  obtain ⟨G, hG_ana, _, hG_sum, hG_ae⟩ := biorthogonalsystem_I_nat hΛ hf_muntz
  have hGf_ae : (fun t : ℝ ↦ G (t : ℂ)) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ f (t : ℂ) :=
    hG_ae.symm.trans hfl2
  have hf_ana : AnalyticOnNhd ℂ (fun z : ℂ ↦ f z) (Metric.ball (0 : ℂ) 1) :=
    fun _ hz ↦ f.analyticAt hz
  have hGf_eq : Set.EqOn G f (Metric.ball (0 : ℂ) 1) :=
    eqOn_ball_of_ae_eq_Ioo hG_ana hf_ana hGf_ae
  exact (taylorCoeffCLM_eq_of_hasSum hΛ.strictMono.injective hG_sum hGf_eq n).symm

/-- **Parseval identity in biorthogonal coordinates**: when `f ∈ hardyLambdaSubmodule Λ` and
`fL2` agrees a.e. on `(0, 1)` with `t ↦ f (t : ℂ)`, `‖f‖ ^ 2 = ∑' n, ‖⟪r_n, fL2⟫_ℂ‖ ^ 2`. -/
theorem norm_sq_eq_tsum_inner_muntzDual {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {f : Complex.DiskHardySpace 2} (hf : f ∈ hardyLambdaSubmodule Λ)
    {fL2 : Lp ℂ 2 unitOpenMeasure}
    (hfl2 : (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ f (t : ℂ)) :
    ‖f‖ ^ 2 = ∑' n : ℕ,
      ‖⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
        (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
        fL2⟫_ℂ‖ ^ 2 := by
  have hparse := Complex.WeightedHardySpace.parseval_diskHardySpace_two f
  have hcomp :
      ((fun k : ℕ ↦ ‖Complex.DiskHardySpace.taylorCoeffCLM 2 k f‖ ^ 2) ∘ Λ) =
        fun n : ℕ ↦ ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2 := rfl
  have hhas :
      HasSum (fun n : ℕ ↦ ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2) (‖f‖ ^ 2) := by
    rw [← hcomp]
    refine (Function.Injective.hasSum_iff hΛ.strictMono.injective ?_).mpr hparse
    intro k hk
    rw [(mem_hardyLambdaSubmodule_iff Λ f).mp hf k hk, norm_zero, zero_pow two_ne_zero]
  rw [← hhas.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffCLM_eq_inner_muntzDual hΛ hf hfl2 n]

end AnalyticUniqueness

/-! ### 3. Main Characterization Theorem (`Theorem \ref{HS}`) -/

section MainTheoremHS

private lemma exists_hardyLambda_of_mem_muntzSpanClosure {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {fL2 : Lp ℂ 2 unitOpenMeasure}
    (hf_muntz : fL2 ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
      (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]))
    (hf_sum : Summable (fun n : ℕ ↦
      ‖⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
        (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
        fL2⟫_ℂ‖ ^ 2)) :
    ∃ f ∈ hardyLambdaSubmodule Λ,
      (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ f (t : ℂ) := by
  classical
  let c : ℕ → ℂ := fun n ↦
    ⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
      (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
      fL2⟫_ℂ
  let a : ℕ → ℂ := fun m ↦ if hm : ∃ n : ℕ, Λ n = m then c hm.choose else 0
  have ha_not : ∀ m : ℕ, m ∉ Set.range Λ → a m = 0 := fun m hm ↦ by
    have hneg : ¬ ∃ n : ℕ, Λ n = m := fun ⟨n, hn⟩ ↦ hm ⟨n, hn⟩
    exact dite_eq_right hneg
  have ha_sq : Summable (fun m : ℕ ↦ ‖a m‖ ^ 2 * (1 : ℝ)) := by
    simp_rw [mul_one]
    have hcomp : (fun m : ℕ ↦ ‖a m‖ ^ 2) ∘ Λ = fun n : ℕ ↦ ‖c n‖ ^ 2 := by
      ext n
      dsimp only [Function.comp_apply, a]
      have hex : ∃ n', Λ n' = Λ n := ⟨n, rfl⟩
      rw [dite_eq_left hex, hΛ.strictMono.injective hex.choose_spec]
    refine (Function.Injective.summable_iff hΛ.strictMono.injective ?_).mp
      (by rw [hcomp]; exact hf_sum)
    intro m hm
    rw [ha_not m hm, norm_zero, zero_pow two_ne_zero]
  let w : Complex.WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) :=
    Complex.WeightedHardySpace.ofCoeff a ha_sq
  let f : Complex.DiskHardySpace 2 := Complex.WeightedHardySpace.diskHardyTwoEquiv.symm w
  have hcoeff : ∀ k : ℕ, Complex.DiskHardySpace.taylorCoeffCLM 2 k f = a k := fun k ↦ by
    have h1 := Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv f k
    dsimp only [f] at h1 ⊢
    rw [Complex.WeightedHardySpace.diskHardyTwoEquiv.apply_symm_apply,
      Complex.WeightedHardySpace.coeff_ofCoeff] at h1
    exact h1.symm
  have hf_mem : f ∈ hardyLambdaSubmodule Λ :=
    (mem_hardyLambdaSubmodule_iff Λ f).mpr fun k hk ↦ by rw [hcoeff k, ha_not k hk]
  have hf_hasSum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ c n * z ^ (Λ n)) (f z) := fun z hz ↦ by
    have hhas := hasSum_of_mem_hardyLambdaSubmodule hΛ.strictMono.injective hf_mem hz
    refine hhas.congr_fun fun n ↦ ?_
    rw [hcoeff (Λ n)]
    dsimp only [a]
    have hex : ∃ n', Λ n' = Λ n := ⟨n, rfl⟩
    rw [dite_eq_left hex, hΛ.strictMono.injective hex.choose_spec]
  obtain ⟨G, -, _, hG_sum, hG_ae⟩ := biorthogonalsystem_I_nat hΛ hf_muntz
  refine ⟨f, hf_mem, ?_⟩
  filter_upwards [hG_ae, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_mem.1]
    exact ht_mem.2
  have hGf_t : G (t : ℂ) = f (t : ℂ) :=
    (hG_sum (t : ℂ) ht_ball).unique (hf_hasSum (t : ℂ) ht_ball)
  exact ht.trans hGf_t

/-- **Main Characterization Theorem (`Theorem \ref{HS}`, analytic function form)**:
an analytic function `F` on `Metric.ball (0 : ℂ) 1` coincides on `Metric.ball 0 1` with some
`f ∈ H²(𝔻, Λ)` iff its restriction to `(0, 1)` comes from an element `fL2 ∈ overline{M_Λ}` with
square-summable biorthogonal coefficients `∑' n, ‖⟪r_n, fL2⟫_ℂ‖ ^ 2 < ∞`. -/
theorem theorem_HS_analyticOnNhd {Λ : ℕ → ℕ} (hΛ : IsNatLKCondition Λ)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1)) :
    (∃ f ∈ hardyLambdaSubmodule Λ, ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = f z) ↔
      ∃ fL2 : Lp ℂ 2 unitOpenMeasure,
        fL2 ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
          (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) ∧
        (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] (fun t : ℝ ↦ F (t : ℂ)) ∧
        Summable (fun n : ℕ ↦
          ‖⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
              (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
            fL2⟫_ℂ‖ ^ 2) := by
  constructor
  · rintro ⟨f, hf, hFf⟩
    let fL2 := hardyLambdaToLp hΛ hf
    have hfl2 : (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ f (t : ℂ) :=
      coeFn_hardyLambdaToLp_ae hΛ hf
    have hfL2_F : (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ F (t : ℂ) := by
      filter_upwards [hfl2, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_mem.1]
        exact ht_mem.2
      exact ht.trans (hFf (t : ℂ) ht_ball).symm
    have hsum_coeff : Summable (fun n : ℕ ↦
        ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2) :=
      (Complex.WeightedHardySpace.parseval_diskHardySpace_two f).summable.comp_injective
        hΛ.strictMono.injective
    have hsum_dual : Summable (fun n : ℕ ↦
        ‖⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
            (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
          fL2⟫_ℂ‖ ^ 2) := by
      refine hsum_coeff.congr fun n ↦ ?_
      rw [taylorCoeffCLM_eq_inner_muntzDual hΛ hf hfl2 n]
    exact ⟨fL2, hardyLambdaToLp_mem_muntzSpanClosure hΛ hf, hfL2_F, hsum_dual⟩
  · rintro ⟨fL2, hf_muntz, hf_ae, hf_sum⟩
    obtain ⟨f, hf, hfl2⟩ := exists_hardyLambda_of_mem_muntzSpanClosure hΛ hf_muntz hf_sum
    have hFf_ae : (fun t : ℝ ↦ F (t : ℂ)) =ᵐ[unitOpenMeasure] fun t : ℝ ↦ f (t : ℂ) :=
      hf_ae.symm.trans hfl2
    have hf_ana : AnalyticOnNhd ℂ (fun z : ℂ ↦ f z) (Metric.ball (0 : ℂ) 1) :=
      fun _ hz ↦ f.analyticAt hz
    exact ⟨f, hf, fun z hz ↦ eqOn_ball_of_ae_eq_Ioo hF hf_ana hFf_ae hz⟩

/-- **Main Characterization Theorem (`Theorem \ref{HS}`, `Complex.DiskHardySpace 2` form)**:
`f ∈ hardyLambdaSubmodule Λ` iff its restriction to `(0, 1)` belongs to `muntzSpanClosure` with
square-summable biorthogonal coefficients. -/
theorem mem_hardyLambdaSubmodule_iff_exists_muntzSpanClosure {Λ : ℕ → ℕ}
    (hΛ : IsNatLKCondition Λ) (f : Complex.DiskHardySpace 2) :
    f ∈ hardyLambdaSubmodule Λ ↔
      ∃ fL2 : Lp ℂ 2 unitOpenMeasure,
        fL2 ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
          (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) ∧
        (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] (fun t : ℝ ↦ f (t : ℂ)) ∧
        Summable (fun n : ℕ ↦
          ‖⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
              (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
            fL2⟫_ℂ‖ ^ 2) := by
  have hf_ana : AnalyticOnNhd ℂ (fun z : ℂ ↦ f z) (Metric.ball (0 : ℂ) 1) :=
    fun _ hz ↦ f.analyticAt hz
  rw [← theorem_HS_analyticOnNhd hΛ hf_ana]
  constructor
  · intro hf
    exact ⟨f, hf, fun _ _ ↦ rfl⟩
  · rintro ⟨g, hg, hfg⟩
    have hfeq : f = g := Complex.DiskHardySpace.ext hfg
    rwa [hfeq]

/-- **Main Characterization Theorem (`Theorem \ref{HS}`, `L²(0, 1)` form)**: an element
`fL2 : Lp ℂ 2 unitOpenMeasure` belongs to `muntzSpanClosure` with `∑' n, ‖⟪r_n, fL2⟫_ℂ‖ ^ 2 < ∞`
iff it agrees a.e. on `(0, 1)` with the restriction of some `f ∈ hardyLambdaSubmodule Λ`. -/
theorem mem_muntzSpanClosure_and_summable_iff_exists_hardyLambda {Λ : ℕ → ℕ}
    (hΛ : IsNatLKCondition Λ) (fL2 : Lp ℂ 2 unitOpenMeasure) :
    (fL2 ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
        (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) ∧
      Summable (fun n : ℕ ↦
        ‖⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
            (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
          fL2⟫_ℂ‖ ^ 2)) ↔
      ∃ f ∈ hardyLambdaSubmodule Λ,
        (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] (fun t : ℝ ↦ f (t : ℂ)) := by
  constructor
  · rintro ⟨hf_muntz, hf_sum⟩
    exact exists_hardyLambda_of_mem_muntzSpanClosure hΛ hf_muntz hf_sum
  · rintro ⟨f, hf, hfl2⟩
    have hf_eq : fL2 = hardyLambdaToLp hΛ hf :=
      Lp.ext (hfl2.trans (coeFn_hardyLambdaToLp_ae hΛ hf).symm)
    refine ⟨?_, ?_⟩
    · rw [hf_eq]
      exact hardyLambdaToLp_mem_muntzSpanClosure hΛ hf
    · have hsum_coeff : Summable (fun n : ℕ ↦
          ‖Complex.DiskHardySpace.taylorCoeffCLM 2 (Λ n) f‖ ^ 2) :=
        (Complex.WeightedHardySpace.parseval_diskHardySpace_two f).summable.comp_injective
          hΛ.strictMono.injective
      refine hsum_coeff.congr fun n ↦ ?_
      rw [taylorCoeffCLM_eq_inner_muntzDual hΛ hf hfl2 n]

/-- **Main Characterization Theorem (`Theorem \ref{HS}`, `TauCeti.HardySpace` form)**:
`f ∈ tauCetiHardyLambdaSubmodule Λ` iff its analytic interior `f.diskFunction` restricts on
`(0, 1)` to an element of `muntzSpanClosure` with square-summable biorthogonal coefficients. -/
theorem mem_tauCetiHardyLambdaSubmodule_iff_exists_muntzSpanClosure {Λ : ℕ → ℕ}
    (hΛ : IsNatLKCondition Λ) (f : TauCeti.HardySpace) :
    f ∈ tauCetiHardyLambdaSubmodule Λ ↔
      ∃ fL2 : Lp ℂ 2 unitOpenMeasure,
        fL2 ∈ muntzSpanClosure (fun k : ℕ ↦ (Λ k : ℝ))
          (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) ∧
        (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] (fun t : ℝ ↦ f.diskFunction (t : ℂ)) ∧
        Summable (fun n : ℕ ↦
          ‖⟪(muntzDual (fun k : ℕ ↦ (Λ k : ℝ))
              (fun k ↦ by linarith [hΛ.isMuntzExpCondition.pos k]) n : Lp ℂ 2 unitOpenMeasure),
            fL2⟫_ℂ‖ ^ 2) := by
  let g : Complex.DiskHardySpace 2 := diskHardyTwoToTauCetiEquiv.symm f
  have hfg_disk : (fun t : ℝ ↦ f.diskFunction (t : ℂ)) =ᵐ[unitOpenMeasure]
      fun t : ℝ ↦ g (t : ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ht.2
    have hdisk := diskFunction_diskHardyTwoToTauCetiEquiv g ht_ball
    simpa [g, diskHardyTwoToTauCetiEquiv.apply_symm_apply] using hdisk
  have hmem_equiv : f ∈ tauCetiHardyLambdaSubmodule Λ ↔ g ∈ hardyLambdaSubmodule Λ := by
    rw [mem_tauCetiHardyLambdaSubmodule_iff, mem_hardyLambdaSubmodule_iff]
    refine forall₂_congr fun k _ ↦ ?_
    have hcoeff : TauCeti.hardyBasis.repr f k = Complex.DiskHardySpace.taylorCoeffCLM 2 k g := by
      calc TauCeti.hardyBasis.repr f k
          = TauCeti.hardyBasis.repr (diskHardyTwoToTauCetiEquiv g) k := by
            simp [g, diskHardyTwoToTauCetiEquiv.apply_symm_apply]
        _ = Complex.DiskHardySpace.taylorCoeffCLM 2 k g :=
            hardyBasis_repr_diskHardyTwoToTauCetiEquiv g k
    rw [hcoeff]
  rw [hmem_equiv, mem_hardyLambdaSubmodule_iff_exists_muntzSpanClosure hΛ g]
  constructor
  · rintro ⟨fL2, hm, hae, hsum⟩
    exact ⟨fL2, hm, hae.trans hfg_disk.symm, hsum⟩
  · rintro ⟨fL2, hm, hae, hsum⟩
    exact ⟨fL2, hm, hae.trans hfg_disk, hsum⟩

/-- Witness verification that the paper's quadratic-exponent example
`exampleHardySq(z) = ∑' n, (n + 1)⁻¹ z ^ ((n + 1) ^ 2)` satisfies the `Theorem \ref{HS}`
characterization. -/
theorem exampleHardySq_satisfies_HS_characterization :
    ∃ fL2 : Lp ℂ 2 unitOpenMeasure,
      fL2 ∈ muntzSpanClosure (fun k : ℕ ↦ (sqExponentSeq k : ℝ))
        (fun k ↦ by linarith [isNatLKCondition_sqExponentSeq.isMuntzExpCondition.pos k]) ∧
      (fL2 : ℝ → ℂ) =ᵐ[unitOpenMeasure] (fun t : ℝ ↦ exampleHardySq (t : ℂ)) ∧
      Summable (fun n : ℕ ↦
        ‖⟪(muntzDual (fun k : ℕ ↦ (sqExponentSeq k : ℝ))
            (fun k ↦ by linarith [isNatLKCondition_sqExponentSeq.isMuntzExpCondition.pos k])
            n : Lp ℂ 2 unitOpenMeasure), fL2⟫_ℂ‖ ^ 2) :=
  (mem_hardyLambdaSubmodule_iff_exists_muntzSpanClosure
    isNatLKCondition_sqExponentSeq exampleHardySq).mp
    exampleHardySq_mem_hardyLambdaSubmodule

end MainTheoremHS

end Papers.arxiv_2505_24761
