module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "A
   note on Tricomi-type partial differential equations with white noise initial condition",
   arXiv:2509.11753v1, https://arxiv.org/abs/2509.11753v1, DOI:
   https://doi.org/10.1016/j.jde.2026.114176. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2509_11753.DeterministicComparison
public import Papers.arxiv_2509_11753.DeterministicTricomi
public import Papers.arxiv_2509_11753.MollifierNoise

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AeEq

/-!
# White Noise Tricomi-Type and Wave Stochastic Partial Differential Equations

This module formalizes the white-noise stochastic Cauchy problems from Sections 1 and 3 of
Bernardi–Lanconelli (`arXiv:2509.11753`):

1. **Tricomi SPDE (`tricomiARXIV.tex` Definition 1.2, Theorem 1.3, `\eqref{tricomi stoch}`)**:
   `SolvesTricomiStoch`, `tricomiStochSol`, well-posedness (`tricomiStochSol_solves`,
   `solvesTricomiStoch_unique`, `theorem_1_3_tricomi_white_noise`), and Erratum 1 for
   `\eqref{sol tric stoch}` (`tricomiStochSolPaper`, `tricomiStochSolPaper_zero_eq_half_wave`,
   exact `L^2` gap `t / 8`, and failure to solve `\eqref{tricomi stoch}` at `α = 0`).
2. **Perturbed Tricomi SPDE (`tricomiARXIV.tex` Theorem 1.5, `\eqref{SPDE 2}`)**:
   `SolvesTricomiPerturbedStoch`, strong ill-posedness `tricomiPerturbedStoch_no_measurable_limit`
   (refuting `L^2` convergence to any function `Vtx : Ω → ℝ` via Fatou's lemma), and
   `tricomiPerturbedStoch_not_exists`.
3. **Classical and Perturbed Wave SPDEs (`\eqref{wave}`, `\eqref{solution wave}`,
   `\eqref{wave +}`)**:
   `SolvesWaveStoch`, `waveStochSol`, `waveStochSol_eq_BM_diff`, `waveStochSol_integral_sq`,
   `SolvesWavePerturbedStoch`, `wavePerturbedStochSol`, `wavePerturbedStochSol_integral_sq`, and
   the joint non-vacuity witness `white_noise_spde_nonvacuity`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_11753

/-! ### 1. General Kernel-SPDE Approximation and Isometry Helpers -/

section PrivateKernelHelpers

private lemma integrable_of_memLp_two_of_hasCompactSupport {k : ℝ → ℝ}
    (hk2 : MemLp k 2 volume) (hkc : HasCompactSupport k) :
    Integrable k volume := by
  obtain ⟨R, hR⟩ := hkc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  exact memLp_one_iff_integrable.mp <|
    hk2.mono_exponent_of_measure_support_ne_top (s := Metric.closedBall 0 R)
      (fun y hy ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hR hmem))
      measure_closedBall_lt_top.ne one_le_two

private lemma intervalIntegral_mul_eq_integral {a b : ℝ} (hab : a ≤ b) {f k : ℝ → ℝ}
    (hk_out : ∀ y ∉ Set.Icc a b, k y = 0) :
    ∫ y in a..b, f y * k y = ∫ y, k y * f y := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
  congr 1
  ext y
  by_cases hy : y ∈ Set.Icc a b <;> simp [Set.indicator, hy, hk_out, mul_comm]

private lemma eLpNorm_whiteNoise_eq {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) (h : Lp ℝ 2 (volume : Measure ℝ)) :
    eLpNorm (W h) 2 P = ‖h‖ₑ := by
  have hW_iso := hW.isIsonormalProcess
  rw [← eLpNorm_congr_ae (hW_iso.coeFn_toL2Isometry h), ← Lp.eNorm_def]
  simp only [eNorm_eq_nnNorm, ENNReal.coe_inj]
  exact Subtype.ext (hW_iso.norm_toL2Isometry h)

private lemma kernel_mollified_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {k : ℝ → ℝ}
    (hk1 : Integrable k volume) (hkc : HasCompactSupport k)
    {Un : ℕ → Ω → ℝ}
    (hUn : ∀ n, Un n =ᵐ[P] fun om ↦ ∫ y, k y * mollifiedWhiteNoise ρ B n y om) (n : ℕ) :
    Un n =ᵐ[P] W ((mollifyKernel_memLp 2 hk1 hkc (hρ.contDiff n)
      (hρ.hasCompactSupport n)).toLp (mollifyKernel k (ρ n))) :=
  (hUn n).trans (integral_mul_mollifiedWhiteNoise_ae_eq hρ hW hB n hk1 hkc)

private lemma kernel_mollified_eLpNorm_eq {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {k : ℝ → ℝ}
    (hk1 : Integrable k volume) (hkc : HasCompactSupport k)
    {Un : ℕ → Ω → ℝ}
    (hUn : ∀ n, Un n =ᵐ[P] fun om ↦ ∫ y, k y * mollifiedWhiteNoise ρ B n y om) (n : ℕ) :
    eLpNorm (Un n) 2 P = eLpNorm (mollifyKernel k (ρ n)) 2 volume := by
  have hk_m := mollifyKernel_memLp 2 hk1 hkc (hρ.contDiff n) (hρ.hasCompactSupport n)
  rw [eLpNorm_congr_ae (kernel_mollified_ae_eq hW hB hρ hk1 hkc hUn n),
    eLpNorm_whiteNoise_eq hW (hk_m.toLp (mollifyKernel k (ρ n))), Lp.eNorm_def]
  exact eLpNorm_congr_ae hk_m.coeFn_toLp

private lemma kernel_spde_tendsto_eLpNorm {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {k : ℝ → ℝ}
    (hk2 : MemLp k 2 volume) (hkc : HasCompactSupport k)
    {Un : ℕ → Ω → ℝ}
    (hUn : ∀ n, Un n =ᵐ[P] fun om ↦ ∫ y, k y * mollifiedWhiteNoise ρ B n y om) :
    Tendsto (fun n ↦ eLpNorm (fun om ↦ Un n om - W (hk2.toLp k) om) 2 P) atTop (𝓝 0) := by
  have hk1 : Integrable k volume := integrable_of_memLp_two_of_hasCompactSupport hk2 hkc
  have hnorm_eq (n : ℕ) :
      eLpNorm (fun om ↦ Un n om - W (hk2.toLp k) om) 2 P =
        eLpNorm (fun z ↦ mollifyKernel k (ρ n) z - k z) 2 volume := by
    have hk_m := mollifyKernel_memLp 2 hk1 hkc (hρ.contDiff n) (hρ.hasCompactSupport n)
    have hdiff_ae : (fun om ↦ Un n om - W (hk2.toLp k) om) =ᵐ[P]
        W (hk_m.toLp (mollifyKernel k (ρ n)) - hk2.toLp k) := by
      filter_upwards [kernel_mollified_ae_eq hW hB hρ hk1 hkc hUn n] with om hom
      rw [hom, map_sub, Pi.sub_apply]
    rw [eLpNorm_congr_ae hdiff_ae, eLpNorm_whiteNoise_eq hW, Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hk_m.toLp (mollifyKernel k (ρ n))) (hk2.toLp k),
      hk_m.coeFn_toLp, hk2.coeFn_toLp] with z hz h1 h2
    rw [hz, Pi.sub_apply, h1, h2]
  simp_rw [hnorm_eq]
  exact mollifyKernel_tendsto_eLpNorm hρ one_le_two ENNReal.ofNat_ne_top hk2

private lemma kernel_spde_tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {k : ℝ → ℝ}
    (hk2 : MemLp k 2 volume) (hkc : HasCompactSupport k)
    {Un : ℕ → Ω → ℝ}
    (hUn : ∀ n, Un n =ᵐ[P] fun om ↦ ∫ y, k y * mollifiedWhiteNoise ρ B n y om) :
    Tendsto (fun n ↦ ∫ om, (Un n om - W (hk2.toLp k) om) ^ 2 ∂P) atTop (𝓝 0) := by
  have hk1 : Integrable k volume := integrable_of_memLp_two_of_hasCompactSupport hk2 hkc
  have hW_iso := hW.isIsonormalProcess
  have hg_mem (n : ℕ) : MemLp (fun om ↦ Un n om - W (hk2.toLp k) om) 2 P := by
    have hk_m := mollifyKernel_memLp 2 hk1 hkc (hρ.contDiff n) (hρ.hasCompactSupport n)
    have hdiff_ae : (fun om ↦ Un n om - W (hk2.toLp k) om) =ᵐ[P]
        W (hk_m.toLp (mollifyKernel k (ρ n)) - hk2.toLp k) := by
      filter_upwards [kernel_mollified_ae_eq hW hB hρ hk1 hkc hUn n] with om hom
      rw [hom, map_sub, Pi.sub_apply]
    exact (hW_iso.memLp _ ENNReal.ofNat_ne_top).ae_eq hdiff_ae.symm
  have ht := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (f := (0 : Ω → ℝ))
    (g := fun n om ↦ Un n om - W (hk2.toLp k) om) MemLp.zero hg_mem
    (by simpa [sub_zero] using kernel_spde_tendsto_eLpNorm hW hB hρ hk2 hkc hUn)
  simpa using ht

end PrivateKernelHelpers

/-! ### 2. Tricomi-Type White Noise SPDE and Erratum 1 -/

section TricomiSPDE

/-- A random field `U` solves the white-noise Tricomi Cauchy problem on `[0, ∞) × ℝ` with
parameter `α` if `B` is a continuous two-sided Brownian motion associated with `W`, each `U t x`
is measurable and in `L²(P)`, and for every mollifier sequence `ρ` and every sequence `Un` of
classical solutions to the mollified problems, `Un n t x → U t x` in `L²(P)`. -/
def SolvesTricomiStoch {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) : Prop :=
  IsContinuousTwoSidedBM W P B ∧
    (∀ t ≥ 0, ∀ x, Measurable (U t x) ∧ MemLp (U t x) 2 P) ∧
    ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Un : ℕ → ℝ → ℝ → Ω → ℝ),
      (∀ n om, IsClassicalTricomiSol α (fun y ↦ mollifiedWhiteNoise ρ B n y om)
        (fun t x ↦ Un n t x om)) →
      ∀ t ≥ 0, ∀ x,
        Tendsto (fun n ↦ eLpNorm (fun om ↦ Un n t x om - U t x om) 2 P) atTop (𝓝 0)

/-- Definitional expansion of `SolvesTricomiStoch`. -/
theorem solvesTricomiStoch_def {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) :
    SolvesTricomiStoch α W P B U =
      (IsContinuousTwoSidedBM W P B ∧
        (∀ t ≥ 0, ∀ x, Measurable (U t x) ∧ MemLp (U t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Un : ℕ → ℝ → ℝ → Ω → ℝ),
          (∀ n om, IsClassicalTricomiSol α (fun y ↦ mollifiedWhiteNoise ρ B n y om)
            (fun t x ↦ Un n t x om)) →
          ∀ t ≥ 0, ∀ x,
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Un n t x om - U t x om) 2 P) atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization of `SolvesTricomiStoch`. -/
@[simp]
theorem solvesTricomiStoch_iff {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) :
    SolvesTricomiStoch α W P B U ↔
      (IsContinuousTwoSidedBM W P B ∧
        (∀ t ≥ 0, ∀ x, Measurable (U t x) ∧ MemLp (U t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Un : ℕ → ℝ → ℝ → Ω → ℝ),
          (∀ n om, IsClassicalTricomiSol α (fun y ↦ mollifiedWhiteNoise ρ B n y om)
            (fun t x ↦ Un n t x om)) →
          ∀ t ≥ 0, ∀ x,
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Un n t x om - U t x om) 2 P) atTop (𝓝 0)) :=
  Iff.rfl

/-- Wiener-Itô solution `U(t, x) = W(tricomiKernel α t x)` of the white-noise Tricomi Cauchy
problem for `α ≥ 0`. -/
def tricomiStochSol {Ω : Type*} {α : ℝ} (hα : 0 ≤ α)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) : ℝ :=
  W ((tricomiKernel_memLp_two hα t x).toLp (tricomiKernel α t x)) om

/-- Definitional expansion of `tricomiStochSol`. -/
theorem tricomiStochSol_def {Ω : Type*} {α : ℝ} (hα : 0 ≤ α)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) :
    tricomiStochSol hα W =
      fun t x om ↦ W ((tricomiKernel_memLp_two hα t x).toLp (tricomiKernel α t x)) om := by
  rfl

/-- Pointwise evaluation of `tricomiStochSol`. -/
@[simp]
theorem tricomiStochSol_apply {Ω : Type*} {α : ℝ} (hα : 0 ≤ α)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) :
    tricomiStochSol hα W t x om =
      W ((tricomiKernel_memLp_two hα t x).toLp (tricomiKernel α t x)) om := by
  rfl

private lemma tricomi_classical_eq_kernel_integral {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} (hα : 0 ≤ α) {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {Un : ℕ → ℝ → ℝ → Ω → ℝ}
    (hUn : ∀ n om, IsClassicalTricomiSol α (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Un n t x om))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (n : ℕ) (om : Ω) :
    Un n t x om = ∫ y, tricomiKernel α t x y * mollifiedWhiteNoise ρ B n y om := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [((isClassicalTricomiSol_iff _ _ _).mp (hUn n om)).2.1 x |>.1]
    simp [tricomiKernel_apply]
  · have hφ : ContDiff ℝ 2 (fun y ↦ mollifiedWhiteNoise ρ B n y om) :=
      mollifiedWhiteNoise_contDiff_two hρ hB n om
    rw [isClassicalTricomiSol_unique hα (hUn n om) (tricomiSol_isClassicalTricomiSol hα hφ)
      t ht_pos.le x, tricomiSol_eq_integral hα ht_pos hφ x]
    refine intervalIntegral_mul_eq_integral (by linarith [xi_nonneg hα t]) fun y hy ↦ ?_
    rw [tricomiKernel_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht_pos h),
      Set.indicator_of_notMem hy]

/-- `tricomiStochSol hα W` solves the white-noise Tricomi Cauchy problem. -/
theorem tricomiStochSol_solves {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} (hα : 0 ≤ α) {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hW : IsGaussianWhiteNoise W P) (hB : IsContinuousTwoSidedBM W P B) :
    SolvesTricomiStoch α W P B (tricomiStochSol hα W) := by
  refine ⟨hB, fun t _ x ↦ ⟨hW.isIsonormalProcess.measurable _,
    hW.isIsonormalProcess.memLp _ ENNReal.ofNat_ne_top⟩, fun ρ hρ Un hUn t ht x ↦ ?_⟩
  exact kernel_spde_tendsto_eLpNorm hW hB hρ (tricomiKernel_memLp_two hα t x)
    (tricomiKernel_hasCompactSupport α t x)
    (fun n ↦ Eventually.of_forall fun om ↦
      tricomi_classical_eq_kernel_integral hα hB hρ hUn ht x n om)

/-- The mollified classical Tricomi solutions converge to `tricomiStochSol hα W` in
mean-square integral `∫ (Un - U)² dP → 0`. -/
theorem tricomiStochSol_tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} (hα : 0 ≤ α) {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hW : IsGaussianWhiteNoise W P) (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {Un : ℕ → ℝ → ℝ → Ω → ℝ}
    (hUn : ∀ n om, IsClassicalTricomiSol α (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Un n t x om))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Tendsto (fun n ↦ ∫ om, (Un n t x om - tricomiStochSol hα W t x om) ^ 2 ∂P) atTop (𝓝 0) :=
  kernel_spde_tendsto_integral_sq hW hB hρ (tricomiKernel_memLp_two hα t x)
    (tricomiKernel_hasCompactSupport α t x)
    (fun n ↦ Eventually.of_forall fun om ↦
      tricomi_classical_eq_kernel_integral hα hB hρ hUn ht x n om)

/-- `tricomiStochSol hα W` is a centered Gaussian random field on `ℝ × ℝ`. -/
theorem tricomiStochSol_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} (hα : 0 ≤ α) {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) :
    ProbabilityTheory.IsGaussianProcess
      (fun (p : ℝ × ℝ) om ↦ tricomiStochSol hα W p.1 p.2 om) P :=
  isGaussianProcess_of_isIsonormalProcess hW.isIsonormalProcess
    (fun p : ℝ × ℝ ↦ (tricomiKernel_memLp_two hα p.1 p.2).toLp (tricomiKernel α p.1 p.2))

/-- Exact second moment (variance) of `tricomiStochSol hα W t x`. -/
theorem tricomiStochSol_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} (hα : 0 ≤ α) {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) (t x : ℝ) :
    ∫ om, tricomiStochSol hα W t x om ^ 2 ∂P = ∫ y, tricomiKernel α t x y ^ 2 := by
  rw [tricomiStochSol_def, hW.isIsonormalProcess.integral_sq,
    (tricomiKernel_memLp_two hα t x).norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Any two solutions of `SolvesTricomiStoch α W P B` agree `P`-almost surely at every
`(t, x) ∈ [0, ∞) × ℝ`. -/
theorem solvesTricomiStoch_unique {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} (hα : 0 ≤ α) {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {U₁ U₂ : ℝ → ℝ → Ω → ℝ}
    (h₁ : SolvesTricomiStoch α W P B U₁) (h₂ : SolvesTricomiStoch α W P B U₂) :
    ∀ t ≥ 0, ∀ x, U₁ t x =ᵐ[P] U₂ t x := by
  obtain ⟨ρ, hρ⟩ := exists_isMollifierSeq
  let Un : ℕ → ℝ → ℝ → Ω → ℝ := fun n t x om ↦
    tricomiSol α (fun y ↦ mollifiedWhiteNoise ρ B n y om) t x
  have hUn : ∀ n om, IsClassicalTricomiSol α (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Un n t x om) :=
    fun n om ↦ tricomiSol_isClassicalTricomiSol hα (mollifiedWhiteNoise_contDiff_two hρ h₁.1 n om)
  intro t ht x
  exact MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub (by simp) le_rfl
    (h₁.2.2 ρ hρ Un hUn t ht x) (h₂.2.2 ρ hρ Un hUn t ht x)

/-- Well-posedness of the white-noise Tricomi Cauchy problem: existence, uniqueness, Gaussianity,
second moment, and `L²(P)` convergence of mollified solutions. -/
theorem theorem_1_3_tricomi_white_noise {Ω : Type*} [MeasurableSpace Ω]
    {α : ℝ} (hα : 0 ≤ α) {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hW : IsGaussianWhiteNoise W P) (hB : IsContinuousTwoSidedBM W P B) :
    SolvesTricomiStoch α W P B (tricomiStochSol hα W) ∧
      (∀ U, SolvesTricomiStoch α W P B U → ∀ t ≥ 0, ∀ x, U t x =ᵐ[P] tricomiStochSol hα W t x) ∧
      ProbabilityTheory.IsGaussianProcess
        (fun (p : ℝ × ℝ) om ↦ tricomiStochSol hα W p.1 p.2 om) P ∧
      (∀ t ≥ 0, ∀ x, ∫ om, tricomiStochSol hα W t x om ^ 2 ∂P =
        ∫ y, tricomiKernel α t x y ^ 2) ∧
      (∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Un : ℕ → ℝ → ℝ → Ω → ℝ),
        (∀ n om, IsClassicalTricomiSol α (fun y ↦ mollifiedWhiteNoise ρ B n y om)
          (fun t x ↦ Un n t x om)) →
        ∀ t ≥ 0, ∀ x,
          Tendsto (fun n ↦ ∫ om, (Un n t x om - tricomiStochSol hα W t x om) ^ 2 ∂P)
            atTop (𝓝 0)) :=
  ⟨tricomiStochSol_solves hα hW hB,
    fun _ hU t ht x ↦ solvesTricomiStoch_unique hα hU (tricomiStochSol_solves hα hW hB) t ht x,
    tricomiStochSol_isGaussianProcess hα hW,
    fun t _ x ↦ tricomiStochSol_integral_sq hα hW t x,
    fun _ hρ _ hUn _ ht x ↦ tricomiStochSol_tendsto_integral_sq hα hW hB hρ hUn ht x⟩

/-- Unrepaired paper integral kernel using `cGammaPaper`, which misses a factor of `2`. -/
def tricomiKernelPaper (α t x y : ℝ) : ℝ :=
  if 0 < t then Set.indicator (Set.Icc (x - xi α t) (x + xi α t))
    (fun y ↦ (t / (2 * xi α t)) * cGammaPaper (gamma α) *
      (1 - ((x - y) / xi α t) ^ 2) ^ (-gamma α)) y
  else 0

/-- Definitional expansion of `tricomiKernelPaper`. -/
theorem tricomiKernelPaper_def :
    tricomiKernelPaper = fun α t x y ↦
      if 0 < t then Set.indicator (Set.Icc (x - xi α t) (x + xi α t))
        (fun y ↦ (t / (2 * xi α t)) * cGammaPaper (gamma α) *
          (1 - ((x - y) / xi α t) ^ 2) ^ (-gamma α)) y
      else 0 := by
  rfl

/-- Pointwise evaluation of `tricomiKernelPaper`. -/
@[simp]
theorem tricomiKernelPaper_apply (α t x y : ℝ) :
    tricomiKernelPaper α t x y =
      if 0 < t then Set.indicator (Set.Icc (x - xi α t) (x + xi α t))
        (fun y ↦ (t / (2 * xi α t)) * cGammaPaper (gamma α) *
          (1 - ((x - y) / xi α t) ^ 2) ^ (-gamma α)) y
      else 0 := by
  rfl

private lemma tricomiKernelPaper_eq_half_tricomiKernel (α t x y : ℝ) :
    tricomiKernelPaper α t x y = (1 / 2 : ℝ) * tricomiKernel α t x y := by
  rw [tricomiKernelPaper_apply, tricomiKernel_apply]
  split_ifs with ht
  · by_cases hy : y ∈ Set.Icc (x - xi α t) (x + xi α t)
    · simp only [Set.indicator_of_mem hy, cGamma_apply]
      ring
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  · simp

/-- `tricomiKernelPaper α t x` belongs to `L²(ℝ)` for `α ≥ 0`. -/
theorem tricomiKernelPaper_memLp_two {α : ℝ} (hα : 0 ≤ α) (t x : ℝ) :
    MemLp (tricomiKernelPaper α t x) 2 volume := by
  have heq : tricomiKernelPaper α t x = fun y ↦ (1 / 2 : ℝ) * tricomiKernel α t x y :=
    funext (tricomiKernelPaper_eq_half_tricomiKernel α t x)
  rw [heq]
  exact (tricomiKernel_memLp_two hα t x).const_mul (1 / 2 : ℝ)

/-- Literal paper stochastic formula using `cGammaPaper`. -/
def tricomiStochSolPaper {Ω : Type*} (α : ℝ) (hα : 0 ≤ α)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) : ℝ :=
  W ((tricomiKernelPaper_memLp_two hα t x).toLp (tricomiKernelPaper α t x)) om

/-- Definitional expansion of `tricomiStochSolPaper`. -/
theorem tricomiStochSolPaper_def {Ω : Type*} (α : ℝ) (hα : 0 ≤ α)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) :
    tricomiStochSolPaper α hα W = fun t x om ↦
      W ((tricomiKernelPaper_memLp_two hα t x).toLp (tricomiKernelPaper α t x)) om := by
  rfl

/-- Pointwise evaluation of `tricomiStochSolPaper`. -/
@[simp]
theorem tricomiStochSolPaper_apply {Ω : Type*} (α : ℝ) (hα : 0 ≤ α)
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) :
    tricomiStochSolPaper α hα W t x om =
      W ((tricomiKernelPaper_memLp_two hα t x).toLp (tricomiKernelPaper α t x)) om := by
  rfl

end TricomiSPDE

/-! ### 3. Perturbed Tricomi White Noise SPDE: Ill-Posedness -/

section PerturbedTricomiSPDE

/-- A random field `V` solves the perturbed white-noise Tricomi Cauchy problem on `[0, ∞) × ℝ`
if `B` is a continuous two-sided Brownian motion associated with `W`, each `V t x` is measurable
and in `L²(P)`, and for every mollifier sequence `ρ` and every sequence `Vn` of classical
solutions to the mollified perturbed Tricomi problems, `Vn n t x → V t x` in `L²(P)`. -/
def SolvesTricomiPerturbedStoch {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ) : Prop :=
  IsContinuousTwoSidedBM W P B ∧
    (∀ t ≥ 0, ∀ x, Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
    ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
      (∀ n om, IsClassicalTricomiPerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
        (fun t x ↦ Vn n t x om)) →
      ∀ t ≥ 0, ∀ x,
        Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)

/-- Definitional expansion of `SolvesTricomiPerturbedStoch`. -/
theorem solvesTricomiPerturbedStoch_def {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ) :
    SolvesTricomiPerturbedStoch W P B V =
      (IsContinuousTwoSidedBM W P B ∧
        (∀ t ≥ 0, ∀ x, Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
          (∀ n om, IsClassicalTricomiPerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
            (fun t x ↦ Vn n t x om)) →
          ∀ t ≥ 0, ∀ x,
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization of `SolvesTricomiPerturbedStoch`. -/
@[simp]
theorem solvesTricomiPerturbedStoch_iff {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ) :
    SolvesTricomiPerturbedStoch W P B V ↔
      (IsContinuousTwoSidedBM W P B ∧
        (∀ t ≥ 0, ∀ x, Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
          (∀ n om, IsClassicalTricomiPerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
            (fun t x ↦ Vn n t x om)) →
          ∀ t ≥ 0, ∀ x,
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)) :=
  Iff.rfl

private lemma tricomiPerturbed_classical_eq_kernel_integral {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {Vn : ℕ → ℝ → ℝ → Ω → ℝ}
    (hVn : ∀ n om, IsClassicalTricomiPerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Vn n t x om))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (n : ℕ) (om : Ω) :
    Vn n t x om = ∫ y, tricomiPerturbedKernel t x y * mollifiedWhiteNoise ρ B n y om := by
  have hφ : ContDiff ℝ 2 (fun y ↦ mollifiedWhiteNoise ρ B n y om) :=
    mollifiedWhiteNoise_contDiff_two hρ hB n om
  rw [isClassicalTricomiPerturbedSol_unique (hVn n om) (tricomiPerturbedSol_isClassical hφ)
    t ht x, tricomiPerturbedSol_eq_integral _ ht x]
  refine integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)

/-- **Strong ill-posedness**: for every `t > 0`, `x : ℝ`, mollifier sequence `ρ`, mollified
classical solutions `Vn`, and arbitrary function `Vtx : Ω → ℝ` (without assuming `Measurable Vtx`
or `Vtx ∈ L²(P)`), `Vn n t x` cannot converge to `Vtx` in `L²(P)`. -/
theorem tricomiPerturbedStoch_no_measurable_limit {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {Vn : ℕ → ℝ → ℝ → Ω → ℝ}
    (hVn : ∀ n om, IsClassicalTricomiPerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Vn n t x om))
    {t : ℝ} (ht : 0 < t) (x : ℝ) {Vtx : Ω → ℝ} :
    ¬ Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - Vtx om) 2 P) atTop (𝓝 0) := by
  intro htend
  let k : ℝ → ℝ := tricomiPerturbedKernel t x
  have hk1 : Integrable k volume := tricomiPerturbedKernel_integrable t x
  have hkc : HasCompactSupport k := tricomiPerturbedKernel_hasCompactSupport t x
  have hk_m1 : MemLp k 1 volume := memLp_one_iff_integrable.mpr hk1
  have hVn_norm (n : ℕ) : eLpNorm (fun om ↦ Vn n t x om) 2 P =
      eLpNorm (mollifyKernel k (ρ n)) 2 volume :=
    kernel_mollified_eLpNorm_eq hW hB hρ hk1 hkc
      (fun m ↦ Eventually.of_forall fun om ↦
        tricomiPerturbed_classical_eq_kernel_integral hB hρ hVn ht.le x m om) n
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp htend) 1 one_pos
  let C : ℝ≥0∞ := 2 + eLpNorm (mollifyKernel k (ρ N)) 2 volume
  have hN_mem := mollifyKernel_memLp 2 hk1 hkc (hρ.contDiff N) (hρ.hasCompactSupport N)
  have hC_lt_top : C < ⊤ := ENNReal.add_lt_top.mpr ⟨by simp, hN_mem.eLpNorm_lt_top⟩
  have hbd : ∀ n ≥ N, eLpNorm (mollifyKernel k (ρ n)) 2 volume ≤ C := by
    intro n hn
    rw [← hVn_norm n]
    have h1 : eLpNorm (fun om ↦ Vn n t x om - Vn N t x om) 2 P ≤ 2 := by
      have heq : (fun om ↦ Vn n t x om - Vn N t x om) =
          (fun om ↦ Vn n t x om - Vtx om) - (fun om ↦ Vn N t x om - Vtx om) := by
        ext om; simp only [Pi.sub_apply]; ring
      rw [heq]
      exact (eLpNorm_sub_le one_le_two).trans
        ((add_le_add (hN n hn) (hN N le_rfl)).trans (by norm_num))
    have heq2 : (fun om ↦ Vn n t x om) =
        (fun om ↦ Vn n t x om - Vn N t x om) + (fun om ↦ Vn N t x om) := by
      ext om; simp only [Pi.add_apply]; ring
    rw [heq2]
    exact (eLpNorm_add_le' 2).trans <| by
      rw [ENNReal.LpAddConst_of_one_le one_le_two, one_mul, hVn_norm N]
      exact add_le_add h1 le_rfl
  have htend1 : Tendsto (fun n ↦ eLpNorm (fun z ↦ mollifyKernel k (ρ n) z - k z) 1 volume)
      atTop (𝓝 0) :=
    mollifyKernel_tendsto_eLpNorm hρ le_rfl (by simp) hk_m1
  have htendM : TendstoInMeasure volume (fun n ↦ mollifyKernel k (ρ n)) atTop k :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero htend1
  obtain ⟨ns, hns_mono, hns_ae⟩ := htendM.exists_seq_tendsto_ae
  have hns_ge (i : ℕ) : i ≤ ns i := hns_mono.id_le i
  have hlint_bd : ∀ i ≥ N, ∫⁻ z, ‖mollifyKernel k (ρ (ns i)) z‖ₑ ^ (2 : ℝ) ∂volume ≤
      C ^ (2 : ℝ) := by
    intro i hi
    have hm_i : Measurable (mollifyKernel k (ρ (ns i))) :=
      (mollifyKernel_contDiff hk1 hkc (hρ.contDiff (ns i))
        (hρ.hasCompactSupport (ns i))).1.continuous.measurable
    have heLp : (∫⁻ z, ‖mollifyKernel k (ρ (ns i)) z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤ C := by
      rw [← eLpNorm'_eq_lintegral_eNorm, ← ENNReal.toReal_ofNat (2 : ℕ),
        ← eLpNorm_eq_eLpNorm' (by simp) ENNReal.ofNat_ne_top hm_i.aestronglyMeasurable]
      exact hbd (ns i) (hi.trans (hns_ge i))
    have hpow := ENNReal.rpow_le_rpow heLp (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hpow
  have hliminf_le :
      liminf (fun i ↦ ∫⁻ z, ‖mollifyKernel k (ρ (ns i)) z‖ₑ ^ (2 : ℝ) ∂volume) atTop ≤
        C ^ (2 : ℝ) := by
    refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨i, hbi, hiC⟩ := (hb.and (eventually_atTop.mpr ⟨N, hlint_bd⟩)).exists
    exact hbi.trans hiC
  have h_ae_liminf : ∀ᵐ z ∂volume,
      ‖k z‖ₑ ^ (2 : ℝ) = liminf (fun i ↦ ‖mollifyKernel k (ρ (ns i)) z‖ₑ ^ (2 : ℝ)) atTop := by
    filter_upwards [hns_ae] with z hz
    have ht_enorm : Tendsto (fun i ↦ ‖mollifyKernel k (ρ (ns i)) z‖ₑ ^ (2 : ℝ)) atTop
        (𝓝 (‖k z‖ₑ ^ (2 : ℝ))) :=
      ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto).comp
        (continuous_eNorm.continuousAt.tendsto.comp hz)
    exact ht_enorm.liminf_eq.symm
  have h_meas (i : ℕ) : AEMeasurable (fun z ↦ ‖mollifyKernel k (ρ (ns i)) z‖ₑ ^ (2 : ℝ)) volume :=
    ((mollifyKernel_contDiff hk1 hkc (hρ.contDiff (ns i))
      (hρ.hasCompactSupport (ns i))).1.continuous.measurable.eNorm.pow_const _).aemeasurable
  have hk_lint : ∫⁻ z, ‖k z‖ₑ ^ (2 : ℝ) ∂volume ≤ C ^ (2 : ℝ) := by
    calc ∫⁻ z, ‖k z‖ₑ ^ (2 : ℝ) ∂volume
        = ∫⁻ z, liminf (fun i ↦ ‖mollifyKernel k (ρ (ns i)) z‖ₑ ^ (2 : ℝ)) atTop ∂volume :=
          lintegral_congr_ae h_ae_liminf
      _ ≤ liminf (fun i ↦ ∫⁻ z, ‖mollifyKernel k (ρ (ns i)) z‖ₑ ^ (2 : ℝ) ∂volume) atTop :=
          lintegral_liminf_le' h_meas
      _ ≤ C ^ (2 : ℝ) := hliminf_le
  have hk_lt_top : ∫⁻ z, ‖k z‖ₑ ^ (2 : ℝ) ∂volume < ⊤ :=
    hk_lint.trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hC_lt_top.ne)
  have hk_mem2 : MemLp (tricomiPerturbedKernel t x) 2 volume := by
    rw [MemLp, eLpNorm_eq_eLpNorm' (by simp) ENNReal.ofNat_ne_top hk1.aestronglyMeasurable,
      ENNReal.toReal_ofNat, eLpNorm'_eq_lintegral_eNorm]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hk_lt_top.ne
  exact tricomiPerturbedKernel_not_memLp_two ht x hk_mem2

/-- The perturbed white-noise Tricomi Cauchy problem admits no solution for any Gaussian white
noise `W` and associated continuous two-sided Brownian motion `B`. -/
theorem tricomiPerturbedStoch_not_exists {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B) :
    ¬ ∃ V, SolvesTricomiPerturbedStoch W P B V := by
  rintro ⟨V, hV⟩
  obtain ⟨ρ, hρ⟩ := exists_isMollifierSeq
  let Vn : ℕ → ℝ → ℝ → Ω → ℝ := fun n t x om ↦
    tricomiPerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om) t x
  have hVn : ∀ n om, IsClassicalTricomiPerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Vn n t x om) :=
    fun n om ↦ tricomiPerturbedSol_isClassical (mollifiedWhiteNoise_contDiff_two hρ hB n om)
  exact tricomiPerturbedStoch_no_measurable_limit hW hB hρ hVn zero_lt_one 0
    (hV.2.2 ρ hρ Vn hVn 1 zero_le_one 0)

end PerturbedTricomiSPDE

/-! ### 4. Classical Wave and Perturbed Wave White Noise SPDEs -/

section WaveAndPerturbedWaveSPDE

/-- A random field `U` solves the white-noise wave Cauchy problem on `[0, ∞) × ℝ` if `B` is a
continuous two-sided Brownian motion associated with `W`, each `U t x` is measurable and in
`L²(P)`, and mollified classical wave solutions converge to `U t x` in `L²(P)`. -/
def SolvesWaveStoch {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) : Prop :=
  IsContinuousTwoSidedBM W P B ∧
    (∀ t ≥ 0, ∀ x, Measurable (U t x) ∧ MemLp (U t x) 2 P) ∧
    ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Un : ℕ → ℝ → ℝ → Ω → ℝ),
      (∀ n om, IsClassicalWaveSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
        (fun t x ↦ Un n t x om)) →
      ∀ t ≥ 0, ∀ x,
        Tendsto (fun n ↦ eLpNorm (fun om ↦ Un n t x om - U t x om) 2 P) atTop (𝓝 0)

/-- Definitional expansion of `SolvesWaveStoch`. -/
theorem solvesWaveStoch_def {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) :
    SolvesWaveStoch W P B U =
      (IsContinuousTwoSidedBM W P B ∧
        (∀ t ≥ 0, ∀ x, Measurable (U t x) ∧ MemLp (U t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Un : ℕ → ℝ → ℝ → Ω → ℝ),
          (∀ n om, IsClassicalWaveSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
            (fun t x ↦ Un n t x om)) →
          ∀ t ≥ 0, ∀ x,
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Un n t x om - U t x om) 2 P) atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization of `SolvesWaveStoch`. -/
@[simp]
theorem solvesWaveStoch_iff {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (U : ℝ → ℝ → Ω → ℝ) :
    SolvesWaveStoch W P B U ↔
      (IsContinuousTwoSidedBM W P B ∧
        (∀ t ≥ 0, ∀ x, Measurable (U t x) ∧ MemLp (U t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Un : ℕ → ℝ → ℝ → Ω → ℝ),
          (∀ n om, IsClassicalWaveSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
            (fun t x ↦ Un n t x om)) →
          ∀ t ≥ 0, ∀ x,
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Un n t x om - U t x om) 2 P) atTop (𝓝 0)) :=
  Iff.rfl

/-- Wiener-Itô solution `U(t, x) = W(waveKernel t x)` of the white-noise wave equation. -/
def waveStochSol {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) : ℝ :=
  W ((waveKernel_memLp_two t x).toLp (waveKernel t x)) om

/-- Definitional expansion of `waveStochSol`. -/
theorem waveStochSol_def {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) :
    waveStochSol W = fun t x om ↦
      W ((waveKernel_memLp_two t x).toLp (waveKernel t x)) om := by
  rfl

/-- Pointwise evaluation of `waveStochSol`. -/
@[simp]
theorem waveStochSol_apply {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) :
    waveStochSol W t x om = W ((waveKernel_memLp_two t x).toLp (waveKernel t x)) om := by
  rfl

private lemma wave_classical_eq_kernel_integral {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {Un : ℕ → ℝ → ℝ → Ω → ℝ}
    (hUn : ∀ n om, IsClassicalWaveSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Un n t x om))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (n : ℕ) (om : Ω) :
    Un n t x om = ∫ y, waveKernel t x y * mollifiedWhiteNoise ρ B n y om := by
  have hφ : ContDiff ℝ 1 (fun y ↦ mollifiedWhiteNoise ρ B n y om) :=
    (mollifiedWhiteNoise_contDiff_two hρ hB n om).of_le (by norm_num)
  rw [isClassicalWaveSol_unique (hUn n om) (waveSol_isClassical hφ) t ht x,
    waveSol_eq_integral _ ht x]
  refine integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)

/-- `waveStochSol W` solves the white-noise wave Cauchy problem. -/
theorem waveStochSol_solves {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hW : IsGaussianWhiteNoise W P) (hB : IsContinuousTwoSidedBM W P B) :
    SolvesWaveStoch W P B (waveStochSol W) := by
  refine ⟨hB, fun t _ x ↦ ⟨hW.isIsonormalProcess.measurable _,
    hW.isIsonormalProcess.memLp _ ENNReal.ofNat_ne_top⟩, fun ρ hρ Un hUn t ht x ↦ ?_⟩
  exact kernel_spde_tendsto_eLpNorm hW hB hρ (waveKernel_memLp_two t x)
    (waveKernel_hasCompactSupport t x)
    (fun n ↦ Eventually.of_forall fun om ↦
      wave_classical_eq_kernel_integral hB hρ hUn ht x n om)

/-- Any two solutions of `SolvesWaveStoch W P B` agree `P`-almost surely on `[0, ∞) × ℝ`. -/
theorem solvesWaveStoch_unique {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {U₁ U₂ : ℝ → ℝ → Ω → ℝ}
    (h₁ : SolvesWaveStoch W P B U₁) (h₂ : SolvesWaveStoch W P B U₂) :
    ∀ t ≥ 0, ∀ x, U₁ t x =ᵐ[P] U₂ t x := by
  obtain ⟨ρ, hρ⟩ := exists_isMollifierSeq
  let Un : ℕ → ℝ → ℝ → Ω → ℝ := fun n t x om ↦
    waveSol (fun y ↦ mollifiedWhiteNoise ρ B n y om) t x
  have hUn : ∀ n om, IsClassicalWaveSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Un n t x om) :=
    fun n om ↦ waveSol_isClassical ((mollifiedWhiteNoise_contDiff_two hρ h₁.1 n om).of_le
      (by norm_num))
  intro t ht x
  exact MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub (by simp) le_rfl
    (h₁.2.2 ρ hρ Un hUn t ht x) (h₂.2.2 ρ hρ Un hUn t ht x)

private lemma signedIndicatorLp_ae_eq (a : ℝ) :
    (signedIndicatorLp a : ℝ → ℝ) =ᵐ[volume]
      fun y ↦ if 0 ≤ a then (Set.Ioc 0 a).indicator (fun _ ↦ (1 : ℝ)) y
        else -(Set.Ioc a 0).indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases ha : 0 ≤ a
  · rw [signedIndicatorLp_of_nonneg ha]
    filter_upwards [indicatorConstLp_coeFn (μ := volume) (p := 2) (s := Set.Ioc 0 a)
      (hs := measurableSet_Ioc) (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℝ))] with y hy
    simp [ha, hy]
  · have ha' : a < 0 := not_le.mp ha
    rw [signedIndicatorLp_of_neg ha']
    filter_upwards [Lp.coeFn_neg (indicatorConstLp 2 (s := Set.Ioc a 0) measurableSet_Ioc
        measure_Ioc_lt_top.ne (1 : ℝ)),
      indicatorConstLp_coeFn (μ := volume) (p := 2) (s := Set.Ioc a 0)
        (hs := measurableSet_Ioc) (hμs := measure_Ioc_lt_top.ne) (c := (1 : ℝ))] with y hneg hind
    rw [hneg, Pi.neg_apply, hind, ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]

/-- For `t ≥ 0`, `waveStochSol W t x` agrees `P`-almost surely with `(1/2)(B(x+t) - B(x-t))`. -/
theorem waveStochSol_eq_BM_diff {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    waveStochSol W t x =ᵐ[P] fun om ↦ (1 / 2 : ℝ) * (B (x + t) om - B (x - t) om) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hk0 : (waveKernel_memLp_two 0 x).toLp (waveKernel 0 x) = 0 := by
      apply Lp.ext
      filter_upwards [(waveKernel_memLp_two 0 x).coeFn_toLp,
        Lp.coeFn_zero ℝ 2 volume] with y hy _
      simp [hy, waveKernel_apply]
    filter_upwards with om
    simp [waveStochSol_apply, hk0]
  · have hlp_eq : (waveKernel_memLp_two t x).toLp (waveKernel t x) =
        (1 / 2 : ℝ) • (signedIndicatorLp (x + t) - signedIndicatorLp (x - t)) := by
      apply Lp.ext
      have hne_pt : ∀ᵐ y : ℝ ∂volume, y ≠ x - t := ae_iff.mpr (by simp)
      filter_upwards [(waveKernel_memLp_two t x).coeFn_toLp,
        Lp.coeFn_smul (1 / 2 : ℝ) (signedIndicatorLp (x + t) - signedIndicatorLp (x - t)),
        Lp.coeFn_sub (signedIndicatorLp (x + t)) (signedIndicatorLp (x - t)),
        signedIndicatorLp_ae_eq (x + t), signedIndicatorLp_ae_eq (x - t), hne_pt] with
        y hwk hsmul hsub ha hb hy_ne
      rw [hwk, hsmul, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, ha, hb, waveKernel_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos.not_ge)]
      let f : ℝ → ℝ := fun a ↦
        if 0 ≤ a then (Set.Ioc 0 a).indicator (fun _ ↦ (1 : ℝ)) y
        else -(Set.Ioc a 0).indicator (fun _ ↦ (1 : ℝ)) y
      have hind_eq : f (x + t) - f (x - t) =
          (Set.Icc (x - t) (x + t)).indicator (fun _ ↦ (1 : ℝ)) y := by
        by_cases hy0 : 0 < y
        · have hf (a : ℝ) : f a = if y ≤ a then 1 else 0 := by
            by_cases ha0 : 0 ≤ a <;> by_cases hya : y ≤ a
            · simp [f, ha0, Set.indicator, Set.mem_Ioc, hy0, hya]
            · simp [f, ha0, Set.indicator, Set.mem_Ioc, hya]
            · exact absurd (hy0.trans_le hya).le ha0
            · simp [f, ha0, Set.indicator, Set.mem_Ioc, hy0.not_ge, hya]
          rw [hf (x + t), hf (x - t)]
          by_cases hmem : y ∈ Set.Icc (x - t) (x + t)
          · have hlt : ¬ y ≤ x - t := not_le.mpr (lt_of_le_of_ne hmem.1 hy_ne.symm)
            simp [Set.indicator_of_mem hmem, hmem.2, hlt]
          · simp only [Set.indicator_of_notMem hmem]
            by_cases h1 : y ≤ x + t
            · have h2 : y ≤ x - t := by
                by_contra hnot
                exact hmem ⟨(not_le.mp hnot).le, h1⟩
              simp [h1, h2]
            · have h2 : ¬ y ≤ x - t := fun h ↦ h1 (by linarith)
              simp [h1, h2]
        · have hy0' : y ≤ 0 := not_lt.mp hy0
          have hf (a : ℝ) : f a = if a < y then -1 else 0 := by
            by_cases ha0 : 0 ≤ a <;> by_cases hay : a < y
            · exact absurd (ha0.trans_lt hay) hy0
            · simp [f, ha0, Set.indicator, Set.mem_Ioc, hy0, hay]
            · simp [f, ha0, Set.indicator, Set.mem_Ioc, hay, hy0']
            · simp [f, ha0, Set.indicator, Set.mem_Ioc, hay]
          rw [hf (x + t), hf (x - t)]
          by_cases hmem : y ∈ Set.Icc (x - t) (x + t)
          · have hlt : x - t < y := lt_of_le_of_ne hmem.1 hy_ne.symm
            have hnot : ¬ x + t < y := not_lt.mpr hmem.2
            simp [Set.indicator_of_mem hmem, hlt, hnot]
          · simp only [Set.indicator_of_notMem hmem]
            by_cases h1 : x + t < y
            · have h2 : x - t < y := by linarith
              simp [h1, h2]
            · have h2 : ¬ x - t < y := fun h ↦ hmem ⟨h.le, not_lt.mp h1⟩
              simp [h1, h2]
      rw [show (if 0 ≤ x + t then (Set.Ioc 0 (x + t)).indicator (fun _ ↦ (1 : ℝ)) y
            else -(Set.Ioc (x + t) 0).indicator (fun _ ↦ (1 : ℝ)) y) -
          (if 0 ≤ x - t then (Set.Ioc 0 (x - t)).indicator (fun _ ↦ (1 : ℝ)) y
            else -(Set.Ioc (x - t) 0).indicator (fun _ ↦ (1 : ℝ)) y) =
          f (x + t) - f (x - t) from rfl, hind_eq]
      by_cases hy : y ∈ Set.Icc (x - t) (x + t)
      · simp [Set.indicator_of_mem hy, one_div]
      · simp [Set.indicator_of_notMem hy]
    filter_upwards [hB.ae_eq (x + t), hB.ae_eq (x - t)] with om hp hm
    rw [waveStochSol_apply, hlp_eq, map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      hp, hm]

/-- Exact second moment of `waveStochSol W t x`: `E[U(t, x)²] = t / 2` for `t ≥ 0`. -/
theorem waveStochSol_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    ∫ om, waveStochSol W t x om ^ 2 ∂P = t / 2 := by
  rw [waveStochSol_def]
  dsimp only
  rw [hW.isIsonormalProcess.integral_sq, (waveKernel_memLp_two t x).norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [waveKernel_apply]
  · have hsq : (fun y ↦ waveKernel t x y ^ 2) =
        Set.indicator (Set.Icc (x - t) (x + t)) (fun _ ↦ (1 / 4 : ℝ)) := by
      ext y
      rw [waveKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h ht_pos.not_ge)]
      by_cases hy : y ∈ Set.Icc (x - t) (x + t) <;> simp [Set.indicator, hy]; norm_num
    rw [hsq, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by linarith), smul_eq_mul]
    ring

/-- At `α = 0`, `tricomiStochSol` coincides with `waveStochSol`. -/
theorem tricomiStochSol_zero_eq_waveStochSol {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) :
    tricomiStochSol (α := 0) le_rfl W t x om = waveStochSol W t x om := by
  have hk_eq : tricomiKernel 0 t x = waveKernel t x := by
    ext y
    rw [tricomiKernel_apply, waveKernel_apply]
    by_cases ht : 0 < t
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h ht.not_ge),
        xi_zero_alpha ht.le, gamma_zero, cGamma_zero, neg_zero]
      by_cases hy : y ∈ Set.Icc (x - t) (x + t)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.rpow_zero, mul_one, mul_one,
          mul_comm 2 t, ← div_div, div_self ht.ne', one_div]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht),
        ite_eq_left_iff.mpr (fun h ↦ absurd (not_lt.mp ht) h)]
  have hlp : (tricomiKernel_memLp_two (α := 0) le_rfl t x).toLp (tricomiKernel 0 t x) =
      (waveKernel_memLp_two t x).toLp (waveKernel t x) := by
    apply Lp.ext
    filter_upwards [(tricomiKernel_memLp_two (α := 0) le_rfl t x).coeFn_toLp,
      (waveKernel_memLp_two t x).coeFn_toLp] with y h1 h2
    rw [h1, h2, hk_eq]
  rw [tricomiStochSol_apply, waveStochSol_apply, hlp]

/-- At `α = 0`, the literal paper formula `tricomiStochSolPaper` equals `(1 / 2) * waveStochSol`,
has exact `L²(P)` gap `t / 8 > 0` for `t > 0`, and fails to solve `SolvesTricomiStoch 0 W P B`. -/
theorem tricomiStochSolPaper_zero_eq_half_wave {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hW : IsGaussianWhiteNoise W P) (hB : IsContinuousTwoSidedBM W P B) :
    (∀ t x om, tricomiStochSolPaper 0 le_rfl W t x om = (1 / 2 : ℝ) * waveStochSol W t x om) ∧
      (∀ {t : ℝ}, 0 < t → ∀ x,
        ∫ om, (waveStochSol W t x om - tricomiStochSolPaper 0 le_rfl W t x om) ^ 2 ∂P = t / 8 ∧
        0 < ∫ om, (waveStochSol W t x om - tricomiStochSolPaper 0 le_rfl W t x om) ^ 2 ∂P) ∧
      ¬ SolvesTricomiStoch 0 W P B (tricomiStochSolPaper 0 le_rfl W) := by
  have heq : ∀ t x om,
      tricomiStochSolPaper 0 le_rfl W t x om = (1 / 2 : ℝ) * waveStochSol W t x om := by
    intro t x om
    have hlp : (tricomiKernelPaper_memLp_two (α := 0) le_rfl t x).toLp
        (tricomiKernelPaper 0 t x) =
        (1 / 2 : ℝ) •
          (tricomiKernel_memLp_two (α := 0) le_rfl t x).toLp (tricomiKernel 0 t x) := by
      apply Lp.ext
      filter_upwards [(tricomiKernelPaper_memLp_two (α := 0) le_rfl t x).coeFn_toLp,
        Lp.coeFn_smul (1 / 2 : ℝ)
          ((tricomiKernel_memLp_two (α := 0) le_rfl t x).toLp (tricomiKernel 0 t x)),
        (tricomiKernel_memLp_two (α := 0) le_rfl t x).coeFn_toLp] with y h1 hsm h2
      rw [h1, hsm, Pi.smul_apply, smul_eq_mul, h2, tricomiKernelPaper_eq_half_tricomiKernel]
    rw [tricomiStochSolPaper_apply, hlp, map_smul, Pi.smul_apply, smul_eq_mul,
      ← tricomiStochSol_apply (α := 0) le_rfl W t x om, tricomiStochSol_zero_eq_waveStochSol]
  have hgap : ∀ {t : ℝ}, 0 < t → ∀ x,
      ∫ om, (waveStochSol W t x om - tricomiStochSolPaper 0 le_rfl W t x om) ^ 2 ∂P = t / 8 ∧
      0 < ∫ om, (waveStochSol W t x om - tricomiStochSolPaper 0 le_rfl W t x om) ^ 2 ∂P := by
    intro t ht x
    have hfn : (fun om ↦ (waveStochSol W t x om - tricomiStochSolPaper 0 le_rfl W t x om) ^ 2) =
        fun om ↦ (1 / 4 : ℝ) * waveStochSol W t x om ^ 2 := by
      ext om
      rw [heq t x om]
      ring
    rw [hfn, integral_const_mul, waveStochSol_integral_sq hW ht.le x]
    have hval : (1 / 4 : ℝ) * (t / 2) = t / 8 := by ring
    rw [hval]
    exact ⟨rfl, by linarith⟩
  refine ⟨heq, hgap, fun hsol ↦ ?_⟩
  have huniq := solvesTricomiStoch_unique le_rfl hsol (tricomiStochSol_solves le_rfl hW hB)
    1 zero_le_one 0
  have hae0 : (fun om ↦
      (waveStochSol W 1 0 om - tricomiStochSolPaper 0 le_rfl W 1 0 om) ^ 2) =ᵐ[P] 0 := by
    filter_upwards [huniq] with om hom
    rw [← tricomiStochSol_zero_eq_waveStochSol W 1 0 om, hom]
    simp
  have hint0 :
      ∫ om, (waveStochSol W 1 0 om - tricomiStochSolPaper 0 le_rfl W 1 0 om) ^ 2 ∂P = 0 :=
    (integral_congr_ae hae0).trans (by simp)
  linarith [(hgap zero_lt_one 0).2]

/-- A random field `V` solves the white-noise perturbed wave Cauchy problem on `[0, ∞) × ℝ` if
`B` is a continuous two-sided Brownian motion associated with `W`, each `V t x` is measurable and
in `L²(P)`, and mollified classical perturbed-wave solutions converge to `V t x` in `L²(P)`. -/
def SolvesWavePerturbedStoch {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ) : Prop :=
  IsContinuousTwoSidedBM W P B ∧
    (∀ t ≥ 0, ∀ x, Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
    ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
      (∀ n om, IsClassicalWavePerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
        (fun t x ↦ Vn n t x om)) →
      ∀ t ≥ 0, ∀ x,
        Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)

/-- Definitional expansion of `SolvesWavePerturbedStoch`. -/
theorem solvesWavePerturbedStoch_def {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ) :
    SolvesWavePerturbedStoch W P B V =
      (IsContinuousTwoSidedBM W P B ∧
        (∀ t ≥ 0, ∀ x, Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
          (∀ n om, IsClassicalWavePerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
            (fun t x ↦ Vn n t x om)) →
          ∀ t ≥ 0, ∀ x,
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)) := by
  rfl

/-- Equivalence characterization of `SolvesWavePerturbedStoch`. -/
@[simp]
theorem solvesWavePerturbedStoch_iff {Ω : Type*} [MeasurableSpace Ω]
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (P : Measure Ω)
    (B : ℝ → Ω → ℝ) (V : ℝ → ℝ → Ω → ℝ) :
    SolvesWavePerturbedStoch W P B V ↔
      (IsContinuousTwoSidedBM W P B ∧
        (∀ t ≥ 0, ∀ x, Measurable (V t x) ∧ MemLp (V t x) 2 P) ∧
        ∀ (ρ : ℕ → ℝ → ℝ), IsMollifierSeq ρ → ∀ (Vn : ℕ → ℝ → ℝ → Ω → ℝ),
          (∀ n om, IsClassicalWavePerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
            (fun t x ↦ Vn n t x om)) →
          ∀ t ≥ 0, ∀ x,
            Tendsto (fun n ↦ eLpNorm (fun om ↦ Vn n t x om - V t x om) 2 P) atTop (𝓝 0)) :=
  Iff.rfl

/-- Wiener-Itô solution `V(t, x) = W(wavePerturbedKernel t x)` of the white-noise perturbed wave
equation. -/
def wavePerturbedStochSol {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) : ℝ :=
  W ((wavePerturbedKernel_memLp_two t x).toLp (wavePerturbedKernel t x)) om

/-- Definitional expansion of `wavePerturbedStochSol`. -/
theorem wavePerturbedStochSol_def {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) :
    wavePerturbedStochSol W = fun t x om ↦
      W ((wavePerturbedKernel_memLp_two t x).toLp (wavePerturbedKernel t x)) om := by
  rfl

/-- Pointwise evaluation of `wavePerturbedStochSol`. -/
@[simp]
theorem wavePerturbedStochSol_apply {Ω : Type*}
    (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (t x : ℝ) (om : Ω) :
    wavePerturbedStochSol W t x om =
      W ((wavePerturbedKernel_memLp_two t x).toLp (wavePerturbedKernel t x)) om := by
  rfl

private lemma wavePerturbed_classical_eq_kernel_integral {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : IsContinuousTwoSidedBM W P B)
    {ρ : ℕ → ℝ → ℝ} (hρ : IsMollifierSeq ρ) {Vn : ℕ → ℝ → ℝ → Ω → ℝ}
    (hVn : ∀ n om, IsClassicalWavePerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Vn n t x om))
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) (n : ℕ) (om : Ω) :
    Vn n t x om = ∫ y, wavePerturbedKernel t x y * mollifiedWhiteNoise ρ B n y om := by
  have hφ : ContDiff ℝ 1 (fun y ↦ mollifiedWhiteNoise ρ B n y om) :=
    (mollifiedWhiteNoise_contDiff_two hρ hB n om).of_le (by norm_num)
  rw [isClassicalWavePerturbedSol_unique (hVn n om) (wavePerturbedSol_isClassical hφ) t ht x,
    wavePerturbedSol_eq_integral _ ht x]
  refine integral_congr_ae (.of_forall fun y ↦ mul_comm _ _)

/-- `wavePerturbedStochSol W` solves the white-noise perturbed wave Cauchy problem. -/
theorem wavePerturbedStochSol_solves {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hW : IsGaussianWhiteNoise W P) (hB : IsContinuousTwoSidedBM W P B) :
    SolvesWavePerturbedStoch W P B (wavePerturbedStochSol W) := by
  refine ⟨hB, fun t _ x ↦ ⟨hW.isIsonormalProcess.measurable _,
    hW.isIsonormalProcess.memLp _ ENNReal.ofNat_ne_top⟩, fun ρ hρ Vn hVn t ht x ↦ ?_⟩
  exact kernel_spde_tendsto_eLpNorm hW hB hρ (wavePerturbedKernel_memLp_two t x)
    (wavePerturbedKernel_hasCompactSupport t x)
    (fun n ↦ Eventually.of_forall fun om ↦
      wavePerturbed_classical_eq_kernel_integral hB hρ hVn ht x n om)

/-- Any two solutions of `SolvesWavePerturbedStoch W P B` agree `P`-almost surely on
`[0, ∞) × ℝ`. -/
theorem solvesWavePerturbedStoch_unique {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {V₁ V₂ : ℝ → ℝ → Ω → ℝ}
    (h₁ : SolvesWavePerturbedStoch W P B V₁) (h₂ : SolvesWavePerturbedStoch W P B V₂) :
    ∀ t ≥ 0, ∀ x, V₁ t x =ᵐ[P] V₂ t x := by
  obtain ⟨ρ, hρ⟩ := exists_isMollifierSeq
  let Vn : ℕ → ℝ → ℝ → Ω → ℝ := fun n t x om ↦
    wavePerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om) t x
  have hVn : ∀ n om, IsClassicalWavePerturbedSol (fun y ↦ mollifiedWhiteNoise ρ B n y om)
      (fun t x ↦ Vn n t x om) :=
    fun n om ↦ wavePerturbedSol_isClassical ((mollifiedWhiteNoise_contDiff_two hρ h₁.1 n om).of_le
      (by norm_num))
  intro t ht x
  exact MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub (by simp) le_rfl
    (h₁.2.2 ρ hρ Vn hVn t ht x) (h₂.2.2 ρ hρ Vn hVn t ht x)

/-- `wavePerturbedStochSol W` is a centered Gaussian random field on `ℝ × ℝ`. -/
theorem wavePerturbedStochSol_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) :
    ProbabilityTheory.IsGaussianProcess
      (fun (p : ℝ × ℝ) om ↦ wavePerturbedStochSol W p.1 p.2 om) P :=
  isGaussianProcess_of_isIsonormalProcess hW.isIsonormalProcess
    (fun p : ℝ × ℝ ↦ (wavePerturbedKernel_memLp_two p.1 p.2).toLp
      (wavePerturbedKernel p.1 p.2))

/-- Exact second moment of `wavePerturbedStochSol W t x` for `t > 0`. -/
theorem wavePerturbedStochSol_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsGaussianWhiteNoise W P) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ om, wavePerturbedStochSol W t x om ^ 2 ∂P =
      (1 / 4 : ℝ) * ∫ y in (x - t)..(x + t),
        Real.exp (y - x) *
          Real.besselJ 0 ((1 / 2 : ℝ) * Real.sqrt (t ^ 2 - (x - y) ^ 2)) ^ 2 := by
  rw [wavePerturbedStochSol_def]
  dsimp only
  rw [hW.isIsonormalProcess.integral_sq, (wavePerturbedKernel_memLp_two t x).norm_toLp_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact wavePerturbedKernel_l2_norm_sq ht x

/-- Joint non-vacuity witness: there exists a probability space `(Ω, P)`, Gaussian white noise
`W`, and continuous two-sided Brownian motion `B` witnessing well-posedness of the Tricomi, wave,
and perturbed wave white-noise SPDEs simultaneously with ill-posedness of the perturbed Tricomi
white-noise SPDE. -/
theorem white_noise_spde_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure ℝ) →ₗ[ℝ] (Ω → ℝ)) (B : ℝ → Ω → ℝ),
      IsGaussianWhiteNoise W P ∧
        IsContinuousTwoSidedBM W P B ∧
        (∀ (α : ℝ) (hα : 0 ≤ α), SolvesTricomiStoch α W P B (tricomiStochSol hα W)) ∧
        (¬ ∃ V, SolvesTricomiPerturbedStoch W P B V) ∧
        SolvesWaveStoch W P B (waveStochSol W) ∧
        SolvesWavePerturbedStoch W P B (wavePerturbedStochSol W) := by
  obtain ⟨Ω, _, P, W, hW⟩ := exists_isGaussianWhiteNoise
  obtain ⟨B, hB⟩ := exists_isContinuousTwoSidedBM hW
  exact ⟨Ω, _, P, W, B, hW, hB, fun _ hα ↦ tricomiStochSol_solves hα hW hB,
    tricomiPerturbedStoch_not_exists hW hB, waveStochSol_solves hW hB,
    wavePerturbedStochSol_solves hW hB⟩

end WaveAndPerturbedWaveSPDE

end Papers.arxiv_2509_11753

end
