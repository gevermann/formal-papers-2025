module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Juhwan Lee,
   Jungwoo Lee, Jung-Bin Kim, Wonjae Shin, H. Vincent Poor, "Rate-Matching Framework for
   RSMA-Enabled Multibeam LEO Satellite Communications", arXiv:2502.05535 (v1),
   https://arxiv.org/abs/2502.05535v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_05535/README.md.
-/

public import Papers.arxiv_2502_05535.OptimizationProblems
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Conditional GMI SINRs and Stochastic Ergodic Rates for Multibeam LEO SATCOM

This module formalizes entrywise channel modulus preservation under feedback and estimation phase
perturbations, conditional-on-feedback-error generalized mutual information (GMI) SINRs, true
stochastic expectation-level ergodic GMI common and private rates over `iidGaussianPhaseMeasure`,
Bochner integrability, strict positivity, zero-variance CSIT/CSI specializations, exact
expectation-ratio bridges to the closed-form rate approximations in
`Papers.arxiv_2502_05535.SignalAndRates`, symmetric Jensen inequality upper bounds in the
constant-interference regime, and stochastic ergodic bridges to `offeredRate`, `IsFeasibleP1`, and
`IsOptimalP1` in `Papers.arxiv_2502_05535.OptimizationProblems`.

## Main declarations

* `Papers.arxiv_2502_05535.norm_channelVector_apply`: entrywise modulus preservation
  `‖channelVector hHat θfb θce m‖ = ‖hHat.ofLp m‖`.
* `Papers.arxiv_2502_05535.gmiCommonSinr`, `Papers.arxiv_2502_05535.gmiPrivateSinr`:
  conditional-on-feedback-error GMI common and private SINRs `γ_{c,k}(θfb)` and `γ_{p,k}(θfb)`,
  with definitional lemmas (`gmiCommonSinr_def`, `gmiPrivateSinr_def`), closed-form inner
  covariance evaluations (`gmiCommonSinr_eq`, `gmiPrivateSinr_eq`), nonnegativity, zero-precoder
  and perfect-CSIR simplifications (`gmiCommonSinr_perfectCSIR`, `gmiPrivateSinr_perfectCSIR`),
  and uniform Cauchy-Schwarz upper bounds (`gmiCommonSinr_le`, `gmiPrivateSinr_le`).
* `Papers.arxiv_2502_05535.ergodicGMICommonRate`,
  `Papers.arxiv_2502_05535.ergodicGMIPrivateRate`: true stochastic expectation-level ergodic GMI
  achievable rates `R_{c,k} = 𝔼_{θfb}[log₂(1 + γ_{c,k}(θfb))]` and
  `R_{p,k} = 𝔼_{θfb}[log₂(1 + γ_{p,k}(θfb))]`, with Bochner integrability
  (`integrable_logb_one_add_gmiCommonSinr`, `integrable_logb_one_add_gmiPrivateSinr`),
  nonnegativity, strict positivity (`ergodicGMICommonRate_pos`, `ergodicGMIPrivateRate_pos`),
  zero-precoder identities, perfect-CSIT/CSIR/CSI specializations
  (`ergodicGMICommonRate_zero_feedback`, `ergodicGMIPrivateRate_zero_feedback`,
  `ergodicGMICommonRate_hadamard_zero_feedback`, `ergodicGMIPrivateRate_hadamard_zero_feedback`,
  `ergodicGMICommonRate_perfectCSIR`, `ergodicGMIPrivateRate_perfectCSIR`,
  `ergodicGMICommonRate_perfectCSI`, `ergodicGMIPrivateRate_perfectCSI`).
* `Papers.arxiv_2502_05535.commonRate_eq_logb_expected_gmiSinr_ratio`,
  `Papers.arxiv_2502_05535.privateRate_eq_logb_expected_gmiSinr_ratio`: exact bridges showing
  that `commonRate` and `privateRate` equal `log₂(1 + 𝔼[signal] / 𝔼[interference + noise])` of the
  conditional GMI SINR numerator and denominator.
* `Papers.arxiv_2502_05535.ergodicGMICommonRate_le_commonRate_of_priv_zero_perfectCSIR`,
  `Papers.arxiv_2502_05535.ergodicGMIPrivateRate_le_privateRate_of_other_priv_zero_perfectCSIR`:
  Jensen's inequality upper bounds in the constant-interference regime under perfect CSIR
  (`δce = 0`).
* `Papers.arxiv_2502_05535.ergodicGMICommonRate_le_logb_signal_div_noise`,
  `Papers.arxiv_2502_05535.ergodicGMIPrivateRate_le_logb_signal_div_noise`,
  `Papers.arxiv_2502_05535.commonRate_le_logb_signal_div_noise`,
  `Papers.arxiv_2502_05535.privateRate_le_logb_signal_div_noise`: unconditional noise-only
  analytical upper bounds via interference omission and Jensen's inequality.
* `Papers.arxiv_2502_05535.ergodicOfferedRate`,
  `Papers.arxiv_2502_05535.IsFeasibleP1Ergodic`,
  `Papers.arxiv_2502_05535.IsOptimalP1Ergodic`: true stochastic ergodic offered rate, Problem
  `\mathscr{P}_1` feasibility and optimality predicates, exact equivalences at `δfb = 0`, Jensen
  feasibility embedding `IsFeasibleP1Ergodic → IsFeasibleP1` (`δce = 0`, `P.priv = 0`), and a
  concrete positive-variance joint witness (`ergodicGMIRates_joint_witness`).

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2502.05535v1`):
* Section II-A/II-B: `norm_channelVector_apply`.
* Section II-C: `gmiCommonSinr`, `ergodicGMICommonRate`,
  `commonRate_eq_logb_expected_gmiSinr_ratio`,
  `ergodicGMICommonRate_le_commonRate_of_priv_zero_perfectCSIR`.
* Section II-C: `gmiPrivateSinr`, `ergodicGMIPrivateRate`,
  `privateRate_eq_logb_expected_gmiSinr_ratio`,
  `ergodicGMIPrivateRate_le_privateRate_of_other_priv_zero_perfectCSIR`.
* Section II-C (`Remark 1`): `gmiCommonSinr_perfectCSIR`, `gmiPrivateSinr_perfectCSIR`,
  `ergodicGMICommonRate_zero_feedback`, `ergodicGMIPrivateRate_zero_feedback`,
  `ergodicGMICommonRate_perfectCSIR`, `ergodicGMIPrivateRate_perfectCSIR`,
  `ergodicGMICommonRate_perfectCSI`, `ergodicGMIPrivateRate_perfectCSI`.
* Section II-D (`\label{PF1CST1}`–`\label{PF1CST3}`, Eqs. (20a)–(20d)): `ergodicOfferedRate`,
  `IsFeasibleP1Ergodic`, `IsOptimalP1Ergodic`, `isFeasibleP1Ergodic_zero_feedback_iff`,
  `isFeasibleP1_of_isFeasibleP1Ergodic_of_priv_zero_perfectCSIR`,
  `isOptimalP1Ergodic_zero_feedback_iff`.

## Formalization notes

None.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2502_05535

/-! ### Entrywise Channel Modulus Preservation and Stochastic Ergodic GMI Rates -/

/-- Entrywise modulus preservation `‖channelVector hHat θfb θce m‖ = ‖hHat.ofLp m‖`. -/
theorem norm_channelVector_apply {ι : Type*} (hHat : EuclideanSpace ℂ ι) (θfb θce : ι → ℝ)
    (m : ι) : ‖channelVector hHat θfb θce m‖ = ‖hHat.ofLp m‖ := by
  rw [channelVector_apply, norm_mul, norm_mul, mul_comm Complex.I, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]

private lemma norm_hadamardVec_phaseErrorVec_sq {ι : Type*} [Fintype ι]
    (hHat : EuclideanSpace ℂ ι) (θ : ι → ℝ) :
    ‖hadamardVec hHat (phaseErrorVec θ)‖ ^ 2 = ∑ m : ι, ‖hHat.ofLp m‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hadamardVec_apply, phaseErrorVec_apply, norm_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_phaseErrorVec_sub_one_le {ι : Type*} (θ : ι → ℝ) (m : ι) :
    ‖phaseErrorVec θ m - 1‖ ≤ 2 := by
  calc ‖phaseErrorVec θ m - 1‖ ≤ ‖phaseErrorVec θ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
        rw [phaseErrorVec_apply, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one]
        norm_num

private lemma sq_inner_hadamard_sub_one_le {ι : Type*} [Fintype ι]
    (u p : EuclideanSpace ℂ ι) (θce : ι → ℝ) :
    ‖⟪hadamardVec u (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2 ≤
      (2 * ‖u‖ * ‖p‖) ^ 2 := by
  refine pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) 2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  conv_lhs => rw [EuclideanSpace.norm_sq_eq]
  rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
  simp only [hadamardVec_apply, PiLp.sub_apply, Pi.one_apply, norm_mul]
  have hmul : ‖u.ofLp m‖ * ‖phaseErrorVec θce m - 1‖ ≤ 2 * ‖u.ofLp m‖ := by
    nlinarith [norm_nonneg (u.ofLp m), norm_phaseErrorVec_sub_one_le θce m]
  calc (‖u.ofLp m‖ * ‖phaseErrorVec θce m - 1‖) ^ 2 ≤ (2 * ‖u.ofLp m‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmul 2
    _ = 2 ^ 2 * ‖u.ofLp m‖ ^ 2 := by ring

private lemma integrable_sq_inner_feedback {ι : Type*} [Fintype ι]
    (hHat p : EuclideanSpace ℂ ι) (δfb : NNReal) :
    MeasureTheory.Integrable (fun θfb : ι → ℝ ↦
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), p⟫_ℂ‖ ^ 2) (iidGaussianPhaseMeasure ι δfb) := by
  refine MeasureTheory.Integrable.of_bound
    (by simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hadamardVec_apply,
      phaseErrorVec_apply, Pi.star_apply]; fun_prop : Continuous _).aestronglyMeasurable
    ((∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2) (MeasureTheory.ae_of_all _ fun θfb ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← norm_hadamardVec_phaseErrorVec_sq hHat θfb, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private lemma integrable_sq_inner_estimation {ι : Type*} [Fintype ι]
    (u p : EuclideanSpace ℂ ι) (δce : NNReal) :
    MeasureTheory.Integrable (fun θce : ι → ℝ ↦
      ‖⟪hadamardVec u (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2)
      (iidGaussianPhaseMeasure ι δce) := by
  refine MeasureTheory.Integrable.of_bound
    (by simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hadamardVec_apply,
      PiLp.sub_apply, phaseErrorVec_apply, Pi.one_apply, Pi.star_apply]; fun_prop :
      Continuous _).aestronglyMeasurable ((2 * ‖u‖ * ‖p‖) ^ 2)
    (MeasureTheory.ae_of_all _ fun θce ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_inner_hadamard_sub_one_le u p θce

private lemma integral_sq_inner_estimation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u p : EuclideanSpace ℂ ι) (δce : NNReal) :
    ∫ θce : ι → ℝ, ‖⟪hadamardVec u (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2
        ∂iidGaussianPhaseMeasure ι δce =
      quadForm (outerProdMatrix u ⊙ estimationCovMatrix ι δce) p := by
  have hexp : ∀ θce : ι → ℝ,
      ‖⟪hadamardVec u (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2 =
        Complex.reCLM (∑ m : ι, ∑ n : ι, (star (p.ofLp m) * outerProdMatrix u m n * p.ofLp n) *
          ((phaseErrorVec θce m - 1) * star (phaseErrorVec θce n - 1))) := fun θce ↦ by
    have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.reCLM (star z * z) := fun z ↦ by
      simp only [RCLike.star_def, RCLike.conj_mul, Complex.reCLM_apply]; norm_cast
    rw [hnorm, EuclideanSpace.inner_eq_star_dotProduct]; congr 1
    simp only [dotProduct, hadamardVec_apply, PiLp.sub_apply, Pi.one_apply, Pi.star_apply,
      star_sum, star_mul', star_star, Finset.sum_mul_sum, outerProdMatrix_apply]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_; ring
  have hb : ∀ m n : ι, MeasureTheory.Integrable
      (fun θce : ι → ℝ ↦ (phaseErrorVec θce m - 1) * star (phaseErrorVec θce n - 1))
      (iidGaussianPhaseMeasure ι δce) := fun m n ↦ by
    refine MeasureTheory.Integrable.of_bound
      (by simp only [phaseErrorVec_apply]; fun_prop : Continuous _).aestronglyMeasurable 4
      (MeasureTheory.ae_of_all _ fun θce ↦ ?_)
    rw [norm_mul, norm_star]
    nlinarith [norm_phaseErrorVec_sub_one_le θce m, norm_phaseErrorVec_sub_one_le θce n,
      norm_nonneg (phaseErrorVec θce m - 1), norm_nonneg (phaseErrorVec θce n - 1)]
  have hr : ∀ m : ι, MeasureTheory.Integrable (fun θce : ι → ℝ ↦ ∑ n : ι,
      (star (p.ofLp m) * outerProdMatrix u m n * p.ofLp n) *
        ((phaseErrorVec θce m - 1) * star (phaseErrorVec θce n - 1)))
      (iidGaussianPhaseMeasure ι δce) :=
    fun m ↦ MeasureTheory.integrable_finsetSum Finset.univ fun n _ ↦ (hb m n).const_mul _
  simp_rw [hexp]; rw [Complex.reCLM.integral_comp_comm
      (MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hr m),
    MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hr m), quadForm_def,
      Complex.reCLM_apply]
  congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ fun n _ ↦ (hb m n).const_mul _]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_phaseErrorVec_sub_one_outer]; ring

private lemma quadForm_hadamard_estimation_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u p : EuclideanSpace ℂ ι) (δce : NNReal) :
    0 ≤ quadForm (outerProdMatrix u ⊙ estimationCovMatrix ι δce) p := by
  rw [← integral_sq_inner_estimation]; exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

private lemma integral_inner_estimation_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) :
    (∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
      ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
      ∂iidGaussianPhaseMeasure ι δce) =
      quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙
        estimationCovMatrix ι δce) P.common + ∑ j : κ, quadForm
          (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
          (P.priv j) := by
  let u := hadamardVec hHat (phaseErrorVec θfb)
  rw [MeasureTheory.integral_add (integrable_sq_inner_estimation u P.common δce)
      (MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
        integrable_sq_inner_estimation u (P.priv j) δce),
    MeasureTheory.integral_finsetSum Finset.univ
      (fun j _ ↦ integrable_sq_inner_estimation u (P.priv j) δce), integral_sq_inner_estimation]
  simp_rw [integral_sq_inner_estimation]; dsimp only [u]

private lemma gmi_den_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (P : RSMAPrecoder ι κ) (s : Finset κ)
    (θfb : ι → ℝ) :
    0 ≤ (∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
      ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
      ∂iidGaussianPhaseMeasure ι δce) +
      ∑ j ∈ s, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 :=
  add_nonneg (MeasureTheory.integral_nonneg fun _ ↦
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Conditional-on-`θfb` GMI common-stream SINR `γ_{c,k}(θfb)` at user `k`. -/
noncomputable def gmiCommonSinr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (θfb : ι → ℝ) : ℝ :=
  ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2 /
    ((∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
      ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
      ∂iidGaussianPhaseMeasure ι δce) +
      ∑ j : κ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq)

/-- Definitional unfolding lemma for `gmiCommonSinr`. -/
theorem gmiCommonSinr_def {ι κ : Type*} [Fintype ι] [Fintype κ] (hHat : EuclideanSpace ℂ ι)
    (δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) :
    gmiCommonSinr hHat δce σnSq P θfb = ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2 /
      ((∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
        ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
        ∂iidGaussianPhaseMeasure ι δce) +
        ∑ j : κ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq) := rfl

/-- Conditional-on-`θfb` GMI private-stream SINR `γ_{p,k}(θfb)` at user `k`. -/
noncomputable def gmiPrivateSinr {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (k : κ) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (θfb : ι → ℝ) : ℝ :=
  ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2 /
    ((∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
      ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
      ∂iidGaussianPhaseMeasure ι δce) +
      ∑ j ∈ Finset.univ.erase k, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq)

/-- Definitional unfolding lemma for `gmiPrivateSinr`. -/
theorem gmiPrivateSinr_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (k : κ) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (θfb : ι → ℝ) :
    gmiPrivateSinr hHat δce k σnSq P θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2 /
        ((∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
            (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
          ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
            (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
          ∂iidGaussianPhaseMeasure ι δce) +
          ∑ j ∈ Finset.univ.erase k, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 +
          σnSq) := rfl

/-- Closed-form inner-expectation evaluation of `gmiCommonSinr`. -/
theorem gmiCommonSinr_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) :
    gmiCommonSinr hHat δce σnSq P θfb = ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2 /
      (quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙
        estimationCovMatrix ι δce) P.common + ∑ j : κ, quadForm
          (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
          (P.priv j) + ∑ j : κ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 +
        σnSq) := by rw [gmiCommonSinr_def, integral_inner_estimation_sum]

/-- Closed-form inner-expectation evaluation of `gmiPrivateSinr`. -/
theorem gmiPrivateSinr_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (k : κ) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (θfb : ι → ℝ) :
    gmiPrivateSinr hHat δce k σnSq P θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2 /
        (quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙
          estimationCovMatrix ι δce) P.common + ∑ j : κ, quadForm
            (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
            (P.priv j) +
          ∑ j ∈ Finset.univ.erase k, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 +
          σnSq) := by rw [gmiPrivateSinr_def, integral_inner_estimation_sum]

/-- Nonnegativity of `gmiCommonSinr` for nonnegative noise variance `0 ≤ σnSq`. -/
theorem gmiCommonSinr_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) : 0 ≤ gmiCommonSinr hHat δce σnSq P θfb :=
  div_nonneg (sq_nonneg _) (add_nonneg (gmi_den_nonneg hHat δce P Finset.univ θfb) hσ)

/-- Nonnegativity of `gmiPrivateSinr` for nonnegative noise variance `0 ≤ σnSq`. -/
theorem gmiPrivateSinr_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (k : κ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) : 0 ≤ gmiPrivateSinr hHat δce k σnSq P θfb :=
  div_nonneg (sq_nonneg _) (add_nonneg (gmi_den_nonneg hHat δce P (Finset.univ.erase k) θfb) hσ)

/-- Conditional common-stream GMI SINR vanishes for the zero precoding matrix. -/
@[simp, grind =]
theorem gmiCommonSinr_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (σnSq : ℝ) (θfb : ι → ℝ) :
    gmiCommonSinr hHat δce σnSq (0 : RSMAPrecoder ι κ) θfb = 0 := by simp [gmiCommonSinr_def]

/-- Conditional private-stream GMI SINR vanishes for the zero precoding matrix. -/
@[simp, grind =]
theorem gmiPrivateSinr_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (k : κ) (σnSq : ℝ) (θfb : ι → ℝ) :
    gmiPrivateSinr hHat δce k σnSq (0 : RSMAPrecoder ι κ) θfb = 0 := by simp [gmiPrivateSinr_def]

/-- Uniform Cauchy-Schwarz upper bound on `gmiCommonSinr` for positive noise variance `0 < σnSq`. -/
theorem gmiCommonSinr_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) :
    gmiCommonSinr hHat δce σnSq P θfb ≤ (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖P.common‖ ^ 2 / σnSq := by
  refine div_le_div₀ (by positivity) ?_ hσ (le_add_of_nonneg_left
    (gmi_den_nonneg hHat δce P Finset.univ θfb))
  rw [← norm_hadamardVec_phaseErrorVec_sq hHat θfb, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- Uniform Cauchy-Schwarz upper bound on `gmiPrivateSinr` for positive noise variance
`0 < σnSq`. -/
theorem gmiPrivateSinr_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (k : κ) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) :
    gmiPrivateSinr hHat δce k σnSq P θfb ≤
      (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖P.priv k‖ ^ 2 / σnSq := by
  refine div_le_div₀ (by positivity) ?_ hσ (le_add_of_nonneg_left
    (gmi_den_nonneg hHat δce P (Finset.univ.erase k) θfb))
  rw [← norm_hadamardVec_phaseErrorVec_sq hHat θfb, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- True stochastic expectation-level ergodic GMI common achievable rate
`R_{c,k} = 𝔼_{θfb}[log₂(1 + γ_{c,k}(θfb))]` at user `k`. -/
noncomputable def ergodicGMICommonRate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ) : ℝ :=
  ∫ θfb : ι → ℝ, Real.logb 2 (1 + gmiCommonSinr hHat δce σnSq P θfb)
    ∂iidGaussianPhaseMeasure ι δfb

/-- Definitional unfolding lemma for `ergodicGMICommonRate`. -/
theorem ergodicGMICommonRate_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    ergodicGMICommonRate hHat δfb δce σnSq P =
      ∫ θfb : ι → ℝ, Real.logb 2 (1 + gmiCommonSinr hHat δce σnSq P θfb)
        ∂iidGaussianPhaseMeasure ι δfb := rfl

/-- True stochastic expectation-level ergodic GMI private achievable rate
`R_{p,k} = 𝔼_{θfb}[log₂(1 + γ_{p,k}(θfb))]` at user `k`. -/
noncomputable def ergodicGMIPrivateRate {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) : ℝ :=
  ∫ θfb : ι → ℝ, Real.logb 2 (1 + gmiPrivateSinr hHat δce k σnSq P θfb)
    ∂iidGaussianPhaseMeasure ι δfb

/-- Definitional unfolding lemma for `ergodicGMIPrivateRate`. -/
theorem ergodicGMIPrivateRate_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    ergodicGMIPrivateRate hHat δfb δce k σnSq P =
      ∫ θfb : ι → ℝ, Real.logb 2 (1 + gmiPrivateSinr hHat δce k σnSq P θfb)
        ∂iidGaussianPhaseMeasure ι δfb := rfl

private lemma continuous_sum_univ {α : Type*} {κ : Type*} [TopologicalSpace α] (s : Finset κ)
    (f : κ → α → ℝ) (hf : ∀ j ∈ s, Continuous (f j)) : Continuous fun x : α ↦ ∑ j ∈ s, f j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_quadForm_est {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat p : EuclideanSpace ℂ ι) (δce : NNReal) :
    Continuous fun θfb : ι → ℝ ↦
      quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
        p := by
  simp only [quadForm_def, dotProduct, Matrix.mulVec, Matrix.hadamard_apply, outerProdMatrix_apply,
    hadamardVec_apply, phaseErrorVec_apply, Pi.star_apply, Finset.mul_sum]; fun_prop

private lemma continuous_logb_one_add_sinr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) (p : EuclideanSpace ℂ ι) (s : Finset κ) (sinr : (ι → ℝ) → ℝ)
    (hnn : ∀ θfb, 0 ≤ sinr θfb)
    (heq : ∀ [DecidableEq ι] (θfb : ι → ℝ), sinr θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), p⟫_ℂ‖ ^ 2 /
        (quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙
          estimationCovMatrix ι δce) P.common + ∑ j : κ, quadForm
            (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
            (P.priv j) + ∑ j ∈ s, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 +
          σnSq)) :
    Continuous fun θfb : ι → ℝ ↦ Real.logb 2 (1 + sinr θfb) := by
  classical
  have hcont_sinr : Continuous sinr := by
    rw [funext fun θfb ↦ heq θfb]
    refine Continuous.div (by simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      hadamardVec_apply, phaseErrorVec_apply, Pi.star_apply]; fun_prop)
      (Continuous.add (Continuous.add (Continuous.add (continuous_quadForm_est hHat P.common δce)
        (continuous_sum_univ Finset.univ _ fun j _ ↦ continuous_quadForm_est hHat (P.priv j) δce))
        (continuous_sum_univ s _ fun j _ ↦ by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hadamardVec_apply,
            phaseErrorVec_apply, Pi.star_apply]; fun_prop)) continuous_const) fun θfb ↦ ne_of_gt ?_
    let u := hadamardVec hHat (phaseErrorVec θfb)
    have hc := quadForm_hadamard_estimation_nonneg u P.common δce
    have hp := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
      quadForm_hadamard_estimation_nonneg u (P.priv j) δce
    have hs : 0 ≤ ∑ j ∈ s, ‖⟪u, P.priv j⟫_ℂ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  exact Continuous.logb ((continuous_const (y := (1 : ℝ))).add hcont_sinr) fun θfb ↦
    ne_of_gt (by linarith [hnn θfb])

private lemma integrable_logb_one_add_sinr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) (p : EuclideanSpace ℂ ι) (s : Finset κ) (sinr : (ι → ℝ) → ℝ)
    (hnn : ∀ θfb, 0 ≤ sinr θfb)
    (hle : ∀ θfb, sinr θfb ≤ (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 / σnSq)
    (heq : ∀ [DecidableEq ι] (θfb : ι → ℝ), sinr θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), p⟫_ℂ‖ ^ 2 /
        (quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙
          estimationCovMatrix ι δce) P.common + ∑ j : κ, quadForm
            (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
            (P.priv j) + ∑ j ∈ s, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 +
          σnSq)) :
    MeasureTheory.Integrable (fun θfb : ι → ℝ ↦ Real.logb 2 (1 + sinr θfb))
      (iidGaussianPhaseMeasure ι δfb) := by
  have hcont := continuous_logb_one_add_sinr hHat δce hσ P p s sinr hnn heq
  refine MeasureTheory.Integrable.of_bound hcont.aestronglyMeasurable
    (Real.logb 2 (1 + (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 / σnSq))
    (MeasureTheory.ae_of_all _ fun θfb ↦ ?_)
  rw [Real.norm_of_nonneg (Real.logb_nonneg (by norm_num) (by linarith [hnn θfb]))]
  exact Real.logb_le_logb_of_le (by norm_num) (by linarith [hnn θfb]) (by linarith [hle θfb])

/-- Bochner integrability of `θfb ↦ Real.logb 2 (1 + gmiCommonSinr hHat δce σnSq P θfb)`. -/
theorem integrable_logb_one_add_gmiCommonSinr {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) :
    MeasureTheory.Integrable
      (fun θfb : ι → ℝ ↦ Real.logb 2 (1 + gmiCommonSinr hHat δce σnSq P θfb))
      (iidGaussianPhaseMeasure ι δfb) :=
  integrable_logb_one_add_sinr hHat δfb δce hσ P P.common Finset.univ _
    (gmiCommonSinr_nonneg hHat δce hσ.le P) (gmiCommonSinr_le hHat δce hσ P)
    (fun θfb ↦ gmiCommonSinr_eq hHat δce σnSq P θfb)

/-- Bochner integrability of `θfb ↦ Real.logb 2 (1 + gmiPrivateSinr hHat δce k σnSq P θfb)`. -/
theorem integrable_logb_one_add_gmiPrivateSinr {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) :
    MeasureTheory.Integrable
      (fun θfb : ι → ℝ ↦ Real.logb 2 (1 + gmiPrivateSinr hHat δce k σnSq P θfb))
      (iidGaussianPhaseMeasure ι δfb) :=
  integrable_logb_one_add_sinr hHat δfb δce hσ P (P.priv k) (Finset.univ.erase k) _
    (gmiPrivateSinr_nonneg hHat δce k hσ.le P) (gmiPrivateSinr_le hHat δce k hσ P)
    (fun θfb ↦ gmiPrivateSinr_eq hHat δce k σnSq P θfb)

/-- Nonnegativity of `ergodicGMICommonRate` for nonnegative noise variance `0 ≤ σnSq`. -/
theorem ergodicGMICommonRate_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (P : RSMAPrecoder ι κ) : 0 ≤ ergodicGMICommonRate hHat δfb δce σnSq P :=
  MeasureTheory.integral_nonneg fun θfb ↦
    Real.logb_nonneg (by norm_num) (by linarith [gmiCommonSinr_nonneg hHat δce hσ P θfb])

/-- Nonnegativity of `ergodicGMIPrivateRate` for nonnegative noise variance `0 ≤ σnSq`. -/
theorem ergodicGMIPrivateRate_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (P : RSMAPrecoder ι κ) : 0 ≤ ergodicGMIPrivateRate hHat δfb δce k σnSq P :=
  MeasureTheory.integral_nonneg fun θfb ↦
    Real.logb_nonneg (by norm_num) (by linarith [gmiPrivateSinr_nonneg hHat δce k hσ P θfb])

/-- Stochastic ergodic GMI common rate vanishes for the zero precoding matrix. -/
@[simp, grind =]
theorem ergodicGMICommonRate_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) :
    ergodicGMICommonRate hHat δfb δce σnSq (0 : RSMAPrecoder ι κ) = 0 := by
  simp [ergodicGMICommonRate_def]

/-- Stochastic ergodic GMI private rate vanishes for the zero precoding matrix. -/
@[simp, grind =]
theorem ergodicGMIPrivateRate_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ) (σnSq : ℝ) :
    ergodicGMIPrivateRate hHat δfb δce k σnSq (0 : RSMAPrecoder ι κ) = 0 := by
  simp [ergodicGMIPrivateRate_def]

private lemma pi_dirac_zero (ι : Type*) [Fintype ι] :
    MeasureTheory.Measure.pi (fun _ : ι ↦ MeasureTheory.Measure.dirac (0 : ℝ)) =
      MeasureTheory.Measure.dirac (0 : ι → ℝ) := by
  classical
  refine MeasureTheory.Measure.pi_eq fun s hs ↦ ?_
  by_cases h0 : ∀ i : ι, (0 : ℝ) ∈ s i
  · rw [MeasureTheory.Measure.dirac_apply_of_mem (fun i _ ↦ h0 i)]; simp [h0]
  · have hpi : (0 : ι → ℝ) ∉ Set.univ.pi s := fun h ↦ h0 fun i ↦ h i (Set.mem_univ i)
    rw [MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.univ_pi hs),
      Set.indicator_of_notMem hpi]
    push Not at h0; rcases h0 with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm

private lemma integral_logb_one_add_sinr_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) (p : EuclideanSpace ℂ ι) (s : Finset κ) (sinr : (ι → ℝ) → ℝ)
    (hnn : ∀ θfb, 0 ≤ sinr θfb)
    (hle : ∀ θfb, sinr θfb ≤ (∑ m : ι, ‖hHat.ofLp m‖ ^ 2) * ‖p‖ ^ 2 / σnSq)
    (heq : ∀ [DecidableEq ι] (θfb : ι → ℝ), sinr θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), p⟫_ℂ‖ ^ 2 /
        (quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙
          estimationCovMatrix ι δce) P.common + ∑ j : κ, quadForm
            (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
            (P.priv j) + ∑ j ∈ s, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 +
          σnSq))
    (hpos0 : 0 < sinr 0) :
    0 < ∫ θfb : ι → ℝ, Real.logb 2 (1 + sinr θfb) ∂iidGaussianPhaseMeasure ι δfb := by
  let f : (ι → ℝ) → ℝ := fun θfb ↦ Real.logb 2 (1 + sinr θfb)
  have hf_nn : 0 ≤ f := fun θfb ↦ Real.logb_nonneg (by norm_num) (by linarith [hnn θfb])
  have hf_int := integrable_logb_one_add_sinr hHat δfb δce hσ P p s sinr hnn hle heq
  have hf0 : 0 < f 0 := Real.logb_pos one_lt_two (by linarith)
  by_cases hδ : δfb = 0
  · subst hδ
    rw [iidGaussianPhaseMeasure_zero, pi_dirac_zero, MeasureTheory.integral_dirac]
    exact hf0
  · rw [MeasureTheory.integral_pos_iff_support_of_nonneg hf_nn hf_int]
    have hcont := continuous_logb_one_add_sinr hHat δce hσ P p s sinr hnn heq
    have hopen : IsOpen (f ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hcont
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 hf0
    have hsub : Set.univ.pi (fun _ : ι ↦ Metric.ball (0 : ℝ) r) ⊆ Function.support f := by
      intro θ hθ
      have hmem : θ ∈ Metric.ball (0 : ι → ℝ) r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro m
        exact Metric.mem_ball.mp (hθ m (Set.mem_univ m))
      exact ne_of_gt (hball hmem)
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hsub)
    rw [iidGaussianPhaseMeasure_def, MeasureTheory.Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ hzero ↦ ?_)
    have hvol0 : MeasureTheory.volume (Metric.ball (0 : ℝ) r) = 0 :=
      (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (pow_ne_zero 2 hδ)) hzero
    have hvol_pos : 0 < MeasureTheory.volume (Metric.ball (0 : ℝ) r) :=
      Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self hr⟩
    exact hvol_pos.ne' hvol0

private lemma hadamardVec_phaseErrorVec_zero {ι : Type*} (hHat : EuclideanSpace ℂ ι) :
    hadamardVec hHat (phaseErrorVec (0 : ι → ℝ)) = hHat := by ext m; simp
private lemma phaseErrorVec_zero_sub_one {ι : Type*} :
    phaseErrorVec (0 : ι → ℝ) - WithLp.toLp 2 (1 : ι → ℂ) = 0 := by ext m; simp
private lemma hadamardVec_zero_right {ι : Type*} (u : EuclideanSpace ℂ ι) :
    hadamardVec u 0 = 0 := by ext m; simp
private lemma outerProdMatrix_hadamard_ones {ι : Type*} (hHat : EuclideanSpace ℂ ι) :
    outerProdMatrix hHat ⊙ Matrix.of (fun _ _ : ι ↦ (1 : ℂ)) = outerProdMatrix hHat := by
  ext m n; simp

/-- Strict positivity of `ergodicGMICommonRate` when `0 < σnSq` and `⟪hHat, P.common⟫_ℂ ≠ 0`. -/
theorem ergodicGMICommonRate_pos {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq)
    {P : RSMAPrecoder ι κ} (hinner : ⟪hHat, P.common⟫_ℂ ≠ 0) :
    0 < ergodicGMICommonRate hHat δfb δce σnSq P := by
  rw [ergodicGMICommonRate_def]
  refine integral_logb_one_add_sinr_pos hHat δfb δce hσ P P.common Finset.univ _
    (gmiCommonSinr_nonneg hHat δce hσ.le P) (gmiCommonSinr_le hHat δce hσ P)
    (fun θfb ↦ gmiCommonSinr_eq hHat δce σnSq P θfb) ?_
  rw [gmiCommonSinr_def, hadamardVec_phaseErrorVec_zero]
  refine div_pos (sq_pos_of_pos (norm_pos_iff.mpr hinner)) ?_
  have hden := gmi_den_nonneg hHat δce P Finset.univ 0
  rw [hadamardVec_phaseErrorVec_zero] at hden
  linarith

/-- Strict positivity of `ergodicGMIPrivateRate` when `0 < σnSq` and `⟪hHat, P.priv k⟫_ℂ ≠ 0`. -/
theorem ergodicGMIPrivateRate_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ) {σnSq : ℝ} (hσ : 0 < σnSq)
    {P : RSMAPrecoder ι κ} (hinner : ⟪hHat, P.priv k⟫_ℂ ≠ 0) :
    0 < ergodicGMIPrivateRate hHat δfb δce k σnSq P := by
  rw [ergodicGMIPrivateRate_def]
  refine integral_logb_one_add_sinr_pos hHat δfb δce hσ P (P.priv k) (Finset.univ.erase k) _
    (gmiPrivateSinr_nonneg hHat δce k hσ.le P) (gmiPrivateSinr_le hHat δce k hσ P)
    (fun θfb ↦ gmiPrivateSinr_eq hHat δce k σnSq P θfb) ?_
  rw [gmiPrivateSinr_def, hadamardVec_phaseErrorVec_zero]
  refine div_pos (sq_pos_of_pos (norm_pos_iff.mpr hinner)) ?_
  have hden := gmi_den_nonneg hHat δce P (Finset.univ.erase k) 0
  rw [hadamardVec_phaseErrorVec_zero] at hden
  linarith

/-- Under perfect CSIR (`δce = 0`), `gmiCommonSinr` eliminates the estimation-error residual
self-interference terms (`Remark 1`). -/
@[simp, grind =]
theorem gmiCommonSinr_perfectCSIR {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (σnSq : ℝ) (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) :
    gmiCommonSinr hHat 0 σnSq P θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2 /
        (∑ j : κ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq) := by
  rw [gmiCommonSinr_def, iidGaussianPhaseMeasure_zero, pi_dirac_zero,
    MeasureTheory.integral_dirac]
  simp [phaseErrorVec_zero_sub_one, hadamardVec_zero_right]

/-- Under perfect CSIR (`δce = 0`), `gmiPrivateSinr` eliminates the estimation-error residual
self-interference terms (`Remark 1`). -/
@[simp, grind =]
theorem gmiPrivateSinr_perfectCSIR {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (k : κ) (σnSq : ℝ) (P : RSMAPrecoder ι κ) (θfb : ι → ℝ) :
    gmiPrivateSinr hHat 0 k σnSq P θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2 /
        (∑ j ∈ Finset.univ.erase k,
          ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq) := by
  rw [gmiPrivateSinr_def, iidGaussianPhaseMeasure_zero, pi_dirac_zero,
    MeasureTheory.integral_dirac]
  simp [phaseErrorVec_zero_sub_one, hadamardVec_zero_right]

/-- Under imperfect CSIT and perfect CSIR (`δce = 0`), `ergodicGMICommonRate` simplifies to the
expectation without residual estimation-error self-interference (`Remark 1`). -/
theorem ergodicGMICommonRate_perfectCSIR {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    ergodicGMICommonRate hHat δfb 0 σnSq P =
      ∫ θfb : ι → ℝ, Real.logb 2 (1 + ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2 /
        (∑ j : κ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq))
        ∂iidGaussianPhaseMeasure ι δfb := by
  simp [ergodicGMICommonRate_def]

/-- Under imperfect CSIT and perfect CSIR (`δce = 0`), `ergodicGMIPrivateRate` simplifies to the
expectation without residual estimation-error self-interference (`Remark 1`). -/
theorem ergodicGMIPrivateRate_perfectCSIR {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (δfb : NNReal) (k : κ) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    ergodicGMIPrivateRate hHat δfb 0 k σnSq P =
      ∫ θfb : ι → ℝ, Real.logb 2 (1 + ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2 /
        (∑ j ∈ Finset.univ.erase k,
          ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq))
        ∂iidGaussianPhaseMeasure ι δfb := by
  simp [ergodicGMIPrivateRate_def]

/-- Under perfect CSIT (`δfb = 0`), `ergodicGMICommonRate` equals `commonRate`. -/
theorem ergodicGMICommonRate_zero_feedback {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    ergodicGMICommonRate hHat 0 δce σnSq P = commonRate hHat 0 δce σnSq P := by
  rw [ergodicGMICommonRate_def, iidGaussianPhaseMeasure_zero, pi_dirac_zero,
    MeasureTheory.integral_dirac, gmiCommonSinr_eq, hadamardVec_phaseErrorVec_zero,
    commonRate_def, commonInterference_def]
  simp [effectiveSelfInterfMatrix_def, outerProdMatrix_hadamard_ones]

/-- Under perfect CSIT (`δfb = 0`), `ergodicGMIPrivateRate` equals `privateRate`. -/
theorem ergodicGMIPrivateRate_zero_feedback {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δce : NNReal) (k : κ) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) :
    ergodicGMIPrivateRate hHat 0 δce k σnSq P = privateRate hHat 0 δce k σnSq P := by
  rw [ergodicGMIPrivateRate_def, iidGaussianPhaseMeasure_zero, pi_dirac_zero,
    MeasureTheory.integral_dirac, gmiPrivateSinr_eq, hadamardVec_phaseErrorVec_zero,
    privateRate_def, privateInterference_def]
  simp [effectiveSelfInterfMatrix_def, outerProdMatrix_hadamard_ones]

/-- Under zero feedback variance (`δfb = 0`) around a fixed feedback phase perturbation `θfb₀`,
`ergodicGMICommonRate` reduces deterministically to `log₂(1 + gmiCommonSinr hHat δce σnSq P θfb₀)`.
-/
theorem ergodicGMICommonRate_hadamard_zero_feedback {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (θfb₀ : ι → ℝ) (δce : NNReal) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) :
    ergodicGMICommonRate (hadamardVec hHat (phaseErrorVec θfb₀)) 0 δce σnSq P =
      Real.logb 2 (1 + gmiCommonSinr hHat δce σnSq P θfb₀) := by
  rw [ergodicGMICommonRate_def, iidGaussianPhaseMeasure_zero, pi_dirac_zero,
    MeasureTheory.integral_dirac, gmiCommonSinr_def, gmiCommonSinr_def]
  simp_rw [hadamardVec_phaseErrorVec_zero]

/-- Under zero feedback variance (`δfb = 0`) around a fixed feedback phase perturbation `θfb₀`,
`ergodicGMIPrivateRate` reduces deterministically to
`log₂(1 + gmiPrivateSinr hHat δce k σnSq P θfb₀)`. -/
theorem ergodicGMIPrivateRate_hadamard_zero_feedback {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (θfb₀ : ι → ℝ) (δce : NNReal) (k : κ)
    (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    ergodicGMIPrivateRate (hadamardVec hHat (phaseErrorVec θfb₀)) 0 δce k σnSq P =
      Real.logb 2 (1 + gmiPrivateSinr hHat δce k σnSq P θfb₀) := by
  rw [ergodicGMIPrivateRate_def, iidGaussianPhaseMeasure_zero, pi_dirac_zero,
    MeasureTheory.integral_dirac, gmiPrivateSinr_def, gmiPrivateSinr_def]
  simp_rw [hadamardVec_phaseErrorVec_zero]

/-- Under perfect CSIT and perfect CSIR (`δfb = 0`, `δce = 0`), `ergodicGMICommonRate` reduces
to the deterministic inner-product rate formula. -/
theorem ergodicGMICommonRate_perfectCSI {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    ergodicGMICommonRate hHat 0 0 σnSq P = Real.logb 2 (1 + ‖⟪hHat, P.common⟫_ℂ‖ ^ 2 /
      (∑ j : κ, ‖⟪hHat, P.priv j⟫_ℂ‖ ^ 2 + σnSq)) := by
  classical
  rw [ergodicGMICommonRate_zero_feedback, NNReal.coe_zero, commonRate_perfectCSI]

/-- Under perfect CSIT and perfect CSIR (`δfb = 0`, `δce = 0`), `ergodicGMIPrivateRate` reduces
to the deterministic inner-product rate formula. -/
theorem ergodicGMIPrivateRate_perfectCSI {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : EuclideanSpace ℂ ι) (k : κ) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    ergodicGMIPrivateRate hHat 0 0 k σnSq P = Real.logb 2 (1 + ‖⟪hHat, P.priv k⟫_ℂ‖ ^ 2 /
      (∑ j ∈ Finset.univ.erase k, ‖⟪hHat, P.priv j⟫_ℂ‖ ^ 2 + σnSq)) := by
  classical
  rw [ergodicGMIPrivateRate_zero_feedback, NNReal.coe_zero, privateRate_perfectCSI]

private lemma integrable_quadForm_est_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat p : EuclideanSpace ℂ ι) (δfb δce : NNReal) :
    MeasureTheory.Integrable (fun θfb : ι → ℝ ↦
      quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
        p) (iidGaussianPhaseMeasure ι δfb) := by
  have heq : ∀ θfb : ι → ℝ,
      quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
        p = ∫ θce : ι → ℝ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2
        ∂iidGaussianPhaseMeasure ι δce :=
    fun θfb ↦ (integral_sq_inner_estimation (hadamardVec hHat (phaseErrorVec θfb)) p δce).symm
  refine MeasureTheory.Integrable.of_bound
    (continuous_quadForm_est hHat p δce).aestronglyMeasurable ((2 * ‖hHat‖ * ‖p‖) ^ 2)
    (MeasureTheory.ae_of_all _ fun θfb ↦ ?_)
  rw [heq, Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)]
  have hu : ‖hadamardVec hHat (phaseErrorVec θfb)‖ = ‖hHat‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by rw [norm_hadamardVec_phaseErrorVec_sq, EuclideanSpace.norm_sq_eq])
  calc ∫ θce : ι → ℝ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), p⟫_ℂ‖ ^ 2
        ∂iidGaussianPhaseMeasure ι δce ≤
      ∫ _ : ι → ℝ, (2 * ‖hHat‖ * ‖p‖) ^ 2 ∂iidGaussianPhaseMeasure ι δce :=
      MeasureTheory.integral_mono
        (integrable_sq_inner_estimation (hadamardVec hHat (phaseErrorVec θfb)) p δce)
        (MeasureTheory.integrable_const _) fun θce ↦ by
          simpa only [hu] using sq_inner_hadamard_sub_one_le
            (hadamardVec hHat (phaseErrorVec θfb)) p θce
    _ = (2 * ‖hHat‖ * ‖p‖) ^ 2 := by simp

private lemma integral_gmi_den {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (s : Finset κ) :
    (∫ θfb : ι → ℝ, ((∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
      ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
        (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
      ∂iidGaussianPhaseMeasure ι δce) +
      ∑ j ∈ s, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq)
      ∂iidGaussianPhaseMeasure ι δfb) =
      quadForm (effectiveSelfInterfMatrix hHat δfb δce) P.common +
        ∑ j : κ, quadForm (effectiveSelfInterfMatrix hHat δfb δce) (P.priv j) +
        ∑ j ∈ s, quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j) + σnSq := by
  simp_rw [integral_inner_estimation_sum]
  have h1 := integrable_quadForm_est_hadamard hHat P.common δfb δce
  have h2 := MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    integrable_quadForm_est_hadamard hHat (P.priv j) δfb δce
  have h3 := MeasureTheory.integrable_finsetSum s fun j _ ↦
    integrable_sq_inner_feedback hHat (P.priv j) δfb
  have h12 : MeasureTheory.Integrable (fun θfb : ι → ℝ ↦
      quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
        P.common + ∑ j : κ, quadForm
          (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
          (P.priv j)) (iidGaussianPhaseMeasure ι δfb) :=
    (h1.add h2).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h123 : MeasureTheory.Integrable (fun θfb : ι → ℝ ↦
      (quadForm (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
        P.common + ∑ j : κ, quadForm
          (outerProdMatrix (hadamardVec hHat (phaseErrorVec θfb)) ⊙ estimationCovMatrix ι δce)
          (P.priv j)) + ∑ j ∈ s, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2)
      (iidGaussianPhaseMeasure ι δfb) :=
    (h12.add h3).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [MeasureTheory.integral_add h123 (MeasureTheory.integrable_const σnSq),
    MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2,
    MeasureTheory.integral_finsetSum Finset.univ
      (fun j _ ↦ integrable_quadForm_est_hadamard hHat (P.priv j) δfb δce),
    MeasureTheory.integral_finsetSum s (fun j _ ↦ integrable_sq_inner_feedback hHat (P.priv j) δfb),
    MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  simp_rw [← integral_sq_inner_estimation, integral_sq_inner_feedback_estimation,
    integral_sq_inner_feedback]

/-- Exact expectation-ratio bridge for `commonRate`. -/
theorem commonRate_eq_logb_expected_gmiSinr_ratio {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    commonRate hHat δfb δce σnSq P = Real.logb 2 (1 +
      (∫ θfb : ι → ℝ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2
        ∂iidGaussianPhaseMeasure ι δfb) /
      (∫ θfb : ι → ℝ, ((∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
        ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
        ∂iidGaussianPhaseMeasure ι δce) +
        ∑ j : κ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 + σnSq)
        ∂iidGaussianPhaseMeasure ι δfb)) := by
  rw [integral_sq_inner_feedback, integral_gmi_den, commonRate_def, commonInterference_def]

/-- Exact expectation-ratio bridge for `privateRate`. -/
theorem privateRate_eq_logb_expected_gmiSinr_ratio {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ)
    (σnSq : ℝ) (P : RSMAPrecoder ι κ) :
    privateRate hHat δfb δce k σnSq P = Real.logb 2 (1 +
      (∫ θfb : ι → ℝ, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2
        ∂iidGaussianPhaseMeasure ι δfb) /
      (∫ θfb : ι → ℝ, ((∫ θce : ι → ℝ, (‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.common⟫_ℂ‖ ^ 2 +
        ∑ j : κ, ‖⟪hadamardVec (hadamardVec hHat (phaseErrorVec θfb))
          (phaseErrorVec θce - WithLp.toLp 2 (1 : ι → ℂ)), P.priv j⟫_ℂ‖ ^ 2)
        ∂iidGaussianPhaseMeasure ι δce) +
        ∑ j ∈ Finset.univ.erase k, ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 +
        σnSq) ∂iidGaussianPhaseMeasure ι δfb)) := by
  rw [integral_sq_inner_feedback, integral_gmi_den, privateRate_def, privateInterference_def]

private lemma concaveOn_logb_one_add_div {σnSq : ℝ} (hσ : 0 < σnSq) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ Real.logb 2 (1 + x / σnSq)) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 1 + x / σnSq ∈ Set.Ioi (0 : ℝ) := by
    have : 0 ≤ x / σnSq := div_nonneg hx hσ.le; simp only [Set.mem_Ioi]; linarith
  have hy' : 1 + y / σnSq ∈ Set.Ioi (0 : ℝ) := by
    have : 0 ≤ y / σnSq := div_nonneg hy hσ.le; simp only [Set.mem_Ioi]; linarith
  have hlin : 1 + (a * x + b * y) / σnSq = a * (1 + x / σnSq) + b * (1 + y / σnSq) := by
    calc 1 + (a * x + b * y) / σnSq = (a + b) + (a * x + b * y) / σnSq := by rw [hab]
      _ = a * (1 + x / σnSq) + b * (1 + y / σnSq) := by ring
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at hlog ⊢; rw [← hlin] at hlog
  change a * (Real.log (1 + x / σnSq) / Real.log 2) + b * (Real.log (1 + y / σnSq) / Real.log 2) ≤
    Real.log (1 + (a * x + b * y) / σnSq) / Real.log 2
  calc a * (Real.log (1 + x / σnSq) / Real.log 2) + b * (Real.log (1 + y / σnSq) / Real.log 2) =
        (a * Real.log (1 + x / σnSq) + b * Real.log (1 + y / σnSq)) / Real.log 2 := by ring
    _ ≤ Real.log (1 + (a * x + b * y) / σnSq) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num)).le

/-- Jensen's inequality upper bound in the constant-interference regime (`0 < σnSq`, `δce = 0`,
`P.priv = 0`): `ergodicGMICommonRate hHat δfb 0 σnSq P ≤ commonRate hHat δfb 0 σnSq P`. -/
theorem ergodicGMICommonRate_le_commonRate_of_priv_zero_perfectCSIR {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] (hHat : EuclideanSpace ℂ ι) (δfb : NNReal) {σnSq : ℝ}
    (hσ : 0 < σnSq) {P : RSMAPrecoder ι κ} (hpriv : P.priv = 0) :
    ergodicGMICommonRate hHat δfb 0 σnSq P ≤ commonRate hHat δfb 0 σnSq P := by
  have hsinr : ∀ θfb : ι → ℝ, gmiCommonSinr hHat 0 σnSq P θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2 / σnSq := fun θfb ↦ by
    rw [gmiCommonSinr_eq, hpriv]; simp
  have herg : ergodicGMICommonRate hHat δfb 0 σnSq P = ∫ θfb : ι → ℝ,
      Real.logb 2 (1 + ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2 / σnSq)
      ∂iidGaussianPhaseMeasure ι δfb := by rw [ergodicGMICommonRate_def]; simp_rw [hsinr]
  have hcomm : commonRate hHat δfb 0 σnSq P = Real.logb 2 (1 + (∫ θfb : ι → ℝ,
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2
      ∂iidGaussianPhaseMeasure ι δfb) / σnSq) := by
    rw [commonRate_perfectCSIR, hpriv, integral_sq_inner_feedback]; simp
  rw [herg, hcomm]
  exact (concaveOn_logb_one_add_div hσ).le_map_integral
    (ContinuousOn.logb (continuousOn_const.add (continuousOn_id.div_const σnSq)) fun x hx ↦
      ne_of_gt (by have := div_nonneg hx hσ.le; linarith))
    isClosed_Ici (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_sq_inner_feedback hHat P.common δfb)
    (by simpa only [hsinr, Function.comp_def] using
      integrable_logb_one_add_gmiCommonSinr hHat δfb 0 hσ P)

/-- Jensen's inequality upper bound in the constant-interference regime (`0 < σnSq`, `δce = 0`,
`∀ j, j ≠ k → P.priv j = 0`):
`ergodicGMIPrivateRate hHat δfb 0 k σnSq P ≤ privateRate hHat δfb 0 k σnSq P`. -/
theorem ergodicGMIPrivateRate_le_privateRate_of_other_priv_zero_perfectCSIR {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι)
    (δfb : NNReal) (k : κ) {σnSq : ℝ} (hσ : 0 < σnSq) {P : RSMAPrecoder ι κ}
    (hpriv : ∀ j : κ, j ≠ k → P.priv j = 0) :
    ergodicGMIPrivateRate hHat δfb 0 k σnSq P ≤ privateRate hHat δfb 0 k σnSq P := by
  have hsinr : ∀ θfb : ι → ℝ, gmiPrivateSinr hHat 0 k σnSq P θfb =
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2 / σnSq := fun θfb ↦ by
    rw [gmiPrivateSinr_perfectCSIR]
    have hsum : ∑ j ∈ Finset.univ.erase k,
        ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv j⟫_ℂ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hpriv j (Finset.ne_of_mem_erase hj), inner_zero_right, norm_zero, zero_pow two_ne_zero]
    rw [hsum, zero_add]
  have herg : ergodicGMIPrivateRate hHat δfb 0 k σnSq P = ∫ θfb : ι → ℝ,
      Real.logb 2 (1 + ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2 / σnSq)
      ∂iidGaussianPhaseMeasure ι δfb := by rw [ergodicGMIPrivateRate_def]; simp_rw [hsinr]
  have hprivRate : privateRate hHat δfb 0 k σnSq P = Real.logb 2 (1 + (∫ θfb : ι → ℝ,
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2
      ∂iidGaussianPhaseMeasure ι δfb) / σnSq) := by
    rw [privateRate_perfectCSIR, integral_sq_inner_feedback]
    have hsum : ∑ j ∈ Finset.univ.erase k,
        quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hpriv j (Finset.ne_of_mem_erase hj), quadForm_vec_zero]
    rw [hsum, zero_add]
  rw [herg, hprivRate]
  exact (concaveOn_logb_one_add_div hσ).le_map_integral
    (ContinuousOn.logb (continuousOn_const.add (continuousOn_id.div_const σnSq)) fun x hx ↦
      ne_of_gt (by have := div_nonneg hx hσ.le; linarith))
    isClosed_Ici (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_sq_inner_feedback hHat (P.priv k) δfb)
    (by simpa only [hsinr, Function.comp_def] using
      integrable_logb_one_add_gmiPrivateSinr hHat δfb 0 k hσ P)

private lemma integrable_logb_one_add_sq_inner_div {ι : Type*} [Fintype ι]
    (hHat p : EuclideanSpace ℂ ι) (δfb : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq) :
    MeasureTheory.Integrable (fun θfb : ι → ℝ ↦
      Real.logb 2 (1 + ‖⟪hadamardVec hHat (phaseErrorVec θfb), p⟫_ℂ‖ ^ 2 / σnSq))
      (iidGaussianPhaseMeasure ι δfb) := by
  refine integrable_logb_one_add_sinr hHat δfb 0 hσ (0 : RSMAPrecoder ι Empty) p ∅ _
    (fun _ ↦ div_nonneg (sq_nonneg _) hσ.le) (fun θfb ↦ ?_) (fun _ ↦ by simp)
  refine div_le_div_of_nonneg_right ?_ hσ.le
  rw [← norm_hadamardVec_phaseErrorVec_sq hHat θfb, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private lemma integral_logb_one_add_sq_inner_div_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hHat p : EuclideanSpace ℂ ι) (δfb : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq) :
    (∫ θfb : ι → ℝ,
        Real.logb 2 (1 + ‖⟪hadamardVec hHat (phaseErrorVec θfb), p⟫_ℂ‖ ^ 2 / σnSq)
        ∂iidGaussianPhaseMeasure ι δfb) ≤
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) p / σnSq) := by
  rw [← integral_sq_inner_feedback hHat δfb p]
  exact (concaveOn_logb_one_add_div hσ).le_map_integral
    (ContinuousOn.logb (continuousOn_const.add (continuousOn_id.div_const σnSq)) fun x hx ↦
      ne_of_gt (by have := div_nonneg hx hσ.le; linarith))
    isClosed_Ici (MeasureTheory.ae_of_all _ fun _ ↦ sq_nonneg _)
    (integrable_sq_inner_feedback hHat p δfb)
    (integrable_logb_one_add_sq_inner_div hHat p δfb hσ)

/-- Unconditional noise-only analytical upper bound on `ergodicGMICommonRate` via interference
omission and Jensen's inequality (`0 < σnSq`). -/
theorem ergodicGMICommonRate_le_logb_signal_div_noise {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) :
    ergodicGMICommonRate hHat δfb δce σnSq P ≤
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) P.common / σnSq) := by
  refine (MeasureTheory.integral_mono
    (integrable_logb_one_add_gmiCommonSinr hHat δfb δce hσ P)
    (integrable_logb_one_add_sq_inner_div hHat P.common δfb hσ) fun θfb ↦ ?_).trans
    (integral_logb_one_add_sq_inner_div_le hHat P.common δfb hσ)
  refine Real.logb_le_logb_of_le (by norm_num)
    (by linarith [gmiCommonSinr_nonneg hHat δce hσ.le P θfb]) ?_
  have hsinr : gmiCommonSinr hHat δce σnSq P θfb ≤
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.common⟫_ℂ‖ ^ 2 / σnSq := by
    rw [gmiCommonSinr_def]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hσ
      (le_add_of_nonneg_left (gmi_den_nonneg hHat δce P Finset.univ θfb))
  linarith

/-- Unconditional noise-only analytical upper bound on `ergodicGMIPrivateRate` via interference
omission and Jensen's inequality (`0 < σnSq`). -/
theorem ergodicGMIPrivateRate_le_logb_signal_div_noise {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : NNReal) (k : κ)
    {σnSq : ℝ} (hσ : 0 < σnSq) (P : RSMAPrecoder ι κ) :
    ergodicGMIPrivateRate hHat δfb δce k σnSq P ≤
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) / σnSq) := by
  refine (MeasureTheory.integral_mono
    (integrable_logb_one_add_gmiPrivateSinr hHat δfb δce k hσ P)
    (integrable_logb_one_add_sq_inner_div hHat (P.priv k) δfb hσ) fun θfb ↦ ?_).trans
    (integral_logb_one_add_sq_inner_div_le hHat (P.priv k) δfb hσ)
  refine Real.logb_le_logb_of_le (by norm_num)
    (by linarith [gmiPrivateSinr_nonneg hHat δce k hσ.le P θfb]) ?_
  have hsinr : gmiPrivateSinr hHat δce k σnSq P θfb ≤
      ‖⟪hadamardVec hHat (phaseErrorVec θfb), P.priv k⟫_ℂ‖ ^ 2 / σnSq := by
    rw [gmiPrivateSinr_def]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hσ
      (le_add_of_nonneg_left (gmi_den_nonneg hHat δce P (Finset.univ.erase k) θfb))
  linarith

/-- Unconditional noise-only analytical upper bound on `commonRate` via interference omission
(`0 < σnSq`). -/
theorem commonRate_le_logb_signal_div_noise {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) :
    commonRate hHat δfb δce σnSq P ≤
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) P.common / σnSq) := by
  rw [commonRate_def]
  have hden := commonInterference_nonneg hHat δfb δce P
  have hnum := quadForm_effectiveFeedbackMatrix_nonneg hHat δfb P.common
  refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
  · have : 0 ≤ quadForm (effectiveFeedbackMatrix hHat δfb) P.common /
        (commonInterference hHat δfb δce P + σnSq) := div_nonneg hnum (by linarith)
    linarith
  · gcongr; linarith

/-- Unconditional noise-only analytical upper bound on `privateRate` via interference omission
(`0 < σnSq`). -/
theorem privateRate_le_logb_signal_div_noise {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : EuclideanSpace ℂ ι) (δfb δce : ℝ) (k : κ) {σnSq : ℝ} (hσ : 0 < σnSq)
    (P : RSMAPrecoder ι κ) :
    privateRate hHat δfb δce k σnSq P ≤
      Real.logb 2 (1 + quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) / σnSq) := by
  rw [privateRate_def]
  have hden := privateInterference_nonneg hHat δfb δce k P
  have hnum := quadForm_effectiveFeedbackMatrix_nonneg hHat δfb (P.priv k)
  refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
  · have : 0 ≤ quadForm (effectiveFeedbackMatrix hHat δfb) (P.priv k) /
        (privateInterference hHat δfb δce k P + σnSq) := div_nonneg hnum (by linarith)
    linarith
  · gcongr; linarith

/-! ### Stochastic Ergodic Offered Rate and Problem $\mathscr{P}_1$ Bridges -/

/-- True stochastic total offered rate `R_k = R_{p,k} + C_k` of user `k` using the
expectation-level ergodic GMI private rate `ergodicGMIPrivateRate`. -/
noncomputable def ergodicOfferedRate {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (c : κ → ℝ) (k : κ) : ℝ :=
  ergodicGMIPrivateRate (hHat k) δfb δce k σnSq P + c k

/-- Definitional unfolding lemma for `ergodicOfferedRate`. -/
theorem ergodicOfferedRate_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (c : κ → ℝ) (k : κ) :
    ergodicOfferedRate hHat δfb δce σnSq P c k =
      ergodicGMIPrivateRate (hHat k) δfb δce k σnSq P + c k :=
  rfl

/-- Under the zero precoder, `ergodicOfferedRate` reduces to the common rate portion `c k`. -/
@[simp, grind =]
theorem ergodicOfferedRate_zero_precoder {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (c : κ → ℝ) (k : κ) :
    ergodicOfferedRate hHat δfb δce σnSq (0 : RSMAPrecoder ι κ) c k = c k := by
  simp [ergodicOfferedRate_def]

/-- Under zero common rate allocation, `ergodicOfferedRate` reduces to `ergodicGMIPrivateRate`. -/
@[simp, grind =]
theorem ergodicOfferedRate_zero_common {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (k : κ) :
    ergodicOfferedRate hHat δfb δce σnSq P 0 k =
      ergodicGMIPrivateRate (hHat k) δfb δce k σnSq P := by
  simp [ergodicOfferedRate_def]

/-- Expresses `ergodicOfferedRate` in terms of `totalUserRate`. -/
theorem ergodicOfferedRate_eq_totalUserRate {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq : ℝ) (P : RSMAPrecoder ι κ)
    (c : κ → ℝ) (k : κ) :
    ergodicOfferedRate hHat δfb δce σnSq P c k =
      totalUserRate (ergodicGMIPrivateRate (hHat k) δfb δce k σnSq P) (c k) :=
  rfl

/-- Nonnegativity of `ergodicOfferedRate` for `0 ≤ σnSq` and nonnegative `c k`. -/
theorem ergodicOfferedRate_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (P : RSMAPrecoder ι κ) {c : κ → ℝ} (hc : ∀ j : κ, 0 ≤ c j) (k : κ) :
    0 ≤ ergodicOfferedRate hHat δfb δce σnSq P c k :=
  add_nonneg (ergodicGMIPrivateRate_nonneg (hHat k) δfb δce k hσ P) (hc k)

/-- Under perfect CSIT (`δfb = 0`), `ergodicOfferedRate` equals `offeredRate`. -/
theorem ergodicOfferedRate_zero_feedback {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δce : NNReal) (σnSq : ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) (k : κ) :
    ergodicOfferedRate hHat 0 δce σnSq P c k = offeredRate hHat 0 δce σnSq P c k := by
  rw [ergodicOfferedRate_def, offeredRate_def, ergodicGMIPrivateRate_zero_feedback]

/-- Jensen's inequality upper bound comparing `ergodicOfferedRate` to `offeredRate` in the
constant-interference regime (`0 < σnSq`, `δce = 0`, `∀ j, j ≠ k → P.priv j = 0`). -/
theorem ergodicOfferedRate_le_offeredRate_of_other_priv_zero_perfectCSIR {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δfb : NNReal)
    {σnSq : ℝ} (hσ : 0 < σnSq) {P : RSMAPrecoder ι κ} (c : κ → ℝ) (k : κ)
    (hpriv : ∀ j : κ, j ≠ k → P.priv j = 0) :
    ergodicOfferedRate hHat δfb 0 σnSq P c k ≤ offeredRate hHat δfb 0 σnSq P c k := by
  rw [ergodicOfferedRate_def, offeredRate_def]
  gcongr
  exact ergodicGMIPrivateRate_le_privateRate_of_other_priv_zero_perfectCSIR (hHat k) δfb k hσ hpriv

/-- Feasibility predicate for the original RSMA rate-matching problem `\mathscr{P}_1` formulated
with the true stochastic expectation-level ergodic GMI common rate `ergodicGMICommonRate`
(`\label{RCEq1}`, `\label{PF1CST1}`–`\label{PF1CST3}`). -/
def IsFeasibleP1Ergodic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq Pt : ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) : Prop :=
  (∀ k : κ, ∑ j : κ, c j ≤ ergodicGMICommonRate (hHat k) δfb δce σnSq P) ∧
    (∀ k : κ, 0 ≤ c k) ∧
    (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι)

/-- Definitional unfolding lemma for `IsFeasibleP1Ergodic`. -/
theorem isFeasibleP1Ergodic_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq Pt : ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsFeasibleP1Ergodic hHat δfb δce σnSq Pt P c =
      ((∀ k : κ, ∑ j : κ, c j ≤ ergodicGMICommonRate (hHat k) δfb δce σnSq P) ∧
        (∀ k : κ, 0 ≤ c k) ∧
        (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι)) :=
  rfl

/-- Characterization of `IsFeasibleP1Ergodic` as a conjunction of its three constraint families. -/
@[simp, grind =]
theorem isFeasibleP1Ergodic_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq Pt : ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsFeasibleP1Ergodic hHat δfb δce σnSq Pt P c ↔
      (∀ k : κ, ∑ j : κ, c j ≤ ergodicGMICommonRate (hHat k) δfb δce σnSq P) ∧
        (∀ k : κ, 0 ≤ c k) ∧
        (∀ m : ι, perFeedPower P m ≤ Pt / Fintype.card ι) :=
  Iff.rfl

/-- For `0 ≤ σnSq` and `0 ≤ Pt`, the zero precoder and zero common rate allocation satisfy
`IsFeasibleP1Ergodic`. -/
theorem isFeasibleP1Ergodic_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) {σnSq Pt : ℝ}
    (hσ : 0 ≤ σnSq) (hPt : 0 ≤ Pt) :
    IsFeasibleP1Ergodic hHat δfb δce σnSq Pt 0 0 := by
  refine ⟨fun k ↦ ?_, fun _ ↦ le_rfl, fun m ↦ ?_⟩
  · simp only [Pi.zero_apply, Finset.sum_const_zero]
    exact ergodicGMICommonRate_nonneg (hHat k) δfb δce hσ 0
  · rw [perFeedPower_zero]
    exact div_nonneg hPt (Nat.cast_nonneg _)

/-- Under perfect CSIT (`δfb = 0`), `IsFeasibleP1Ergodic` is equivalent to `IsFeasibleP1`. -/
theorem isFeasibleP1Ergodic_zero_feedback_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (hHat : κ → EuclideanSpace ℂ ι) (δce : NNReal) (σnSq Pt : ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsFeasibleP1Ergodic hHat 0 δce σnSq Pt P c ↔ IsFeasibleP1 hHat 0 δce σnSq Pt P c := by
  simp only [isFeasibleP1Ergodic_iff, isFeasibleP1_iff, ergodicGMICommonRate_zero_feedback]

/-- In the constant-interference regime (`0 < σnSq`, `δce = 0`, `P.priv = 0`), any tuple feasible
for `IsFeasibleP1Ergodic` is also feasible for `IsFeasibleP1`. -/
theorem isFeasibleP1_of_isFeasibleP1Ergodic_of_priv_zero_perfectCSIR {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] {hHat : κ → EuclideanSpace ℂ ι} {δfb : NNReal} {σnSq Pt : ℝ}
    (hσ : 0 < σnSq) {P : RSMAPrecoder ι κ} (hpriv : P.priv = 0) {c : κ → ℝ}
    (hP : IsFeasibleP1Ergodic hHat δfb 0 σnSq Pt P c) :
    IsFeasibleP1 hHat δfb 0 σnSq Pt P c :=
  ⟨fun k ↦ (hP.1 k).trans
    (ergodicGMICommonRate_le_commonRate_of_priv_zero_perfectCSIR (hHat k) δfb hσ hpriv),
    hP.2.1, hP.2.2⟩

/-- Global optimality predicate for the true stochastic ergodic RSMA rate-matching problem
`\mathscr{P}_1` using `ergodicOfferedRate` and `IsFeasibleP1Ergodic`. -/
def IsOptimalP1Ergodic {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) : Prop :=
  IsFeasibleP1Ergodic hHat δfb δce σnSq Pt P c ∧
    ∀ P' c', IsFeasibleP1Ergodic hHat δfb δce σnSq Pt P' c' →
      l2MismatchObjective rTarget (ergodicOfferedRate hHat δfb δce σnSq P c) ≤
        l2MismatchObjective rTarget (ergodicOfferedRate hHat δfb δce σnSq P' c')

/-- Definitional unfolding lemma for `IsOptimalP1Ergodic`. -/
theorem isOptimalP1Ergodic_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsOptimalP1Ergodic hHat δfb δce σnSq Pt rTarget P c =
      (IsFeasibleP1Ergodic hHat δfb δce σnSq Pt P c ∧
        ∀ P' c', IsFeasibleP1Ergodic hHat δfb δce σnSq Pt P' c' →
          l2MismatchObjective rTarget (ergodicOfferedRate hHat δfb δce σnSq P c) ≤
            l2MismatchObjective rTarget (ergodicOfferedRate hHat δfb δce σnSq P' c')) :=
  rfl

/-- Characterization of `IsOptimalP1Ergodic`. -/
@[simp, grind =]
theorem isOptimalP1Ergodic_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (hHat : κ → EuclideanSpace ℂ ι) (δfb δce : NNReal) (σnSq Pt : ℝ) (rTarget : κ → ℝ)
    (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsOptimalP1Ergodic hHat δfb δce σnSq Pt rTarget P c ↔
      IsFeasibleP1Ergodic hHat δfb δce σnSq Pt P c ∧
        ∀ P' c', IsFeasibleP1Ergodic hHat δfb δce σnSq Pt P' c' →
          l2MismatchObjective rTarget (ergodicOfferedRate hHat δfb δce σnSq P c) ≤
            l2MismatchObjective rTarget (ergodicOfferedRate hHat δfb δce σnSq P' c') :=
  Iff.rfl

/-- Under perfect CSIT (`δfb = 0`), `IsOptimalP1Ergodic` is equivalent to `IsOptimalP1`. -/
theorem isOptimalP1Ergodic_zero_feedback_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (hHat : κ → EuclideanSpace ℂ ι) (δce : NNReal) (σnSq Pt : ℝ)
    (rTarget : κ → ℝ) (P : RSMAPrecoder ι κ) (c : κ → ℝ) :
    IsOptimalP1Ergodic hHat 0 δce σnSq Pt rTarget P c ↔
      IsOptimalP1 hHat 0 δce σnSq Pt rTarget P c := by
  have hrate : ∀ P' c', ergodicOfferedRate hHat 0 δce σnSq P' c' =
      offeredRate hHat 0 δce σnSq P' c' :=
    fun P' c' ↦ funext fun k ↦ ergodicOfferedRate_zero_feedback hHat δce σnSq P' c' k
  simp only [isOptimalP1Ergodic_iff, isOptimalP1_iff, isFeasibleP1Ergodic_zero_feedback_iff, hrate]

/-- Non-degenerate 2-feed, 2-user joint witness with strictly positive feedback and estimation
phase-error standard deviations (`δfb = 1`, `δce = 1`) satisfying `IsFeasibleP1Ergodic` with
strictly positive stochastic ergodic common rates, private rates, common shares, and offered
rates. -/
theorem ergodicGMIRates_joint_witness :
    ∃ (hHat : Fin 2 → EuclideanSpace ℂ (Fin 2)) (P : RSMAPrecoder (Fin 2) (Fin 2))
      (c : Fin 2 → ℝ),
      IsFeasibleP1Ergodic hHat 1 1 1 4 P c ∧
        ∀ k : Fin 2,
          0 < ergodicGMICommonRate (hHat k) 1 1 1 P ∧
            0 < ergodicGMIPrivateRate (hHat k) 1 1 k 1 P ∧
            0 < c k ∧
            0 < ergodicOfferedRate hHat 1 1 1 P c k := by
  let hHat : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    ![WithLp.toLp 2 ![2, 1], WithLp.toLp 2 ![1, 2]]
  let P : RSMAPrecoder (Fin 2) (Fin 2) :=
    ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2]]⟩
  let rMin : ℝ := min (ergodicGMICommonRate (hHat 0) 1 1 1 P)
    (ergodicGMICommonRate (hHat 1) 1 1 1 P)
  let c : Fin 2 → ℝ := fun _ ↦ rMin / 2
  have hc_pos : ∀ k : Fin 2, 0 < ergodicGMICommonRate (hHat k) 1 1 1 P := by
    intro k
    refine ergodicGMICommonRate_pos (hHat k) 1 1 zero_lt_one ?_
    fin_cases k <;>
      simp [hHat, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_ofNat] <;> norm_num
  have hp_pos : ∀ k : Fin 2, 0 < ergodicGMIPrivateRate (hHat k) 1 1 k 1 P := by
    intro k
    refine ergodicGMIPrivateRate_pos (hHat k) 1 1 k zero_lt_one ?_
    fin_cases k <;>
      simp [hHat, P, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, map_ofNat]
  have hrMin_pos : 0 < rMin := lt_min (hc_pos 0) (hc_pos 1)
  refine ⟨hHat, P, c, ⟨fun k ↦ ?_, fun _ ↦ by dsimp [c]; linarith, fun m ↦ ?_⟩, fun k ↦ ?_⟩
  · have hsum : ∑ j : Fin 2, c j = rMin := by
      rw [Fin.sum_univ_two]
      dsimp [c]
      ring
    rw [hsum]
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  · fin_cases m <;>
      simp [perFeedPower_def, P, Fin.sum_univ_two] <;> norm_num
  · refine ⟨hc_pos k, hp_pos k, by dsimp [c]; linarith, ?_⟩
    rw [ergodicOfferedRate_def]
    exact add_pos (hp_pos k) (by dsimp [c]; linarith)

end Papers.arxiv_2502_05535
