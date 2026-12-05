module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Dolinsky, "Exponential hedging for the
   Ornstein–Uhlenbeck process in the presence of linear price impact", arXiv:2509.25472,
   https://arxiv.org/abs/2509.25472, DOI: https://doi.org/10.1017/jpr.2026.10124. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25472.SimpleDualMoments

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Density

/-!
# Simple-Measure Density in the Dual Variational Problem

Proves $L^2(\mathrm{d}t \otimes \hat{\mathbb{P}})$-to-`dualObjective` continuity along bounded
strongly predictable dual drift approximations, combining it with
`tendsto_dualObjective_truncatedDual` to show that the infimum of `dualObjective` over
`IsSimpleDualRate` measures equals both `optimalCertaintyEquivalent` and the infimum over
`IsDualAdmissibleMeasure`, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.25472».exists_seq_isSimpleDualRate_tendsto_dualObjective_of_bdd`:
  for any uniformly bounded strongly predictable drift `H` vanishing after `T`, there exists a
  sequence of `IsSimpleDualRate ℱ T` drifts whose `dualObjective` converges to that of `H`.
* `Papers.«arxiv-2509.25472».exists_isSimpleDualRate_dualObjective_lt`: ε-optimality of
  `IsSimpleDualRate` measures for `dualObjective`.
* `Papers.«arxiv-2509.25472».exists_seq_isSimpleDualRate_tendsto_dualObjective`: minimizing
  sequence of `IsSimpleDualRate` measures converging to `optimalCertaintyEquivalent`.
* `Papers.«arxiv-2509.25472».sInf_dualObjective_simpleDualMeasure_eq_optimalCertaintyEquivalent`,
  `Papers.«arxiv-2509.25472».sInf_dualObjective_simpleDualMeasure_eq_sInf_dualAdmissible`:
  first statement of Lemma 2.1 (`\label{lem1}`).

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem1}`), lines 342–349 and 370–371 of
  `arxiv.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section SimpleDualDensityHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integral_abs_mul_le_sqrt {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ Real.sqrt ((∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ) := by
  have hf' : MemLp (fun x ↦ |f x|) 2 μ := by simpa only [Real.norm_eq_abs] using hf.norm
  have hg' : MemLp (fun x ↦ |g x|) 2 μ := by simpa only [Real.norm_eq_abs] using hg.norm
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf' hg'
  simp_rw [sq_abs] at hcs
  have hnn : 0 ≤ ∫ x, |f x| * |g x| ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt hcs)

private lemma pieceB_num_moments {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {t T : ℝ≥0}
    (ht : t ≤ T) {K : ℝ} (hK0 : 0 ≤ K) {U : ℝ≥0 → Ω → ℝ}
    (hU_pred : IsStronglyPredictable ℱ U)
    (hU_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |U s ω| ≤ K) (hU_gt : ∀ s > T, ∀ ω, U s ω = 0) :
    let R := refMeasure hW μ S₀ T
    let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
    let Y : Ω → ℝ := fun ω ↦ ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W t ω
    let Z : Ω → ℝ := hR_bm.stochasticExp U T
    let N : Ω → ℝ := R[fun ω ↦ Z ω * Y ω | ℱ t]
    let D : Ω → ℝ := R[Z | ℱ t]
    Integrable (fun ω ↦ N ω ^ 4) R ∧
      Integrable (fun ω ↦ N ω ^ 8) R ∧
      ∫ ω, N ω ^ 4 ∂R ≤ (1 / 2 : ℝ) * (Real.exp (28 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 8 ∂R) ∧
      ∫ ω, N ω ^ 8 ∂R ≤
        (1 / 2 : ℝ) * (Real.exp (120 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 16 ∂R) ∧
      Integrable Z R ∧
      Integrable (fun ω ↦ Z ω * Y ω) R ∧
      Integrable (fun ω ↦ N ω ^ 2 * (D ω)⁻¹) R := by
  intro R hR_bm Y Z N D
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hY16 : Integrable (fun ω ↦ Y ω ^ 16) R :=
    integrable_ouCenteredPrice_sub_pow_sixteen hW hWc μ S₀ ht
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hY_sm : StronglyMeasurable Y :=
    ((stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc T).mono (ℱ.le T)).sub
      ((stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc t).mono (ℱ.le t))
  have hY8 : Integrable (fun ω ↦ Y ω ^ 8) R := by
    refine ((integrable_const (1 : ℝ)).add hY16).mono' (hY_sm.pow 8).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide : Even 8) _)]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (Y ω ^ 8 - 1), show (Y ω ^ 8) ^ 2 = Y ω ^ 16 by ring]
  have h4_abs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have h8_abs (x : ℝ) : |x| ^ 8 = x ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hU_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hU_pred hK0 hU_bdd hU_gt
  obtain ⟨hZ_lp1, _⟩ :=
    integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hU_loc hU_bdd (p := 1) le_rfl
  obtain ⟨hZ_lp8, hZ_int8⟩ :=
    integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hU_loc hU_bdd (p := 8) (by norm_num)
  obtain ⟨hZ_lp16, hZ_int16⟩ :=
    integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hU_loc hU_bdd (p := 16) (by norm_num)
  have hZ_sm := (hR_bm.stronglyAdapted_stochasticExp hU_pred T).mono (ℱ.le T)
  have hZ_int : Integrable Z R := by
    rw [ENNReal.ofReal_one] at hZ_lp1; exact memLp_one_iff_integrable.mp hZ_lp1
  have hZ8_int : Integrable (fun ω ↦ (Z ω) ^ 8) R := by
    have h := hZ_lp8.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    exact h.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_bm.stochasticExp_nonneg U T ω)]
      norm_cast)
  have hZ16_int : Integrable (fun ω ↦ (Z ω) ^ 16) R := by
    have h := hZ_lp16.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal (by norm_num)] at h
    exact h.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_bm.stochasticExp_nonneg U T ω)]
      norm_cast)
  have hZY4 : Integrable (fun ω ↦ ‖Z ω * Y ω‖ ^ (4 : ℝ)) R := by
    refine ((hZ8_int.add hY8).const_mul (1 / 2 : ℝ)).mono'
      (((hZ_sm.mul hY_sm).norm).aestronglyMeasurable.pow 4 |>.congr (.of_forall fun ω ↦ by
        dsimp only; norm_cast)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 4), Pi.add_apply]
    norm_cast
    rw [Real.norm_eq_abs, abs_mul, mul_pow, h4_abs (Z ω), h4_abs (Y ω)]
    nlinarith [sq_nonneg (Z ω ^ 4 - Y ω ^ 4),
      show (Z ω ^ 4) ^ 2 = Z ω ^ 8 by ring, show (Y ω ^ 4) ^ 2 = Y ω ^ 8 by ring]
  have hZY8 : Integrable (fun ω ↦ ‖Z ω * Y ω‖ ^ (8 : ℝ)) R := by
    refine ((hZ16_int.add hY16).const_mul (1 / 2 : ℝ)).mono'
      (((hZ_sm.mul hY_sm).norm).aestronglyMeasurable.pow 8 |>.congr (.of_forall fun ω ↦ by
        dsimp only; norm_cast)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) 8), Pi.add_apply]
    norm_cast
    rw [Real.norm_eq_abs, abs_mul, mul_pow, h8_abs (Z ω), h8_abs (Y ω)]
    nlinarith [sq_nonneg (Z ω ^ 8 - Y ω ^ 8),
      show (Z ω ^ 8) ^ 2 = Z ω ^ 16 by ring, show (Y ω ^ 8) ^ 2 = Y ω ^ 16 by ring]
  have hZY_int : Integrable (fun ω ↦ Z ω * Y ω) R := by
    refine ((integrable_const (1 : ℝ)).add hZY4).mono' (hZ_sm.mul hY_sm).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]; norm_cast
    nlinarith [sq_nonneg (|Z ω * Y ω| - 1), sq_abs (Z ω * Y ω),
      sq_nonneg ((Z ω * Y ω) ^ 2 - 1),
      show ((Z ω * Y ω) ^ 2) ^ 2 = |Z ω * Y ω| ^ 4 by rw [← pow_mul, h4_abs]]
  have hN4_norm : Integrable (fun ω ↦ ‖N ω‖ ^ (4 : ℝ)) R := by
    have hZY4_lp : MemLp (fun ω ↦ Z ω * Y ω) (ENNReal.ofReal 4) R := by
      refine (integrable_norm_rpow_iff (hZ_sm.mul hY_sm).aestronglyMeasurable
        (by norm_num) ENNReal.ofReal_ne_top).1 ?_
      rwa [ENNReal.toReal_ofReal (by norm_num)]
    have h := (hZY4_lp.condExp (m := ℱ t)
      (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4)).integrable_norm_rpow
      (by norm_num) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hN4_int : Integrable (fun ω ↦ N ω ^ 4) R :=
    hN4_norm.congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs]; norm_cast; exact h4_abs (N ω))
  have hN8_norm : Integrable (fun ω ↦ ‖N ω‖ ^ (8 : ℝ)) R := by
    have hZY8_lp : MemLp (fun ω ↦ Z ω * Y ω) (ENNReal.ofReal 8) R := by
      refine (integrable_norm_rpow_iff (hZ_sm.mul hY_sm).aestronglyMeasurable
        (by norm_num) ENNReal.ofReal_ne_top).1 ?_
      rwa [ENNReal.toReal_ofReal (by norm_num)]
    have h := (hZY8_lp.condExp (m := ℱ t)
      (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 8)).integrable_norm_rpow
      (by norm_num) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hN8_int : Integrable (fun ω ↦ N ω ^ 8) R :=
    hN8_norm.congr (.of_forall fun ω ↦ by
      dsimp only; rw [Real.norm_eq_abs]; norm_cast; exact h8_abs (N ω))
  have hN4_le :
      ∫ ω, N ω ^ 4 ∂R ≤ (1 / 2 : ℝ) * (Real.exp (28 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 8 ∂R) := by
    have h1 := integral_norm_condExp_rpow_le (m := ℱ t) (μ := R) (f := fun ω ↦ Z ω * Y ω)
      (p := 4) (by norm_num) hZY4
    have heq_lhs : ∫ ω, ‖N ω‖ ^ (4 : ℝ) ∂R = ∫ ω, N ω ^ 4 ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs]; norm_cast; exact h4_abs (N ω))
    have hdom : ∫ ω, ‖Z ω * Y ω‖ ^ (4 : ℝ) ∂R ≤ ∫ ω, (1 / 2 : ℝ) * (Z ω ^ 8 + Y ω ^ 8) ∂R := by
      refine integral_mono hZY4 ((hZ8_int.add hY8).const_mul (1 / 2 : ℝ)) fun ω ↦ ?_
      dsimp only
      rw [Real.norm_eq_abs]; norm_cast; rw [abs_mul, mul_pow, h4_abs (Z ω), h4_abs (Y ω)]
      nlinarith [sq_nonneg (Z ω ^ 4 - Y ω ^ 4),
        show (Z ω ^ 4) ^ 2 = Z ω ^ 8 by ring, show (Y ω ^ 4) ^ 2 = Y ω ^ 8 by ring]
    rw [integral_const_mul, integral_add hZ8_int hY8] at hdom
    have hZ8_eq : ∫ ω, Z ω ^ 8 ∂R = ∫ ω, Z ω ^ (8 : ℝ) ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; norm_cast)
    have h28 : (8 : ℝ) * (8 - 1) / 2 * K ^ 2 * (T : ℝ) = 28 * K ^ 2 * (T : ℝ) := by ring
    rw [hZ8_eq] at hdom; rw [h28] at hZ_int8
    exact heq_lhs.symm.trans_le (h1.trans (hdom.trans (by linarith)))
  have hN8_le :
      ∫ ω, N ω ^ 8 ∂R ≤ (1 / 2 : ℝ) * (Real.exp (120 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 16 ∂R) := by
    have h1 := integral_norm_condExp_rpow_le (m := ℱ t) (μ := R) (f := fun ω ↦ Z ω * Y ω)
      (p := 8) (by norm_num) hZY8
    have heq_lhs : ∫ ω, ‖N ω‖ ^ (8 : ℝ) ∂R = ∫ ω, N ω ^ 8 ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs]; norm_cast; exact h8_abs (N ω))
    have hdom : ∫ ω, ‖Z ω * Y ω‖ ^ (8 : ℝ) ∂R ≤ ∫ ω, (1 / 2 : ℝ) * (Z ω ^ 16 + Y ω ^ 16) ∂R := by
      refine integral_mono hZY8 ((hZ16_int.add hY16).const_mul (1 / 2 : ℝ)) fun ω ↦ ?_
      dsimp only
      rw [Real.norm_eq_abs]; norm_cast; rw [abs_mul, mul_pow, h8_abs (Z ω), h8_abs (Y ω)]
      nlinarith [sq_nonneg (Z ω ^ 8 - Y ω ^ 8),
        show (Z ω ^ 8) ^ 2 = Z ω ^ 16 by ring, show (Y ω ^ 8) ^ 2 = Y ω ^ 16 by ring]
    rw [integral_const_mul, integral_add hZ16_int hY16] at hdom
    have hZ16_eq : ∫ ω, Z ω ^ 16 ∂R = ∫ ω, Z ω ^ (16 : ℝ) ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; norm_cast)
    have h120 : (16 : ℝ) * (16 - 1) / 2 * K ^ 2 * (T : ℝ) = 120 * K ^ 2 * (T : ℝ) := by ring
    rw [hZ16_eq] at hdom; rw [h120] at hZ_int16
    exact heq_lhs.symm.trans_le (h1.trans (hdom.trans (by linarith)))
  obtain ⟨_, hDi8_int, _⟩ :=
    condExp_stochasticExp_pos_and_inv_pow_eight_le hW hWc μ S₀ t hU_pred hK0 hU_bdd hU_gt
  have hterm_int : Integrable (fun ω ↦ N ω ^ 2 * (D ω)⁻¹) R := by
    have hsm : StronglyMeasurable (fun ω ↦ N ω ^ 2 * (D ω)⁻¹) :=
      (((stronglyMeasurable_condExp (μ := R) (m := ℱ t) (f := fun ω ↦ Z ω * Y ω)).pow 2).mul
        (stronglyMeasurable_condExp (μ := R) (m := ℱ t)
          (f := Z)).measurable.inv.stronglyMeasurable).mono (ℱ.le t)
    refine ((hN4_int.const_mul (1 / 2 : ℝ)).add
      ((integrable_const (3 / 8 : ℝ)).add (hDi8_int.const_mul (1 / 8 : ℝ)))).mono'
      hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    dsimp only [Pi.add_apply]
    have hD2 : ((D ω)⁻¹) ^ 2 ≤ 3 / 4 + (1 / 4 : ℝ) * (D ω)⁻¹ ^ 8 := by
      nlinarith [sq_nonneg (((D ω)⁻¹) ^ 2 - 1), sq_nonneg (((D ω)⁻¹) ^ 4 - 1),
        show (((D ω)⁻¹) ^ 2) ^ 2 = (D ω)⁻¹ ^ 4 by ring,
        show (((D ω)⁻¹) ^ 4) ^ 2 = (D ω)⁻¹ ^ 8 by ring]
    have hab : N ω ^ 2 * |(D ω)⁻¹| ≤ (1 / 2 : ℝ) * (N ω ^ 4 + ((D ω)⁻¹) ^ 2) := by
      nlinarith [sq_nonneg (N ω ^ 2 - |(D ω)⁻¹|), sq_abs (D ω)⁻¹]
    linarith
  exact ⟨hN4_int, hN8_int, hN4_le, hN8_le, hZ_int, hZY_int, hterm_int⟩

private lemma pieceB_diff_num_den {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {t T : ℝ≥0} (ht : t ≤ T)
    {K : ℝ} (hK0 : 0 ≤ K) (Gk H : ℝ≥0 → Ω → ℝ)
    (hGk_pred : IsStronglyPredictable ℱ Gk) (hGk_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |Gk s ω| ≤ K)
    (hGk_gt : ∀ s > T, ∀ ω, Gk s ω = 0)
    (hH_pred : IsStronglyPredictable ℱ H) (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K)
    (hH_gt : ∀ s > T, ∀ ω, H s ω = 0) :
    let R := refMeasure hW μ S₀ T
    let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
    let Y : Ω → ℝ := fun ω ↦ ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W t ω
    let Z : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun U ↦ hR_bm.stochasticExp U T
    let N : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun U ↦ R[fun ω ↦ Z U ω * Y ω | ℱ t]
    let D : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun U ↦ R[Z U | ℱ t]
    MemLp (fun ω ↦ N Gk ω - N H ω) 2 R ∧
      ∫ ω, (N Gk ω - N H ω) ^ 2 ∂R ≤
        Real.sqrt ((∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R) ∧
      MemLp (fun ω ↦ D H ω - D Gk ω) 2 R ∧
      ∫ ω, (D H ω - D Gk ω) ^ 2 ∂R ≤ Real.sqrt (∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) := by
  intro R hR_bm Y Z N D
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hY16 : Integrable (fun ω ↦ Y ω ^ 16) R :=
    integrable_ouCenteredPrice_sub_pow_sixteen hW hWc μ S₀ ht
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hY_sm : StronglyMeasurable Y :=
    ((stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc T).mono (ℱ.le T)).sub
      ((stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc t).mono (ℱ.le t))
  have hY4 : Integrable (fun ω ↦ Y ω ^ 4) R := by
    refine ((integrable_const (1 : ℝ)).add hY16).mono' (hY_sm.pow 4).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide : Even 4) _)]
    dsimp only [Pi.add_apply]
    have h8 : Y ω ^ 8 ≤ (1 + Y ω ^ 16) / 2 := by nlinarith [sq_nonneg (Y ω ^ 8 - 1)]
    have h4 : Y ω ^ 4 ≤ (1 + Y ω ^ 8) / 2 := by nlinarith [sq_nonneg (Y ω ^ 4 - 1)]
    have h16 : 0 ≤ Y ω ^ 16 := Even.pow_nonneg (by decide : Even 16) _
    linarith only [h8, h4, h16]
  obtain ⟨hNG4, _, _, _, hZG_int, hZGY_int, _⟩ :=
    pieceB_num_moments hW hWc μ S₀ ht hK0 hGk_pred hGk_bdd hGk_gt
  obtain ⟨hNH4, _, _, _, hZH_int, hZHY_int, _⟩ :=
    pieceB_num_moments hW hWc μ S₀ ht hK0 hH_pred hH_bdd hH_gt
  have hZ_diff_sm : StronglyMeasurable (fun ω ↦ Z Gk ω - Z H ω) :=
    ((hR_bm.stronglyAdapted_stochasticExp hGk_pred T).mono (ℱ.le T)).sub
      ((hR_bm.stronglyAdapted_stochasticExp hH_pred T).mono (ℱ.le T))
  have hGk_loc :=
    locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hGk_pred hK0 hGk_bdd hGk_gt
  have hH_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hH_pred hK0 hH_bdd hH_gt
  have hZ_diff4 : Integrable (fun ω ↦ (Z Gk ω - Z H ω) ^ 4) R := by
    obtain ⟨hGk_lp4, _⟩ :=
      integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hGk_loc hGk_bdd (p := 4) (by norm_num)
    obtain ⟨hH_lp4, _⟩ :=
      integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hH_loc hH_bdd (p := 4) (by norm_num)
    have hGk4 : Integrable (fun ω ↦ Z Gk ω ^ 4) R := by
      have h := hGk_lp4.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by norm_num)] at h
      exact h.congr (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (hR_bm.stochasticExp_nonneg Gk T ω)]; norm_cast)
    have hH4 : Integrable (fun ω ↦ Z H ω ^ 4) R := by
      have h := hH_lp4.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by norm_num)] at h
      exact h.congr (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (hR_bm.stochasticExp_nonneg H T ω)]; norm_cast)
    refine ((hGk4.add hH4).const_mul 8).mono' (hZ_diff_sm.pow 4).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide : Even 4) _), Pi.add_apply]
    have h1 : (Z Gk ω - Z H ω) ^ 2 ≤ 2 * (Z Gk ω ^ 2 + Z H ω ^ 2) := by
      nlinarith [sq_nonneg (Z Gk ω + Z H ω)]
    have h2 : ((Z Gk ω - Z H ω) ^ 2) ^ 2 ≤ (2 * (Z Gk ω ^ 2 + Z H ω ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h3 : (Z Gk ω ^ 2 + Z H ω ^ 2) ^ 2 ≤ 2 * (Z Gk ω ^ 4 + Z H ω ^ 4) := by
      nlinarith [sq_nonneg (Z Gk ω ^ 2 - Z H ω ^ 2)]
    nlinarith [show ((Z Gk ω - Z H ω) ^ 2) ^ 2 = (Z Gk ω - Z H ω) ^ 4 by ring]
  have hZ_diff2_lp : MemLp (fun ω ↦ (Z Gk ω - Z H ω) ^ 2) 2 R :=
    (memLp_two_iff_integrable_sq (hZ_diff_sm.pow 2).aestronglyMeasurable).mpr
      (hZ_diff4.congr (.of_forall fun ω ↦ by
        change (Z Gk ω - Z H ω) ^ 4 = ((Z Gk ω - Z H ω) ^ 2) ^ 2; ring))
  have hY2_lp : MemLp (fun ω ↦ Y ω ^ 2) 2 R :=
    (memLp_two_iff_integrable_sq (hY_sm.pow 2).aestronglyMeasurable).mpr
      (hY4.congr (.of_forall fun ω ↦ by change Y ω ^ 4 = (Y ω ^ 2) ^ 2; ring))
  have hZY_diff2_int : Integrable (fun ω ↦ ((Z Gk ω - Z H ω) * Y ω) ^ 2) R := by
    refine ((hZ_diff4.add hY4).const_mul (1 / 2 : ℝ)).mono'
      ((hZ_diff_sm.mul hY_sm).pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg ((Z Gk ω - Z H ω) ^ 2 - Y ω ^ 2),
      show ((Z Gk ω - Z H ω) * Y ω) ^ 2 = (Z Gk ω - Z H ω) ^ 2 * Y ω ^ 2 by ring]
  have hN_diff_lp : MemLp (fun ω ↦ N Gk ω - N H ω) 2 R := by
    have hsm : StronglyMeasurable (fun ω ↦ N Gk ω - N H ω) :=
      ((stronglyMeasurable_condExp (μ := R) (m := ℱ t) (f := fun ω ↦ Z Gk ω * Y ω)).sub
        (stronglyMeasurable_condExp (μ := R) (m := ℱ t) (f := fun ω ↦ Z H ω * Y ω))).mono
        (ℱ.le t)
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    refine ((hNG4.add hNH4).add (integrable_const (2 : ℝ))).mono'
      (hsm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply, Pi.add_apply]
    nlinarith [sq_nonneg (N Gk ω + N H ω),
      sq_nonneg (N Gk ω ^ 2 - 1), sq_nonneg (N H ω ^ 2 - 1)]
  have hN_diff_sq_le :
      ∫ ω, (N Gk ω - N H ω) ^ 2 ∂R ≤
        Real.sqrt ((∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R) := by
    have hsub_ae : (fun ω ↦ N Gk ω - N H ω) =ᵐ[R]
        R[fun ω ↦ (Z Gk ω - Z H ω) * Y ω | ℱ t] := by
      have h := condExp_sub hZGY_int hZHY_int (ℱ t)
      have hfun : (fun ω ↦ (Z Gk ω - Z H ω) * Y ω) =
          fun ω ↦ Z Gk ω * Y ω - Z H ω * Y ω := funext fun _ ↦ by ring
      rw [hfun]
      filter_upwards [h] with ω hω
      exact hω.symm
    have h2_norm : Integrable (fun ω ↦ ‖(Z Gk ω - Z H ω) * Y ω‖ ^ (2 : ℝ)) R :=
      hZY_diff2_int.congr (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
    have hcontr := integral_norm_condExp_rpow_le (m := ℱ t) (μ := R)
      (f := fun ω ↦ (Z Gk ω - Z H ω) * Y ω) (p := 2) one_le_two h2_norm
    have heq_l : ∫ ω, (N Gk ω - N H ω) ^ 2 ∂R =
        ∫ ω, ‖R[fun ω' ↦ (Z Gk ω' - Z H ω') * Y ω' | ℱ t] ω‖ ^ (2 : ℝ) ∂R :=
      integral_congr_ae (hsub_ae.mono fun ω hω ↦ by
        dsimp only at hω ⊢
        rw [hω, Real.norm_eq_abs, Real.rpow_two, sq_abs])
    have heq_r : ∫ ω, ‖(Z Gk ω - Z H ω) * Y ω‖ ^ (2 : ℝ) ∂R =
        ∫ ω, |(Z Gk ω - Z H ω) ^ 2| * |Y ω ^ 2| ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (sq_nonneg _)]
        ring)
    have hcs := integral_abs_mul_le_sqrt hZ_diff2_lp hY2_lp
    have hpow4_l : ∫ ω, ((Z Gk ω - Z H ω) ^ 2) ^ 2 ∂R = ∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by ring)
    have hpow4_r : ∫ ω, (Y ω ^ 2) ^ 2 ∂R = ∫ ω, Y ω ^ 4 ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by ring)
    calc ∫ ω, (N Gk ω - N H ω) ^ 2 ∂R
        = ∫ ω, ‖R[fun ω' ↦ (Z Gk ω' - Z H ω') * Y ω' | ℱ t] ω‖ ^ (2 : ℝ) ∂R := heq_l
      _ ≤ ∫ ω, ‖(Z Gk ω - Z H ω) * Y ω‖ ^ (2 : ℝ) ∂R := hcontr
      _ = ∫ ω, |(Z Gk ω - Z H ω) ^ 2| * |Y ω ^ 2| ∂R := heq_r
      _ ≤ Real.sqrt ((∫ ω, ((Z Gk ω - Z H ω) ^ 2) ^ 2 ∂R) * ∫ ω, (Y ω ^ 2) ^ 2 ∂R) := hcs
      _ = Real.sqrt ((∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R) := by
          rw [hpow4_l, hpow4_r]
  have hD_diff_lp : MemLp (fun ω ↦ D H ω - D Gk ω) 2 R := by
    have hsm : StronglyMeasurable (fun ω ↦ D H ω - D Gk ω) :=
      ((stronglyMeasurable_condExp (μ := R) (m := ℱ t) (f := Z H)).sub
        (stronglyMeasurable_condExp (μ := R) (m := ℱ t) (f := Z Gk))).mono (ℱ.le t)
    have hDH_lp2 : MemLp (Z H) 2 R := by
      have h := (integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hH_loc hH_bdd
        (p := 2) (by norm_num)).1
      rwa [ENNReal.ofReal_ofNat] at h
    have hDG_lp2 : MemLp (Z Gk) 2 R := by
      have h := (integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hGk_loc hGk_bdd
        (p := 2) (by norm_num)).1
      rwa [ENNReal.ofReal_ofNat] at h
    have hDH_sq_int : Integrable (fun ω ↦ D H ω ^ 2) R :=
      (hDH_lp2.condExp one_le_two).integrable_sq
    have hDG_sq_int : Integrable (fun ω ↦ D Gk ω ^ 2) R :=
      (hDG_lp2.condExp one_le_two).integrable_sq
    refine (memLp_two_iff_integrable_sq hsm.aestronglyMeasurable).mpr ?_
    refine ((hDH_sq_int.add hDG_sq_int).const_mul 2).mono'
      (hsm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (D H ω + D Gk ω)]
  have hD_diff_sq_le :
      ∫ ω, (D H ω - D Gk ω) ^ 2 ∂R ≤ Real.sqrt (∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) := by
    have hsub_ae : (fun ω ↦ D H ω - D Gk ω) =ᵐ[R] R[fun ω ↦ Z H ω - Z Gk ω | ℱ t] :=
      (condExp_sub hZH_int hZG_int (ℱ t)).symm
    have hZ_diff2_int : Integrable (fun ω ↦ (Z Gk ω - Z H ω) ^ 2) R :=
      ((hZ_diff4.add (integrable_const (1 : ℝ))).const_mul (1 / 2 : ℝ)).mono'
        ((hZ_diff_sm.pow 2).aestronglyMeasurable) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
          nlinarith [sq_nonneg ((Z Gk ω - Z H ω) ^ 2 - 1),
            show ((Z Gk ω - Z H ω) ^ 2) ^ 2 = (Z Gk ω - Z H ω) ^ 4 by ring])
    have h2_norm : Integrable (fun ω ↦ ‖Z H ω - Z Gk ω‖ ^ (2 : ℝ)) R :=
      hZ_diff2_int.congr (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_sub_comm, Real.rpow_two, sq_abs])
    have hcontr := integral_norm_condExp_rpow_le (m := ℱ t) (μ := R)
      (f := fun ω ↦ Z H ω - Z Gk ω) (p := 2) one_le_two h2_norm
    have heq_l : ∫ ω, (D H ω - D Gk ω) ^ 2 ∂R =
        ∫ ω, ‖R[fun ω' ↦ Z H ω' - Z Gk ω' | ℱ t] ω‖ ^ (2 : ℝ) ∂R :=
      integral_congr_ae (hsub_ae.mono fun ω hω ↦ by
        dsimp only at hω ⊢
        rw [hω, Real.norm_eq_abs, Real.rpow_two, sq_abs])
    have heq_r : ∫ ω, ‖Z H ω - Z Gk ω‖ ^ (2 : ℝ) ∂R =
        ∫ ω, |(Z Gk ω - Z H ω) ^ 2| * |(1 : ℝ)| ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [Real.norm_eq_abs, abs_sub_comm, abs_one, mul_one,
          abs_of_nonneg (sq_nonneg (Z Gk ω - Z H ω)), Real.rpow_two, sq_abs])
    have hcs := integral_abs_mul_le_sqrt hZ_diff2_lp (memLp_const (1 : ℝ))
    have hpow4_l : ∫ ω, ((Z Gk ω - Z H ω) ^ 2) ^ 2 ∂R = ∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by ring)
    have hpow1_r : ∫ ω, (1 : ℝ) ^ 2 ∂R = 1 := by simp
    calc ∫ ω, (D H ω - D Gk ω) ^ 2 ∂R
        = ∫ ω, ‖R[fun ω' ↦ Z H ω' - Z Gk ω' | ℱ t] ω‖ ^ (2 : ℝ) ∂R := heq_l
      _ ≤ ∫ ω, ‖Z H ω - Z Gk ω‖ ^ (2 : ℝ) ∂R := hcontr
      _ = ∫ ω, |(Z Gk ω - Z H ω) ^ 2| * |(1 : ℝ)| ∂R := heq_r
      _ ≤ Real.sqrt ((∫ ω, ((Z Gk ω - Z H ω) ^ 2) ^ 2 ∂R) * ∫ ω, (1 : ℝ) ^ 2 ∂R) := hcs
      _ = Real.sqrt (∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) := by rw [hpow4_l, hpow1_r, mul_one]
  exact ⟨hN_diff_lp, hN_diff_sq_le, hD_diff_lp, hD_diff_sq_le⟩

private lemma pieceB_diff_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {t T : ℝ≥0} (ht : t ≤ T)
    {K : ℝ} (hK0 : 0 ≤ K) (Gk H : ℝ≥0 → Ω → ℝ)
    (hGk_pred : IsStronglyPredictable ℱ Gk) (hGk_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |Gk s ω| ≤ K)
    (hGk_gt : ∀ s > T, ∀ ω, Gk s ω = 0)
    (hH_pred : IsStronglyPredictable ℱ H) (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K)
    (hH_gt : ∀ s > T, ∀ ω, H s ω = 0) :
    let R := refMeasure hW μ S₀ T
    let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
    let Y : Ω → ℝ := fun ω ↦ ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W t ω
    let Z : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun U ↦ hR_bm.stochasticExp U T
    let N : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun U ↦ R[fun ω ↦ Z U ω * Y ω | ℱ t]
    let D : (ℝ≥0 → Ω → ℝ) → Ω → ℝ := fun U ↦ R[Z U | ℱ t]
    let C_A : ℝ := 4 * (Real.exp (28 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 8 ∂R) +
      1 / 4 + (1 / 4 : ℝ) * Real.exp (36 * K ^ 2 * (T : ℝ))
    let C_B : ℝ := (1 / 4 : ℝ) * (Real.exp (120 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 16 ∂R) +
      (1 / 2 : ℝ) * Real.exp (36 * K ^ 2 * (T : ℝ))
    ‖(∫ ω, N Gk ω ^ 2 * (D Gk ω)⁻¹ ∂R) - ∫ ω, N H ω ^ 2 * (D H ω)⁻¹ ∂R‖ ≤
      Real.sqrt (Real.sqrt ((∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R) * C_A) +
        Real.sqrt (Real.sqrt (∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) * C_B) := by
  intro R hR_bm Y Z N D C_A C_B
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  obtain ⟨hNG4, _, hNG4_le, _, _, _, hfg_G⟩ :=
    pieceB_num_moments hW hWc μ S₀ ht hK0 hGk_pred hGk_bdd hGk_gt
  obtain ⟨hNH4, hNH8, hNH4_le, hNH8_le, _, _, hfg_H⟩ :=
    pieceB_num_moments hW hWc μ S₀ ht hK0 hH_pred hH_bdd hH_gt
  obtain ⟨hDG_pos, hDGi8, hDGi8_le⟩ :=
    condExp_stochasticExp_pos_and_inv_pow_eight_le hW hWc μ S₀ t hGk_pred hK0 hGk_bdd hGk_gt
  obtain ⟨hDH_pos, hDHi8, hDHi8_le⟩ :=
    condExp_stochasticExp_pos_and_inv_pow_eight_le hW hWc μ S₀ t hH_pred hK0 hH_bdd hH_gt
  obtain ⟨hN_diff_lp, hN_diff_sq_le, hD_diff_lp, hD_diff_sq_le⟩ :=
    pieceB_diff_num_den hW hWc μ S₀ ht hK0 Gk H hGk_pred hGk_bdd hGk_gt hH_pred hH_bdd hH_gt
  let A_k : Ω → ℝ := fun ω ↦ (N Gk ω + N H ω) * (D Gk ω)⁻¹
  let B_k : Ω → ℝ := fun ω ↦ N H ω ^ 2 * (D H ω)⁻¹ * (D Gk ω)⁻¹
  have hA_sm : StronglyMeasurable A_k :=
    (((stronglyMeasurable_condExp (μ := R) (m := ℱ t) (f := fun ω ↦ Z Gk ω * Y ω)).add
      (stronglyMeasurable_condExp (μ := R) (m := ℱ t) (f := fun ω ↦ Z H ω * Y ω))).mul
      (stronglyMeasurable_condExp (μ := R) (m := ℱ t)
        (f := Z Gk)).measurable.inv.stronglyMeasurable).mono (ℱ.le t)
  have hB_sm : StronglyMeasurable B_k :=
    ((((stronglyMeasurable_condExp (μ := R) (m := ℱ t) (f := fun ω ↦ Z H ω * Y ω)).pow 2).mul
      (stronglyMeasurable_condExp (μ := R) (m := ℱ t)
        (f := Z H)).measurable.inv.stronglyMeasurable).mul
      (stronglyMeasurable_condExp (μ := R) (m := ℱ t)
        (f := Z Gk)).measurable.inv.stronglyMeasurable).mono (ℱ.le t)
  have hA_pt (ω : Ω) :
      A_k ω ^ 2 ≤ 4 * N Gk ω ^ 4 + 4 * N H ω ^ 4 + 1 / 4 + (1 / 4 : ℝ) * (D Gk ω)⁻¹ ^ 8 := by
    have h1 : (N Gk ω + N H ω) ^ 2 ≤ 2 * (N Gk ω ^ 2 + N H ω ^ 2) := by
      nlinarith [sq_nonneg (N Gk ω - N H ω)]
    have h2 : ((N Gk ω + N H ω) ^ 2) ^ 2 ≤ (2 * (N Gk ω ^ 2 + N H ω ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h3 : (N Gk ω ^ 2 + N H ω ^ 2) ^ 2 ≤ 2 * (N Gk ω ^ 4 + N H ω ^ 4) := by
      nlinarith [sq_nonneg (N Gk ω ^ 2 - N H ω ^ 2)]
    have h4 : (N Gk ω + N H ω) ^ 4 ≤ 8 * N Gk ω ^ 4 + 8 * N H ω ^ 4 := by
      nlinarith [show ((N Gk ω + N H ω) ^ 2) ^ 2 = (N Gk ω + N H ω) ^ 4 by ring]
    have h5 : A_k ω ^ 2 ≤ (1 / 2 : ℝ) * ((N Gk ω + N H ω) ^ 4 + (D Gk ω)⁻¹ ^ 4) := by
      dsimp only [A_k]; rw [mul_pow]
      nlinarith [sq_nonneg ((N Gk ω + N H ω) ^ 2 - (D Gk ω)⁻¹ ^ 2),
        show ((N Gk ω + N H ω) ^ 2) ^ 2 = (N Gk ω + N H ω) ^ 4 by ring,
        show (((D Gk ω)⁻¹) ^ 2) ^ 2 = (D Gk ω)⁻¹ ^ 4 by ring]
    have h6 : (D Gk ω)⁻¹ ^ 4 ≤ (1 / 2 : ℝ) * (1 + (D Gk ω)⁻¹ ^ 8) := by
      nlinarith [sq_nonneg ((D Gk ω)⁻¹ ^ 4 - 1),
        show ((D Gk ω)⁻¹ ^ 4) ^ 2 = (D Gk ω)⁻¹ ^ 8 by ring]
    linarith only [h4, h5, h6]
  have hB_pt (ω : Ω) :
      B_k ω ^ 2 ≤ (1 / 2 : ℝ) * N H ω ^ 8 + (1 / 4 : ℝ) * (D H ω)⁻¹ ^ 8 +
        (1 / 4 : ℝ) * (D Gk ω)⁻¹ ^ 8 := by
    have h1 : B_k ω ^ 2 ≤ (1 / 2 : ℝ) * (N H ω ^ 8 + ((D H ω)⁻¹ ^ 4 * (D Gk ω)⁻¹ ^ 4)) := by
      dsimp only [B_k]
      have hsq : B_k ω ^ 2 = N H ω ^ 4 * ((D H ω)⁻¹ ^ 2 * (D Gk ω)⁻¹ ^ 2) := by ring
      rw [hsq]
      nlinarith [sq_nonneg (N H ω ^ 4 - (D H ω)⁻¹ ^ 2 * (D Gk ω)⁻¹ ^ 2),
        show (N H ω ^ 4) ^ 2 = N H ω ^ 8 by ring,
        show ((D H ω)⁻¹ ^ 2 * (D Gk ω)⁻¹ ^ 2) ^ 2 = (D H ω)⁻¹ ^ 4 * (D Gk ω)⁻¹ ^ 4 by ring]
    have h2 : (D H ω)⁻¹ ^ 4 * (D Gk ω)⁻¹ ^ 4 ≤
        (1 / 2 : ℝ) * ((D H ω)⁻¹ ^ 8 + (D Gk ω)⁻¹ ^ 8) := by
      nlinarith [sq_nonneg ((D H ω)⁻¹ ^ 4 - (D Gk ω)⁻¹ ^ 4),
        show ((D H ω)⁻¹ ^ 4) ^ 2 = (D H ω)⁻¹ ^ 8 by ring,
        show ((D Gk ω)⁻¹ ^ 4) ^ 2 = (D Gk ω)⁻¹ ^ 8 by ring]
    linarith only [h1, h2]
  have hA_dom_int : Integrable (fun ω ↦
      4 * N Gk ω ^ 4 + 4 * N H ω ^ 4 + 1 / 4 + (1 / 4 : ℝ) * (D Gk ω)⁻¹ ^ 8) R :=
    (((hNG4.const_mul 4).add (hNH4.const_mul 4)).add (integrable_const _)).add
      (hDGi8.const_mul _)
  have hB_dom_int : Integrable (fun ω ↦
      (1 / 2 : ℝ) * N H ω ^ 8 + (1 / 4 : ℝ) * (D H ω)⁻¹ ^ 8 +
        (1 / 4 : ℝ) * (D Gk ω)⁻¹ ^ 8) R :=
    ((hNH8.const_mul _).add (hDHi8.const_mul _)).add (hDGi8.const_mul _)
  have hA_lp : MemLp A_k 2 R :=
    (memLp_two_iff_integrable_sq hA_sm.aestronglyMeasurable).mpr
      (hA_dom_int.mono' (hA_sm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hA_pt ω))
  have hB_lp : MemLp B_k 2 R :=
    (memLp_two_iff_integrable_sq hB_sm.aestronglyMeasurable).mpr
      (hB_dom_int.mono' (hB_sm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hB_pt ω))
  have hA_sq_le : ∫ ω, A_k ω ^ 2 ∂R ≤ C_A := by
    have h_int_eq :
        ∫ ω, 4 * N Gk ω ^ 4 + 4 * N H ω ^ 4 + 1 / 4 + (1 / 4 : ℝ) * (D Gk ω)⁻¹ ^ 8 ∂R =
          4 * (∫ ω, N Gk ω ^ 4 ∂R) + 4 * (∫ ω, N H ω ^ 4 ∂R) + 1 / 4 +
            (1 / 4 : ℝ) * (∫ ω, (D Gk ω)⁻¹ ^ 8 ∂R) := by
      have i1 : Integrable (fun ω ↦ 4 * N Gk ω ^ 4) R := hNG4.const_mul 4
      have i2 : Integrable (fun ω ↦ 4 * N H ω ^ 4) R := hNH4.const_mul 4
      have i3 : Integrable (fun _ : Ω ↦ (1 / 4 : ℝ)) R := integrable_const _
      have i4 : Integrable (fun ω ↦ (1 / 4 : ℝ) * (D Gk ω)⁻¹ ^ 8) R := hDGi8.const_mul (1 / 4 : ℝ)
      exact (((integral_add ((i1.add i2).add i3) i4).trans
        (congrArg (· + _) (integral_add (i1.add i2) i3))).trans
        (congrArg (fun x ↦ x + _ + _) (integral_add i1 i2))).trans (by
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul])
    have h_mono : ∫ ω, A_k ω ^ 2 ∂R ≤
        4 * (∫ ω, N Gk ω ^ 4 ∂R) + 4 * (∫ ω, N H ω ^ 4 ∂R) + 1 / 4 +
          (1 / 4 : ℝ) * (∫ ω, (D Gk ω)⁻¹ ^ 8 ∂R) :=
      (integral_mono hA_lp.integrable_sq hA_dom_int hA_pt).trans_eq h_int_eq
    have h_bd : 4 * (∫ ω, N Gk ω ^ 4 ∂R) + 4 * (∫ ω, N H ω ^ 4 ∂R) + 1 / 4 +
          (1 / 4 : ℝ) * (∫ ω, (D Gk ω)⁻¹ ^ 8 ∂R) ≤ C_A := by
      dsimp only [C_A]
      have h1 : ∫ ω, N Gk ω ^ 4 ∂R ≤
          (1 / 2 : ℝ) * (Real.exp (28 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 8 ∂R) := hNG4_le
      have h2 : ∫ ω, N H ω ^ 4 ∂R ≤
          (1 / 2 : ℝ) * (Real.exp (28 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 8 ∂R) := hNH4_le
      have h3 : ∫ ω, (D Gk ω)⁻¹ ^ 8 ∂R ≤ Real.exp (36 * K ^ 2 * (T : ℝ)) := hDGi8_le
      linarith only [h1, h2, h3]
    exact h_mono.trans h_bd
  have hB_sq_le : ∫ ω, B_k ω ^ 2 ∂R ≤ C_B := by
    have h_int_eq :
        ∫ ω, (1 / 2 : ℝ) * N H ω ^ 8 + (1 / 4 : ℝ) * (D H ω)⁻¹ ^ 8 +
            (1 / 4 : ℝ) * (D Gk ω)⁻¹ ^ 8 ∂R =
          (1 / 2 : ℝ) * (∫ ω, N H ω ^ 8 ∂R) + (1 / 4 : ℝ) * (∫ ω, (D H ω)⁻¹ ^ 8 ∂R) +
            (1 / 4 : ℝ) * (∫ ω, (D Gk ω)⁻¹ ^ 8 ∂R) := by
      have i1 : Integrable (fun ω ↦ (1 / 2 : ℝ) * N H ω ^ 8) R := hNH8.const_mul (1 / 2 : ℝ)
      have i2 : Integrable (fun ω ↦ (1 / 4 : ℝ) * (D H ω)⁻¹ ^ 8) R := hDHi8.const_mul (1 / 4 : ℝ)
      have i3 : Integrable (fun ω ↦ (1 / 4 : ℝ) * (D Gk ω)⁻¹ ^ 8) R := hDGi8.const_mul (1 / 4 : ℝ)
      exact ((integral_add (i1.add i2) i3).trans
        (congrArg (· + _) (integral_add i1 i2))).trans (by
          simp only [integral_const_mul])
    have h_mono : ∫ ω, B_k ω ^ 2 ∂R ≤
        (1 / 2 : ℝ) * (∫ ω, N H ω ^ 8 ∂R) + (1 / 4 : ℝ) * (∫ ω, (D H ω)⁻¹ ^ 8 ∂R) +
          (1 / 4 : ℝ) * (∫ ω, (D Gk ω)⁻¹ ^ 8 ∂R) :=
      (integral_mono hB_lp.integrable_sq hB_dom_int hB_pt).trans_eq h_int_eq
    have h_bd : (1 / 2 : ℝ) * (∫ ω, N H ω ^ 8 ∂R) + (1 / 4 : ℝ) * (∫ ω, (D H ω)⁻¹ ^ 8 ∂R) +
          (1 / 4 : ℝ) * (∫ ω, (D Gk ω)⁻¹ ^ 8 ∂R) ≤ C_B := by
      dsimp only [C_B]
      have h1 : ∫ ω, N H ω ^ 8 ∂R ≤
          (1 / 2 : ℝ) * (Real.exp (120 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 16 ∂R) := hNH8_le
      have h2 : ∫ ω, (D H ω)⁻¹ ^ 8 ∂R ≤ Real.exp (36 * K ^ 2 * (T : ℝ)) := hDHi8_le
      have h3 : ∫ ω, (D Gk ω)⁻¹ ^ 8 ∂R ≤ Real.exp (36 * K ^ 2 * (T : ℝ)) := hDGi8_le
      linarith only [h1, h2, h3]
    exact h_mono.trans h_bd
  have hdiff_ae : ∀ᵐ ω ∂R,
      |N Gk ω ^ 2 * (D Gk ω)⁻¹ - N H ω ^ 2 * (D H ω)⁻¹| ≤
        |N Gk ω - N H ω| * |A_k ω| + |D H ω - D Gk ω| * |B_k ω| := by
    filter_upwards [hDG_pos, hDH_pos] with ω hDGω hDHω
    have halg : N Gk ω ^ 2 * (D Gk ω)⁻¹ - N H ω ^ 2 * (D H ω)⁻¹ =
        (N Gk ω - N H ω) * A_k ω + (D H ω - D Gk ω) * B_k ω := by
      have h1 : D Gk ω ≠ 0 := hDGω.ne'
      have h2 : D H ω ≠ 0 := hDHω.ne'
      dsimp only [A_k, B_k]
      field_simp [h1, h2]
      ring
    rw [halg]
    exact (abs_add_le _ _).trans (by simp only [abs_mul, le_rfl])
  have hprod1 := integral_abs_mul_le_sqrt hN_diff_lp hA_lp
  have hprod2 := integral_abs_mul_le_sqrt hD_diff_lp hB_lp
  have h1_int : Integrable (fun ω ↦ |N Gk ω - N H ω| * |A_k ω|) R :=
    (hN_diff_lp.abs).integrable_mul (hA_lp.abs)
  have h2_int : Integrable (fun ω ↦ |D H ω - D Gk ω| * |B_k ω|) R :=
    (hD_diff_lp.abs).integrable_mul (hB_lp.abs)
  calc ‖(∫ ω, N Gk ω ^ 2 * (D Gk ω)⁻¹ ∂R) - ∫ ω, N H ω ^ 2 * (D H ω)⁻¹ ∂R‖
      = |∫ ω, (N Gk ω ^ 2 * (D Gk ω)⁻¹ - N H ω ^ 2 * (D H ω)⁻¹) ∂R| := by
        rw [Real.norm_eq_abs, integral_sub hfg_G hfg_H]
    _ ≤ ∫ ω, |N Gk ω ^ 2 * (D Gk ω)⁻¹ - N H ω ^ 2 * (D H ω)⁻¹| ∂R :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, |N Gk ω - N H ω| * |A_k ω| + |D H ω - D Gk ω| * |B_k ω| ∂R :=
        integral_mono_ae (hfg_G.sub hfg_H).abs (h1_int.add h2_int) hdiff_ae
    _ = (∫ ω, |N Gk ω - N H ω| * |A_k ω| ∂R) +
          ∫ ω, |D H ω - D Gk ω| * |B_k ω| ∂R :=
        integral_add h1_int h2_int
    _ ≤ Real.sqrt ((∫ ω, (N Gk ω - N H ω) ^ 2 ∂R) * ∫ ω, A_k ω ^ 2 ∂R) +
          Real.sqrt ((∫ ω, (D H ω - D Gk ω) ^ 2 ∂R) * ∫ ω, B_k ω ^ 2 ∂R) :=
        add_le_add hprod1 hprod2
    _ ≤ Real.sqrt (Real.sqrt ((∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R) * C_A) +
          Real.sqrt (Real.sqrt (∫ ω, (Z Gk ω - Z H ω) ^ 4 ∂R) * C_B) := by
        gcongr

private lemma tendsto_pieceB_pointwise {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {t T : ℝ≥0} (ht : t ≤ T)
    {K : ℝ} (hK0 : 0 ≤ K) {G : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hG_pred : ∀ k, IsStronglyPredictable ℱ (G k))
    (hG_bdd : ∀ k, ∀ s ∈ Ioc 0 T, ∀ ω, |G k s ω| ≤ K)
    (hG_gt : ∀ k, ∀ s > T, ∀ ω, G k s ω = 0)
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K)
    (hH_gt : ∀ s > T, ∀ ω, H s ω = 0)
    (hZ_ae : ∀ᵐ ω ∂(refMeasure hW μ S₀ T), Tendsto (fun k ↦
      (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp (G k) T ω)
      atTop (𝓝 ((isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp H T ω))) :
    Tendsto (fun k ↦
      ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T (G k))[
        fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2
        ∂(simpleDualMeasure hW hWc μ S₀ T (G k)))
      atTop
      (𝓝 (∫ ω, ((simpleDualMeasure hW hWc μ S₀ T H)[
        fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2
        ∂(simpleDualMeasure hW hWc μ S₀ T H))) := by
  let R := refMeasure hW μ S₀ T
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  let B := ouCenteredPrice μ S₀ W
  let Y : Ω → ℝ := fun ω ↦ B T ω - B t ω
  let Z (U : ℝ≥0 → Ω → ℝ) : Ω → ℝ := hR_bm.stochasticExp U T
  let N (U : ℝ≥0 → Ω → ℝ) : Ω → ℝ := R[fun ω ↦ Z U ω * Y ω | ℱ t]
  let D (U : ℝ≥0 → Ω → ℝ) : Ω → ℝ := R[Z U | ℱ t]
  have hQ_rw_G (k : ℕ) :
      ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T (G k))[Y | ℱ t] ω) ^ 2
        ∂(simpleDualMeasure hW hWc μ S₀ T (G k)) =
      ∫ ω, N (G k) ω ^ 2 * (D (G k) ω)⁻¹ ∂R :=
    integral_sq_condExp_sub_eq_refMeasure hW hWc μ S₀ ht (hG_pred k) hK0 (hG_bdd k) (hG_gt k)
  have hQ_rw_H :
      ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T H)[Y | ℱ t] ω) ^ 2
        ∂(simpleDualMeasure hW hWc μ S₀ T H) =
      ∫ ω, N H ω ^ 2 * (D H ω)⁻¹ ∂R :=
    integral_sq_condExp_sub_eq_refMeasure hW hWc μ S₀ ht hH_pred hK0 hH_bdd hH_gt
  change Tendsto (fun k ↦ ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T (G k))[Y | ℱ t] ω) ^ 2
      ∂(simpleDualMeasure hW hWc μ S₀ T (G k))) atTop
    (𝓝 (∫ ω, ((simpleDualMeasure hW hWc μ S₀ T H)[Y | ℱ t] ω) ^ 2
      ∂(simpleDualMeasure hW hWc μ S₀ T H)))
  simp_rw [hQ_rw_G, hQ_rw_H]
  have hZ4_lim := tendsto_integral_pow_four_stochasticExp_sub hW hWc μ S₀ hK0 hG_pred hG_bdd hG_gt
    hH_pred hH_bdd hH_gt hZ_ae
  let C_A : ℝ :=
    4 * (Real.exp (28 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 8 ∂R) +
      1 / 4 + (1 / 4 : ℝ) * Real.exp (36 * K ^ 2 * (T : ℝ))
  let C_B : ℝ :=
    (1 / 4 : ℝ) * (Real.exp (120 * K ^ 2 * (T : ℝ)) + ∫ ω, Y ω ^ 16 ∂R) +
      (1 / 2 : ℝ) * Real.exp (36 * K ^ 2 * (T : ℝ))
  let ε : ℕ → ℝ := fun k ↦
    Real.sqrt (Real.sqrt ((∫ ω, (Z (G k) ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R) * C_A) +
      Real.sqrt (Real.sqrt (∫ ω, (Z (G k) ω - Z H ω) ^ 4 ∂R) * C_B)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have hN_err : Tendsto (fun k ↦ Real.sqrt (Real.sqrt
        ((∫ ω, (Z (G k) ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R) * C_A)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ (∫ ω, (Z (G k) ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R)
          atTop (𝓝 0) := by
        simpa only [zero_mul] using hZ4_lim.mul_const (∫ ω, Y ω ^ 4 ∂R)
      have h2 : Tendsto (fun k ↦ Real.sqrt
          ((∫ ω, (Z (G k) ω - Z H ω) ^ 4 ∂R) * ∫ ω, Y ω ^ 4 ∂R) * C_A) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
          ((Continuous.tendsto Real.continuous_sqrt 0).comp h1).mul_const C_A
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Continuous.tendsto Real.continuous_sqrt 0).comp h2
    have hD_err : Tendsto (fun k ↦ Real.sqrt
        (Real.sqrt (∫ ω, (Z (G k) ω - Z H ω) ^ 4 ∂R) * C_B)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ Real.sqrt (∫ ω, (Z (G k) ω - Z H ω) ^ 4 ∂R) * C_B)
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
          ((Continuous.tendsto Real.continuous_sqrt 0).comp hZ4_lim).mul_const C_B
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Continuous.tendsto Real.continuous_sqrt 0).comp h1
    simpa only [add_zero] using hN_err.add hD_err
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun k ↦ ?_) hε_lim
  exact pieceB_diff_le hW hWc μ S₀ ht hK0 (G k) H (hG_pred k) (hG_bdd k) (hG_gt k)
    hH_pred hH_bdd hH_gt

private lemma tendsto_pieceB_of_ae_tendsto {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0} {K : ℝ} (hK0 : 0 ≤ K)
    {G : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hG_pred : ∀ k, IsStronglyPredictable ℱ (G k))
    (hG_bdd : ∀ k, ∀ s ∈ Ioc 0 T, ∀ ω, |G k s ω| ≤ K)
    (hG_gt : ∀ k, ∀ s > T, ∀ ω, G k s ω = 0)
    (hH_pred : IsStronglyPredictable ℱ H)
    (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K)
    (hH_gt : ∀ s > T, ∀ ω, H s ω = 0)
    (hZ_ae : ∀ᵐ ω ∂(refMeasure hW μ S₀ T), Tendsto (fun k ↦
      (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp (G k) T ω)
      atTop (𝓝 ((isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp H T ω))) :
    let B := ouCenteredPrice μ S₀ W
    Tendsto (fun k ↦ ∫ t in Ioc 0 T, ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T (G k))[
        fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(simpleDualMeasure hW hWc μ S₀ T (G k))
        ∂nnvolume)
      atTop
      (𝓝 (∫ t in Ioc 0 T, ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T H)[
        fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(simpleDualMeasure hW hWc μ S₀ T H)
        ∂nnvolume)) := by
  let R := refMeasure hW μ S₀ T
  let B := ouCenteredPrice μ S₀ W
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hsup2 := integrable_pathSupSq_pow_refMeasure hW hWc μ S₀ T 2
  have hB_adp :=
    stronglyAdapted_ouCenteredPrice μ S₀ (fun s ↦ (hW.adapted s).stronglyMeasurable) hWc
  have hsup_aem : AEMeasurable (pathSupSq B T) R :=
    aemeasurable_pathSupSq (fun t ↦ ((hB_adp t).mono (ℱ.le t)).aemeasurable) T
      (.of_forall fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω))
  have hsup_lp : MemLp (pathSupSq B T) 2 R :=
    (memLp_two_iff_integrable_sq hsup_aem.aestronglyMeasurable).mpr hsup2
  let M_B : ℝ := 4 * Real.sqrt (Real.exp (K ^ 2 * (T : ℝ)) * ∫ ω, pathSupSq B T ω ^ 2 ∂R)
  let F : ℕ → ℝ≥0 → ℝ := fun k t ↦ ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T (G k))[
      fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(simpleDualMeasure hW hWc μ S₀ T (G k))
  let G_lim : ℝ≥0 → ℝ := fun t ↦ ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T H)[
      fun ω' ↦ B T ω' - B t ω' | ℱ t] ω) ^ 2 ∂(simpleDualMeasure hW hWc μ S₀ T H)
  have hF_meas (k : ℕ) : AEStronglyMeasurable (F k) (nnvolume.restrict (Ioc 0 T)) := by
    have hGk_loc :=
      locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ (hG_pred k) hK0 (hG_bdd k) (hG_gt k)
    obtain ⟨_, hQR, _, _, _, _, _⟩ :=
      isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hGk_loc (hG_bdd k)
    obtain ⟨_, _, hkl⟩ :=
      llr_simpleDualMeasure_bounded_ae_eq hW hWc μ S₀ T (hG_pred k) hK0 (hG_bdd k) (hG_gt k)
    exact (integrableOn_integral_sq_condExp_sub hW hWc μ S₀ T hQR hkl).aestronglyMeasurable
  have hF_bound (k : ℕ) : ∀ᵐ t ∂(nnvolume.restrict (Ioc 0 T)), ‖F k t‖ ≤ M_B := by
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    let Q := simpleDualMeasure hW hWc μ S₀ T (G k)
    let Z := hR_bm.stochasticExp (G k) T
    have hGk_loc :=
      locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ (hG_pred k) hK0 (hG_bdd k) (hG_gt k)
    obtain ⟨_, hQR, _, _, _, _, _⟩ :=
      isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hGk_loc (hG_bdd k)
    obtain ⟨_, _, hkl⟩ :=
      llr_simpleDualMeasure_bounded_ae_eq hW hWc μ S₀ T (hG_pred k) hK0 (hG_bdd k) (hG_gt k)
    have hBT_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl le_rfl
    have hBt_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl ht.2
    have hY_lp : MemLp (fun ω ↦ B T ω - B t ω) 2 Q := hBT_lp.sub hBt_lp
    have hY_sq : Integrable (fun ω ↦ (B T ω - B t ω) ^ 2) Q := hY_lp.integrable_sq
    have hY_norm2 : Integrable (fun ω ↦ ‖B T ω - B t ω‖ ^ (2 : ℝ)) Q :=
      hY_sq.congr (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
    have hcontr := integral_norm_condExp_rpow_le (m := ℱ t) (μ := Q)
      (f := fun ω ↦ B T ω - B t ω) (p := 2) one_le_two hY_norm2
    have hsup_Q := integrable_pathSupSq_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl
    have hQ_le_sup : ∫ ω, (B T ω - B t ω) ^ 2 ∂Q ≤ 4 * ∫ ω, pathSupSq B T ω ∂Q := by
      have h1 := integral_mono hY_sq (hsup_Q.const_mul 4) fun ω ↦ by
        have hB_cont := continuous_ouCenteredPrice μ S₀ (hWc ω)
        have := sq_le_pathSupSq (le_refl T) hB_cont
        have := sq_le_pathSupSq ht.2 hB_cont
        nlinarith [sq_nonneg (B T ω + B t ω)]
      rwa [integral_const_mul] at h1
    have hsup_Q_eq : ∫ ω, pathSupSq B T ω ∂Q = ∫ ω, Z ω * pathSupSq B T ω ∂R := by
      have hQ_eq : Q = R.withDensity (fun ω ↦ ENNReal.ofReal (Z ω)) := by
        dsimp only [Q, R, Z]; rw [simpleDualMeasure_def, girsanovMeasure_def]
      have hZ_sm := (hR_bm.stronglyAdapted_stochasticExp (hG_pred k) T).mono (ℱ.le T)
      rw [hQ_eq]
      exact TauCeti.Probability.integral_withDensity_ofReal hZ_sm.aemeasurable
        (.of_forall fun ω ↦ hR_bm.stochasticExp_nonneg (G k) T ω) (pathSupSq B T)
    obtain ⟨hZ_lp2, hZ_int2⟩ :=
      integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hGk_loc (hG_bdd k) (p := 2)
        (by norm_num)
    have hZ_lp2' : MemLp Z 2 R := by
      simpa only [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using hZ_lp2
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hZ_lp2' hsup_lp
    have hZ2_eq : ∫ ω, Z ω ^ 2 ∂R = ∫ ω, Z ω ^ (2 : ℝ) ∂R :=
      integral_congr_ae (.of_forall fun ω ↦ by dsimp only; norm_cast)
    have h1 : (∫ ω, pathSupSq B T ω ∂Q) ^ 2 ≤
        Real.exp (K ^ 2 * (T : ℝ)) * ∫ ω, pathSupSq B T ω ^ 2 ∂R := by
      rw [hsup_Q_eq]
      have h21 : (2 : ℝ) * (2 - 1) / 2 * K ^ 2 * (T : ℝ) = K ^ 2 * (T : ℝ) := by ring
      rw [h21] at hZ_int2
      have hsup2_nn : 0 ≤ ∫ ω, pathSupSq B T ω ^ 2 ∂R := integral_nonneg fun _ ↦ sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_right (hZ2_eq ▸ hZ_int2) hsup2_nn)
    have hsup_Q_nn : 0 ≤ ∫ ω, pathSupSq B T ω ∂Q :=
      integral_nonneg fun ω ↦ pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
    have hsqrt_le : ∫ ω, pathSupSq B T ω ∂Q ≤
        Real.sqrt (Real.exp (K ^ 2 * (T : ℝ)) * ∫ ω, pathSupSq B T ω ^ 2 ∂R) :=
      (Real.sqrt_sq hsup_Q_nn).symm.trans_le (Real.sqrt_le_sqrt h1)
    have hFk_nn : 0 ≤ F k t := integral_nonneg fun _ ↦ sq_nonneg _
    have hFk_eq : F k t = ∫ ω, ‖Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω‖ ^ (2 : ℝ) ∂Q :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
    have hY_eq : ∫ ω, ‖B T ω - B t ω‖ ^ (2 : ℝ) ∂Q = ∫ ω, (B T ω - B t ω) ^ 2 ∂Q :=
      integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
    have hF_le : F k t ≤ M_B := by
      calc F k t
          = ∫ ω, ‖Q[fun ω' ↦ B T ω' - B t ω' | ℱ t] ω‖ ^ (2 : ℝ) ∂Q := hFk_eq
        _ ≤ ∫ ω, ‖B T ω - B t ω‖ ^ (2 : ℝ) ∂Q := hcontr
        _ = ∫ ω, (B T ω - B t ω) ^ 2 ∂Q := hY_eq
        _ ≤ 4 * ∫ ω, pathSupSq B T ω ∂Q := hQ_le_sup
        _ ≤ M_B := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg hFk_nn]
    exact hF_le
  have hM_B_int : Integrable (fun _ : ℝ≥0 ↦ M_B) (nnvolume.restrict (Ioc 0 T)) := by
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact integrable_const M_B
  have hlim_ae : ∀ᵐ t ∂(nnvolume.restrict (Ioc 0 T)), Tendsto (fun k ↦ F k t) atTop (𝓝 (G_lim t)) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      tendsto_pieceB_pointwise hW hWc μ S₀ ht.2 hK0 hG_pred hG_bdd hG_gt hH_pred hH_bdd hH_gt hZ_ae
  exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M_B)
    hF_meas hM_B_int hF_bound hlim_ae

end SimpleDualDensityHelpers

/-! ### Main Simple-Measure Density Results (`Lemma 2.1`) -/

section Lemma1Density

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- For any uniformly bounded strongly predictable dual drift `H` on `(0, T]` vanishing strictly
after `T`, there exists a sequence `G : ℕ → ℝ≥0 → Ω → ℝ` of simple bounded adapted drifts
(`IsSimpleDualRate ℱ T`) whose induced `simpleDualMeasure`s converge in `dualObjective` to that
of `H`. -/
theorem exists_seq_isSimpleDualRate_tendsto_dualObjective_of_bdd {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (δ Φ₀ μ S₀ : ℝ) (T : ℝ≥0)
    {H : ℝ≥0 → Ω → ℝ} (hH_pred : IsStronglyPredictable ℱ H) {K : ℝ} (hK0 : 0 ≤ K)
    (hH_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |H s ω| ≤ K) (hH_gt : ∀ s > T, ∀ ω, H s ω = 0) :
    ∃ G : ℕ → ℝ≥0 → Ω → ℝ, (∀ k, IsSimpleDualRate ℱ T (G k)) ∧
      Tendsto (fun k ↦ dualObjective δ Φ₀ μ S₀ hW T (simpleDualMeasure hW hWc μ S₀ T (G k)))
        atTop (𝓝 (dualObjective δ Φ₀ μ S₀ hW T (simpleDualMeasure hW hWc μ S₀ T H))) := by
  let R := refMeasure hW μ S₀ T
  let Bhat := ouRefBrownian μ S₀ W T
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ Bhat t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  let H₀ : ℝ≥0 → Ω → ℝ := fun s ω ↦ (if s ≤ T then H s ω else 0) - (if s ≤ 0 then H s ω else 0)
  have hH₀_pred : IsStronglyPredictable ℱ H₀ :=
    (isStronglyPredictable_ite_le_const T hH_pred).sub
      (isStronglyPredictable_ite_le_const 0 hH_pred)
  have hH₀_bdd : ∀ s ω, |H₀ s ω| ≤ K := fun s ω ↦ by
    dsimp only [H₀]
    rcases eq_or_lt_of_le (zero_le (a := s)) with rfl | hs0
    · simp only [zero_le, ↓reduceIte, sub_self, abs_zero]; exact hK0
    · rw [ite_eq_right (not_le_of_gt hs0), sub_zero]
      by_cases hsT : s ≤ T
      · rw [ite_eq_left hsT]; exact hH_bdd s ⟨hs0, hsT⟩ ω
      · rw [ite_eq_right hsT, abs_zero]; exact hK0
  obtain ⟨n, τ, a, hτ0, hτ, ha, ha_bdd, herr⟩ :=
    exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := R) hH₀_pred hK0 hH₀_bdd
  let τ' (m j : ℕ) : ℝ≥0 := min (τ m j) T
  let a' (m j : ℕ) (ω : Ω) : ℝ := if τ m j ≤ T then a m j ω else 0
  let Hm (m : ℕ) : ℝ≥0 → Ω → ℝ := simpleHolding (τ' m) (n m) (a' m)
  have hτ'0 (m : ℕ) : τ' m 0 = 0 := by dsimp [τ']; rw [hτ0 m, min_eq_left (zero_le (a := T))]
  have hτ' (m : ℕ) : MonotoneOn (τ' m) (Set.Iic (n m)) :=
    fun _ hi _ hj hij ↦ min_le_min_right T (hτ m hi hj hij)
  have hτ'n (m : ℕ) : τ' m (n m) ≤ T := min_le_right _ _
  have ha' (m j : ℕ) (hj : j < n m) : StronglyMeasurable[ℱ (τ' m j)] (a' m j) := by
    by_cases hjt : τ m j ≤ T
    · have h1 : τ' m j = τ m j := min_eq_left hjt
      have h2 : a' m j = a m j := by ext ω; dsimp [a']; rw [ite_eq_left hjt]
      rw [h1, h2]; exact ha m j hj
    · have h2 : a' m j = 0 := by ext ω; dsimp [a']; rw [ite_eq_right hjt]
      rw [h2]; exact stronglyMeasurable_zero
  have ha'_bdd (m j : ℕ) (hj : j < n m) (ω : Ω) : |a' m j ω| ≤ K := by
    dsimp only [a']; split_ifs; exacts [ha_bdd m j hj ω, abs_zero.trans_le hK0]
  have ha'R (m j : ℕ) (hj : j < n m) : MemLp (a' m j) 2 R :=
    MemLp.of_bound ((ha' m j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha'_bdd m j hj ω)
  have hHm_simple (m : ℕ) : IsSimpleDualRate ℱ T (Hm m) :=
    (isSimpleDualRate_iff ℱ T (Hm m)).mpr
      ⟨n m, τ' m, a' m, K, hK0, hτ'0 m, hτ' m, hτ'n m, ha' m, ha'_bdd m, rfl⟩
  have hHm_biR (m : ℕ) : BrownianIntegrable ℱ R (Hm m) := (hHm_simple m).brownianIntegrable
  have hH_biR : BrownianIntegrable ℱ R H :=
    brownianIntegrable_of_bdd_Ioc_gt R hH_pred hK0 hH_bdd hH_gt
  have hHm_eq (m : ℕ) {u : ℝ≥0} (hu0 : 0 < u) (ω : Ω) :
      Hm m u ω = if u ≤ T then simpleHolding (τ m) (n m) (a m) u ω else 0 := by
    have ha_eq : Hm m u ω = simpleHolding (τ' m) (n m) (a m) u ω := by
      simp only [Hm, simpleHolding_def, τ', a']
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      by_cases hjT : τ m j ≤ T
      · simp [hjT]
      · have hTj := le_of_not_ge hjT
        simp [hjT, min_eq_right hTj, min_eq_right (hTj.trans (hτ m (Finset.mem_range.mp hj).le
          (Nat.succ_le_of_lt (Finset.mem_range.mp hj)) (Nat.le_succ j)))]
    rw [ha_eq, show simpleHolding (τ' m) (n m) (a m) u ω =
      simpleHolding (fun j ↦ min (τ m j) T) (n m) (a m) u ω from rfl, simpleHolding_min_horizon]
    by_cases huT : u ≤ T <;> simp [Set.mem_Ioc, hu0, huT]
  have herr_R : Tendsto (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦ Hm m p.1 p.2 - H p.1 p.2) 2
      ((timeMeasure T).prod R)) atTop (𝓝 0) := by
    have hnull : ((timeMeasure T).prod R) (({0} : Set ℝ≥0) ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herr T) (fun _ ↦ bot_le)
      fun m ↦ eLpNorm_mono_ae
        (((hHm_biR m).memLp_timeMeasure T).sub (hH_biR.memLp_timeMeasure T)).aestronglyMeasurable
        (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun p hp ↦ ?_)
    have hp0 : 0 < p.1 := pos_iff_ne_zero.mpr fun h0 ↦ hp ⟨h0, trivial⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hHm_eq m hp0 p.2]
    by_cases hpT : p.1 ≤ T
    · have hH_eq : H₀ p.1 p.2 = H p.1 p.2 := by
        dsimp only [H₀]; rw [ite_eq_left hpT, ite_eq_right (not_le_of_gt hp0), sub_zero]
      rw [ite_eq_left hpT, hH_eq]
    · rw [ite_eq_right hpT, hH_gt p.1 (lt_of_not_ge hpT) p.2, sub_self, abs_zero]
      exact abs_nonneg _
  have hG_meas : TendstoInMeasure R (fun m ↦ simpleGains (τ' m) (n m) (a' m) Bhat T) atTop
      (hR_bm.itoIntegral H T) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      ((hR_bm.isBrownianItoIntegral_itoIntegral hcR hH_biR).tendsto_simpleGains
        T n τ' a' hτ' ha' ha'R herr_R)
  have hQ_meas : TendstoInMeasure R (fun m ω ↦ itoQuadVar (Hm m) T ω) atTop
      (fun ω ↦ itoQuadVar H T ω) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun m ↦ (hHm_biR m).memLp_timeMeasure T) (hH_biR.memLp_timeMeasure T) herr_R
  obtain ⟨φ₁, hφ₁, hG_ae⟩ := hG_meas.exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hQ_ae⟩ := (hQ_meas.comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
  let ψ (k : ℕ) : ℕ := φ₁ (φ₂ k)
  let G (k : ℕ) : ℝ≥0 → Ω → ℝ := Hm (ψ k)
  have hloc_m (m : ℕ) :
      hR_bm.localItoIntegral (Hm m) T =ᵐ[R] simpleGains (τ' m) (n m) (a' m) Bhat T :=
    ((hR_bm.localItoIntegral_eq_itoIntegral_indist hcR (hHm_biR m)).ae_eq_eval T).trans
      ((hR_bm.itoIntegral_simpleHolding_indist hcR (hτ' m) (ha' m) (ha'R m)).ae_eq_eval T)
  have hZ_ae : ∀ᵐ ω ∂R, Tendsto (fun k ↦ hR_bm.stochasticExp (G k) T ω) atTop
      (𝓝 (hR_bm.stochasticExp H T ω)) := by
    filter_upwards [ae_all_iff.mpr hloc_m, hG_ae, hQ_ae,
      (hR_bm.localItoIntegral_eq_itoIntegral_indist hcR hH_biR).ae_eq_eval T]
      with ω hmω hGω hQω hHω
    rw [hR_bm.stochasticExp_apply, hHω]
    have heq_fn : (fun k ↦ hR_bm.stochasticExp (G k) T ω) =
        fun k ↦ Real.exp (simpleGains (τ' (ψ k)) (n (ψ k)) (a' (ψ k)) Bhat T ω -
          (1 / 2 : ℝ) * itoQuadVar (G k) T ω) := funext fun k ↦ by
      rw [hR_bm.stochasticExp_apply, hmω (ψ k)]
    rw [heq_fn]
    exact (Real.continuous_exp.tendsto _).comp
      ((hGω.comp hφ₂.tendsto_atTop).sub (tendsto_const_nhds.mul hQω))
  have hG_pred (k : ℕ) : IsStronglyPredictable ℱ (G k) := (hHm_simple (ψ k)).isStronglyPredictable
  have hG_bdd (k : ℕ) (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) : |G k s ω| ≤ K := by
    dsimp only [G, Hm]
    by_cases hex : ∃ j < n (ψ k), s ∈ Ioc (τ' (ψ k) j) (τ' (ψ k) (j + 1))
    · obtain ⟨j, hj, hsj⟩ := hex
      rw [simpleHolding_of_mem_Ioc (hτ' (ψ k)) hj hsj ω]
      exact ha'_bdd (ψ k) j hj ω
    · push Not at hex
      have hsum0 : simpleHolding (τ' (ψ k)) (n (ψ k)) (a' (ψ k)) s ω = 0 := by
        rw [simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
      simpa [hsum0] using hK0
  have hG_gt (k : ℕ) (s : ℝ≥0) (hs : T < s) (ω : Ω) : G k s ω = 0 :=
    (hHm_simple (ψ k)).eq_zero_of_gt hs ω
  have hA := tendsto_dualEntropyPart_of_ae_tendsto hW hWc (Φ₀ := Φ₀) hK0 hG_pred hG_bdd hG_gt
    hH_pred hH_bdd hH_gt hZ_ae
  have hB := tendsto_pieceB_of_ae_tendsto hW hWc μ S₀ hK0 hG_pred hG_bdd hG_gt
    hH_pred hH_bdd hH_gt hZ_ae
  refine ⟨G, fun k ↦ hHm_simple (ψ k), ?_⟩
  simp_rw [dualObjective_apply]
  exact hA.add (tendsto_const_nhds.mul hB)

/-- Every `ε`-neighborhood above `optimalCertaintyEquivalent δ Φ₀ μ S₀ T` contains a simple
bounded adapted dual measure `simpleDualMeasure hW hWc μ S₀ T η` with `IsSimpleDualRate ℱ T η`
(`0 < δ`). -/
theorem exists_isSimpleDualRate_dualObjective_lt {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ≥0 → Ω → ℝ, IsSimpleDualRate ℱ T η ∧
      dualObjective δ Φ₀ μ S₀ hW T (simpleDualMeasure hW hWc μ S₀ T η) <
        optimalCertaintyEquivalent δ Φ₀ μ S₀ T + ε := by
  let C₀ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  have htend := tendsto_dualObjective_truncatedDual hW hWc hδ Φ₀ μ S₀ T
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (half_pos hε)
  let K : ℝ := max K₀ 1
  have hK_ge : K₀ ≤ K := le_max_left K₀ 1
  have hK0 : 0 ≤ K := zero_le_one.trans (le_max_right K₀ 1)
  have hdist := hK₀ K hK_ge
  rw [Real.dist_eq] at hdist
  have hQK_lt : dualObjective δ Φ₀ μ S₀ hW T
      (simpleDualMeasure hW hWc μ S₀ T (truncatedDualRefDrift δ Φ₀ μ S₀ W T K)) < C₀ + ε / 2 :=
    by linarith [(abs_lt.mp hdist).2]
  have hGK_pred := isStronglyPredictable_truncatedDualRefDrift hW hWc hδ Φ₀ μ S₀ T K
  have hGK_bdd (s : ℝ≥0) (_ : s ∈ Ioc 0 T) (ω : Ω) :
      |truncatedDualRefDrift δ Φ₀ μ S₀ W T K s ω| ≤ K :=
    (abs_truncatedDualRefDrift_le hK0 s ω).1
  have hGK_gt (s : ℝ≥0) (hs : T < s) (ω : Ω) :
      truncatedDualRefDrift δ Φ₀ μ S₀ W T K s ω = 0 :=
    truncatedDualRefDrift_eq_zero_of_gt hK0 hs ω
  obtain ⟨G, hG_simple, hG_tend⟩ := exists_seq_isSimpleDualRate_tendsto_dualObjective_of_bdd
    hW hWc δ Φ₀ μ S₀ T hGK_pred hK0 hGK_bdd hGK_gt
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hG_tend).2 (C₀ + ε) (by linarith)).exists
  exact ⟨G k, hG_simple k, hk⟩

/-- There exists a minimizing sequence `η : ℕ → ℝ≥0 → Ω → ℝ` of `IsSimpleDualRate ℱ T` drifts
whose induced `simpleDualMeasure`s converge in `dualObjective` to `optimalCertaintyEquivalent`
(`0 < δ`). -/
theorem exists_seq_isSimpleDualRate_tendsto_dualObjective {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {δ : ℝ} (hδ : 0 < δ)
    (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    ∃ η : ℕ → ℝ≥0 → Ω → ℝ, (∀ k, IsSimpleDualRate ℱ T (η k)) ∧
      Tendsto (fun k ↦ dualObjective δ Φ₀ μ S₀ hW T (simpleDualMeasure hW hWc μ S₀ T (η k)))
        atTop (𝓝 (optimalCertaintyEquivalent δ Φ₀ μ S₀ T)) := by
  choose η hη_simple hη_lt using fun k : ℕ ↦
    exists_isSimpleDualRate_dualObjective_lt hW hWc hδ Φ₀ μ S₀ T
      (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨η, hη_simple, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun k ↦ ?_) hzero
  have hlb := optimalCertaintyEquivalent_le_dualObjective hW hWc hδ Φ₀ μ S₀ T
    (isDualAdmissibleMeasure_simpleDualMeasure hW hWc μ S₀ T (hη_simple k))
  have hub := hη_lt k
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hlb)]
  linarith

/-- Infimum of `dualObjective` over all `simpleDualMeasure`s induced by `IsSimpleDualRate ℱ T`
drifts equals `optimalCertaintyEquivalent` (`0 < δ`). -/
theorem sInf_dualObjective_simpleDualMeasure_eq_optimalCertaintyEquivalent
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    sInf (dualObjective δ Φ₀ μ S₀ hW T ''
        {Q | ∃ η : ℝ≥0 → Ω → ℝ, IsSimpleDualRate ℱ T η ∧
          Q = simpleDualMeasure hW hWc μ S₀ T η}) =
      optimalCertaintyEquivalent δ Φ₀ μ S₀ T := by
  let S_simple : Set ℝ := dualObjective δ Φ₀ μ S₀ hW T ''
    {Q | ∃ η : ℝ≥0 → Ω → ℝ, IsSimpleDualRate ℱ T η ∧ Q = simpleDualMeasure hW hWc μ S₀ T η}
  let C₀ := optimalCertaintyEquivalent δ Φ₀ μ S₀ T
  have hne : S_simple.Nonempty :=
    ⟨_, ⟨simpleDualMeasure hW hWc μ S₀ T 0, ⟨0, isSimpleDualRate_zero ℱ T, rfl⟩, rfl⟩⟩
  have hbdd : BddBelow S_simple := ⟨C₀, by
    rintro y ⟨Q, ⟨η, hη, hQ⟩, hy⟩
    rw [← hy, hQ]
    exact optimalCertaintyEquivalent_le_dualObjective hW hWc hδ Φ₀ μ S₀ T
      (isDualAdmissibleMeasure_simpleDualMeasure hW hWc μ S₀ T hη)⟩
  have hle : C₀ ≤ sInf S_simple := le_csInf hne fun y ⟨Q, ⟨η, hη, hQ⟩, hy⟩ ↦ by
    rw [← hy, hQ]
    exact optimalCertaintyEquivalent_le_dualObjective hW hWc hδ Φ₀ μ S₀ T
      (isDualAdmissibleMeasure_simpleDualMeasure hW hWc μ S₀ T hη)
  have hge : sInf S_simple ≤ C₀ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨η, hη, hlt⟩ := exists_isSimpleDualRate_dualObjective_lt hW hWc hδ Φ₀ μ S₀ T hε
    have hmem : dualObjective δ Φ₀ μ S₀ hW T (simpleDualMeasure hW hWc μ S₀ T η) ∈ S_simple :=
      ⟨simpleDualMeasure hW hWc μ S₀ T η, ⟨η, hη, rfl⟩, rfl⟩
    exact (csInf_le hbdd hmem).trans hlt.le
  exact le_antisymm hge hle

/-- **Lemma 2.1 (`\label{lem1}`, first statement)**: the dual infimum in `\eqref{duality}` over
`IsDualAdmissibleMeasure` coincides with the infimum over `simpleDualMeasure`s induced by bounded
adapted simple drifts `IsSimpleDualRate ℱ T` (`0 < δ`). -/
theorem sInf_dualObjective_simpleDualMeasure_eq_sInf_dualAdmissible
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω)
    {δ : ℝ} (hδ : 0 < δ) (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    sInf (dualObjective δ Φ₀ μ S₀ hW T ''
        {Q | ∃ η : ℝ≥0 → Ω → ℝ, IsSimpleDualRate ℱ T η ∧
          Q = simpleDualMeasure hW hWc μ S₀ T η}) =
      sInf (dualObjective δ Φ₀ μ S₀ hW T '' {Q | IsDualAdmissibleMeasure hW μ S₀ T Q}) :=
  (sInf_dualObjective_simpleDualMeasure_eq_optimalCertaintyEquivalent hW hWc hδ Φ₀ μ S₀ T).trans
    (sInf_dualObjective_eq_optimalCertaintyEquivalent hW hWc hδ Φ₀ μ S₀ T).symm

end Lemma1Density

end Papers.arxiv_2509_25472

end
