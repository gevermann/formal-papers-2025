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

public import Papers.arxiv_2509_25472.TruncatedDualConvergence

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Function.ConditionalExpectation.WithDensity
import TauCeti.Probability.Density

/-!
# Uniform Exponential and Conditional-Expectation Moments for Bounded Simple Dual Drifts

Proves uniform inverse-moment, conditional-expectation Bayes' change-of-measure, and $L^p$
convergence estimates for bounded strongly predictable dual drifts under the reference Wiener
measure $\hat{\mathbb{P}}$ (`refMeasure`), supporting Lemma 2.1 (`\label{lem1}`) of
`arxiv.tex` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2509.25472».integrable_pathSupSq_pow_refMeasure`: polynomial moments of
  `pathSupSq` under `refMeasure`.
* `Papers.«arxiv-2509.25472».tendsto_integral_pow_four_stochasticExp_sub`: $L^4(\hat{\mathbb{P}})$
  convergence of bounded stochastic exponentials from $\hat{\mathbb{P}}$-a.e. convergence.
* `Papers.«arxiv-2509.25472».tendsto_dualEntropyPart_of_ae_tendsto`: convergence of the
  log-likelihood and terminal-wealth part of `dualObjective`.
* `Papers.«arxiv-2509.25472».integral_sq_condExp_sub_eq_refMeasure`: Bayes' formula rewriting of
  `∫ (Q[B_T - B_t | ℱ_t])^2 dQ` under `refMeasure`.
* `Papers.«arxiv-2509.25472».condExp_stochasticExp_pos_and_inv_pow_eight_le`: uniform $L^8$
  bound on `((refMeasure)[Z | ℱ_t])⁻¹` for uniformly bounded predictable drifts.
* `Papers.«arxiv-2509.25472».integrable_ouCenteredPrice_sub_pow_sixteen`: 16th moment of
  `B_T - B_t` under `refMeasure`.

## Source correspondence

* Section 2, Lemma 2.1 (`\label{lem1}`), lines 342–349 and 370–371 of
  `arxiv.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_25472

section SimpleDualMomentBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma add_pow_eight_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 8 ≤ 128 * (x ^ 8 + y ^ 8) := by
  have s1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  have s2 : ((x + y) ^ 2) ^ 2 ≤ (2 * (x ^ 2 + y ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) s1 2
  have s3 : (x ^ 2 + y ^ 2) ^ 2 ≤ 2 * (x ^ 4 + y ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
  have s4 : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
    nlinarith [show ((x + y) ^ 2) ^ 2 = (x + y) ^ 4 by ring]
  have s5 : ((x + y) ^ 4) ^ 2 ≤ (8 * (x ^ 4 + y ^ 4)) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (add_nonneg hx hy) 4) s4 2
  have s6 : (x ^ 4 + y ^ 4) ^ 2 ≤ 2 * (x ^ 8 + y ^ 8) := by nlinarith [sq_nonneg (x ^ 4 - y ^ 4)]
  nlinarith [show ((x + y) ^ 4) ^ 2 = (x + y) ^ 8 by ring]

private lemma sq_mul_log_le_one_add_pow_four {z : ℝ} (hz : 0 < z) :
    (z * Real.log z) ^ 2 ≤ 1 + z ^ 4 := by
  by_cases hz1 : 1 ≤ z
  · have hlog_nn : 0 ≤ Real.log z := Real.log_nonneg hz1
    have hlog_le : Real.log z ≤ z := (Real.log_le_sub_one_of_pos hz).trans (by linarith)
    have hprod : 0 ≤ z * Real.log z := mul_nonneg hz.le hlog_nn
    have hprod_le : z * Real.log z ≤ z ^ 2 :=
      (mul_le_mul_of_nonneg_left hlog_le hz.le).trans_eq (sq z).symm
    have hsq : (z * Real.log z) ^ 2 ≤ (z ^ 2) ^ 2 := pow_le_pow_left₀ hprod hprod_le 2
    nlinarith [show (z ^ 2) ^ 2 = z ^ 4 by ring]
  · have hle1 : z ≤ 1 := le_of_not_ge hz1
    have hinv_ge : 1 ≤ z⁻¹ := by rw [← one_div, one_le_div hz]; exact hle1
    have hlog_nn : 0 ≤ Real.log z⁻¹ := Real.log_nonneg hinv_ge
    have hlog_le : Real.log z⁻¹ ≤ z⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    have hprod_nn : 0 ≤ z * Real.log z⁻¹ := mul_nonneg hz.le hlog_nn
    have hprod_le : z * Real.log z⁻¹ ≤ 1 := by
      calc z * Real.log z⁻¹ ≤ z * (z⁻¹ - 1) := mul_le_mul_of_nonneg_left hlog_le hz.le
        _ = 1 - z := by field_simp [hz.ne']
        _ ≤ 1 := by linarith
    have heq : (z * Real.log z) ^ 2 = (z * Real.log z⁻¹) ^ 2 := by
      rw [Real.log_inv]; ring
    have hsq : (z * Real.log z⁻¹) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hprod_nn hprod_le 2
    rw [heq]
    nlinarith [pow_nonneg hz.le 4]

/-- Polynomial moments of `(pathSupSq (ouCenteredPrice μ S₀ W) T) ^ m` are finite under
`refMeasure hW μ S₀ T`. -/
theorem integrable_pathSupSq_pow_refMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) (T : ℝ≥0) (m : ℕ) :
    Integrable (fun ω ↦ (pathSupSq (ouCenteredPrice μ S₀ W) T ω) ^ m) (refMeasure hW μ S₀ T) := by
  let B := ouCenteredPrice μ S₀ W
  let R := refMeasure hW μ S₀ T
  obtain ⟨ε, hε, hexp⟩ := (exists_integrable_exp_mul_sup_sq_ouStockPrice hW hWc μ S₀ T).1
  have hB_adp :=
    stronglyAdapted_ouCenteredPrice μ S₀ (fun s ↦ (hW.adapted s).stronglyMeasurable) hWc
  have hsup_aem : AEMeasurable (pathSupSq B T) R :=
    aemeasurable_pathSupSq (fun t ↦ ((hB_adp t).mono (ℱ.le t)).aemeasurable) T
      (.of_forall fun ω ↦ continuous_ouCenteredPrice μ S₀ (hWc ω))
  have haesm : AEStronglyMeasurable (fun ω ↦ (pathSupSq B T ω) ^ m) R :=
    (hsup_aem.pow_const m).aestronglyMeasurable
  let C : ℝ := (m.factorial : ℝ) / ε ^ m
  refine (hexp.const_mul C).mono' haesm (.of_forall fun ω ↦ ?_)
  have hM_nn : 0 ≤ pathSupSq B T ω := pathSupSq_nonneg T (continuous_ouCenteredPrice μ S₀ (hWc ω))
  have hpow := Real.pow_div_factorial_le_exp (ε * pathSupSq B T ω) (mul_nonneg hε.le hM_nn) m
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow_pos : 0 < ε ^ m := pow_pos hε m
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hM_nn m)]
  calc (pathSupSq B T ω) ^ m
      = ((m.factorial : ℝ) / ε ^ m) * ((ε * pathSupSq B T ω) ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]; field_simp [hfac_pos.ne', hpow_pos.ne']
    _ ≤ C * Real.exp (ε * pathSupSq B T ω) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

private lemma integrable_W0_pow_four_refMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (Φ₀ μ S₀ : ℝ) (T : ℝ≥0) :
    Integrable (fun ω ↦ (Φ₀ * ouCenteredPrice μ S₀ W T ω -
      ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω) ^ 4) (refMeasure hW μ S₀ T) := by
  let B := ouCenteredPrice μ S₀ W
  let R := refMeasure hW μ S₀ T
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  let W₀ : Ω → ℝ := fun ω ↦ Φ₀ * B T ω - ouLogDensityPathwise μ S₀ B T ω
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hBT_sm : StronglyMeasurable (B T) :=
    (stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc T).mono (ℱ.le T)
  have hX_sm : StronglyMeasurable (ouLogDensityPathwise μ S₀ B T) :=
    ((measurable_ouLogDensityPathwise μ S₀ hW hWc T).mono (ℱ.le T) le_rfl).stronglyMeasurable
  have hW₀_sm : StronglyMeasurable W₀ := (hBT_sm.const_mul Φ₀).sub hX_sm
  obtain ⟨B₁, B₂, hB₁, hB₂, hX_bnd⟩ := exists_quad_bound_ouLogDensityPathwise μ S₀ B T
  let C₁ : ℝ := |Φ₀| ^ 2 / 2 + B₁
  let C₂ : ℝ := 1 + B₂
  have hW₀_bnd (ω : Ω) : |W₀ ω| ≤ C₁ + C₂ * pathSupSq B T ω := by
    have hB_cont := continuous_ouCenteredPrice μ S₀ (hWc ω)
    have hBT_sq : (B T ω) ^ 2 ≤ pathSupSq B T ω := sq_le_pathSupSq le_rfl hB_cont
    have hlin : |Φ₀ * B T ω| ≤ |Φ₀| ^ 2 / 2 + pathSupSq B T ω := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|Φ₀| - |B T ω|), sq_abs Φ₀, sq_abs (B T ω)]
    have hX := hX_bnd hB_cont
    dsimp only [W₀, C₁, C₂]
    exact (abs_sub _ _).trans (by linarith)
  have hsup4 := integrable_pathSupSq_pow_refMeasure hW hWc μ S₀ T 4
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂]; positivity
  refine ((integrable_const (8 * C₁ ^ 4)).add (hsup4.const_mul (8 * C₂ ^ 4))).mono'
    (hW₀_sm.pow 4).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have h4 := pow_le_pow_left₀ (abs_nonneg (W₀ ω)) (hW₀_bnd ω) 4
  have hsq1 : (C₁ + C₂ * pathSupSq B T ω) ^ 2 ≤ 2 * C₁ ^ 2 + 2 * (C₂ * pathSupSq B T ω) ^ 2 := by
    nlinarith [sq_nonneg (C₁ - C₂ * pathSupSq B T ω)]
  have h4_le : (C₁ + C₂ * pathSupSq B T ω) ^ 4 ≤
      8 * C₁ ^ 4 + 8 * C₂ ^ 4 * (pathSupSq B T ω) ^ 4 := by
    have hpow2 : ((C₁ + C₂ * pathSupSq B T ω) ^ 2) ^ 2 ≤
        (2 * C₁ ^ 2 + 2 * (C₂ * pathSupSq B T ω) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hsq1 2
    have hpow3 : (2 * C₁ ^ 2 + 2 * (C₂ * pathSupSq B T ω) ^ 2) ^ 2 ≤
        8 * C₁ ^ 4 + 8 * ((C₂ * pathSupSq B T ω) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (2 * C₁ ^ 2 - 2 * (C₂ * pathSupSq B T ω) ^ 2)]
    nlinarith [show ((C₁ + C₂ * pathSupSq B T ω) ^ 2) ^ 2 =
        (C₁ + C₂ * pathSupSq B T ω) ^ 4 by ring,
      show ((C₂ * pathSupSq B T ω) ^ 2) ^ 2 = C₂ ^ 4 * (pathSupSq B T ω) ^ 4 by ring]
  rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide : Even 4) _)]
  have hW_pow : |W₀ ω| ^ 4 = W₀ ω ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  dsimp only [Pi.add_apply]
  linarith [h4, h4_le, hW_pow]

private lemma inv_stochasticExp_le_ae {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0}
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G) {K : ℝ} (hK0 : 0 ≤ K)
    (hG_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |G s ω| ≤ K) (hG_gt : ∀ s > T, ∀ ω, G s ω = 0) :
    let R := refMeasure hW μ S₀ T
    let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
    (∀ᵐ ω ∂R, (hR_bm.stochasticExp G T ω)⁻¹ ≤
      hR_bm.stochasticExp (-G) T ω * Real.exp (K ^ 2 * (T : ℝ))) ∧
    (∀ {q : ℝ}, 1 ≤ q →
      MemLp (fun ω ↦ (hR_bm.stochasticExp G T ω)⁻¹) (ENNReal.ofReal q) R ∧
      ∫ ω, ((hR_bm.stochasticExp G T ω)⁻¹) ^ q ∂R ≤
        Real.exp ((q * (q + 1) / 2) * K ^ 2 * (T : ℝ))) := by
  let R := refMeasure hW μ S₀ T
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hG_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hG_pred hK0 hG_bdd hG_gt
  have hneg_pred : IsStronglyPredictable ℱ (-G) := hG_pred.neg
  have hneg_bdd (s : ℝ≥0) (hs : s ∈ Ioc 0 T) (ω : Ω) : |(-G) s ω| ≤ K := by
    rw [Pi.neg_apply, Pi.neg_apply, abs_neg]; exact hG_bdd s hs ω
  have hneg_gt (s : ℝ≥0) (hs : T < s) (ω : Ω) : (-G) s ω = 0 := by
    rw [Pi.neg_apply, Pi.neg_apply, hG_gt s hs ω, neg_zero]
  have hneg_loc :=
    locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hneg_pred hK0 hneg_bdd hneg_gt
  have hqv_le (ω : Ω) : itoQuadVar G T ω ≤ K ^ 2 * (T : ℝ) := by
    have hsq_on : IntegrableOn (fun s ↦ (G s ω) ^ 2) (Ioc 0 T) nnvolume :=
      IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top)
        (((hG_pred.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω)))).pow_const 2).aestronglyMeasurable
        (K ^ 2) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hG_bdd s hs ω) 2)
    rw [itoQuadVar_apply]
    calc ∫ s in Ioc 0 T, (G s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 T, K ^ 2 ∂nnvolume :=
          setIntegral_mono_on hsq_on
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s hs ↦ by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG_bdd s hs ω) 2
      _ = K ^ 2 * (T : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]
  have hpow := (hR_bm.stochasticExp_rpow_indist hcR hG_loc (-1 : ℝ)).ae_eq_eval T
  have hle_ae : ∀ᵐ ω ∂R, (hR_bm.stochasticExp G T ω)⁻¹ ≤
      hR_bm.stochasticExp (-G) T ω * Real.exp (K ^ 2 * (T : ℝ)) := by
    filter_upwards [hpow] with ω hω
    have hfun : (fun s ω' ↦ (-1 : ℝ) * G s ω') = -G := by ext s ω'; simp
    rw [Real.rpow_neg_one, hfun, show ((-1 : ℝ) * (-1 - 1) / 2) = 1 by norm_num, one_mul] at hω
    rw [hω]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hqv_le ω))
      (hR_bm.stochasticExp_nonneg (-G) T ω)
  refine ⟨hle_ae, fun {q} hq ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hneg_lp, hneg_int⟩ :=
    integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hneg_loc hneg_bdd hq
  have hZ_sm : StronglyMeasurable (fun ω ↦ (hR_bm.stochasticExp G T ω)⁻¹) :=
    (((hR_bm.stronglyAdapted_stochasticExp hG_pred T).mono (ℱ.le T)).measurable.inv)
      |>.stronglyMeasurable
  have hmono_ae : ∀ᵐ ω ∂R, ‖(hR_bm.stochasticExp G T ω)⁻¹‖ ≤
      ‖hR_bm.stochasticExp (-G) T ω * Real.exp (K ^ 2 * (T : ℝ))‖ := by
    filter_upwards [hle_ae] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hR_bm.stochasticExp_nonneg G T ω)),
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hR_bm.stochasticExp_nonneg (-G) T ω)
        (Real.exp_pos _).le)]
    exact hω
  have hlp_rhs : MemLp (fun ω ↦ hR_bm.stochasticExp (-G) T ω * Real.exp (K ^ 2 * (T : ℝ)))
      (ENNReal.ofReal q) R :=
    (hneg_lp.const_mul (Real.exp (K ^ 2 * (T : ℝ)))).ae_eq (.of_forall fun ω ↦ mul_comm _ _)
  have hlp : MemLp (fun ω ↦ (hR_bm.stochasticExp G T ω)⁻¹) (ENNReal.ofReal q) R :=
    hlp_rhs.mono hZ_sm.aestronglyMeasurable hmono_ae
  have hint_lhs : Integrable (fun ω ↦ ((hR_bm.stochasticExp G T ω)⁻¹) ^ q) R := by
    have hnorm := hlp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at hnorm
    exact hnorm.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hR_bm.stochasticExp_nonneg G T ω))])
  have hint_rhs : Integrable (fun ω ↦
      (hR_bm.stochasticExp (-G) T ω) ^ q * Real.exp (q * K ^ 2 * (T : ℝ))) R := by
    have hnorm := hneg_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at hnorm
    exact (hnorm.congr (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (hR_bm.stochasticExp_nonneg (-G) T ω)])).mul_const _
  have hmono_rpow : (fun ω ↦ ((hR_bm.stochasticExp G T ω)⁻¹) ^ q) ≤ᵐ[R]
      fun ω ↦ (hR_bm.stochasticExp (-G) T ω) ^ q * Real.exp (q * K ^ 2 * (T : ℝ)) := by
    filter_upwards [hle_ae] with ω hω
    calc ((hR_bm.stochasticExp G T ω)⁻¹) ^ q
        ≤ (hR_bm.stochasticExp (-G) T ω * Real.exp (K ^ 2 * (T : ℝ))) ^ q :=
          Real.rpow_le_rpow (inv_nonneg.mpr (hR_bm.stochasticExp_nonneg G T ω)) hω hq0.le
      _ = (hR_bm.stochasticExp (-G) T ω) ^ q * (Real.exp (K ^ 2 * (T : ℝ))) ^ q :=
          Real.mul_rpow (hR_bm.stochasticExp_nonneg (-G) T ω) (Real.exp_pos _).le
      _ = (hR_bm.stochasticExp (-G) T ω) ^ q * Real.exp (q * K ^ 2 * (T : ℝ)) := by
          rw [← Real.exp_mul]; congr 2; ring
  refine ⟨hlp, ?_⟩
  calc ∫ ω, ((hR_bm.stochasticExp G T ω)⁻¹) ^ q ∂R
      ≤ ∫ ω, (hR_bm.stochasticExp (-G) T ω) ^ q * Real.exp (q * K ^ 2 * (T : ℝ)) ∂R :=
        integral_mono_ae hint_lhs hint_rhs hmono_rpow
    _ = (∫ ω, (hR_bm.stochasticExp (-G) T ω) ^ q ∂R) * Real.exp (q * K ^ 2 * (T : ℝ)) :=
        integral_mul_const _ _
    _ ≤ Real.exp (q * (q - 1) / 2 * K ^ 2 * (T : ℝ)) * Real.exp (q * K ^ 2 * (T : ℝ)) :=
        mul_le_mul_of_nonneg_right hneg_int (Real.exp_pos _).le
    _ = Real.exp ((q * (q + 1) / 2) * K ^ 2 * (T : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

private lemma condExp_inv_le_condExp_inv {R : Measure Ω} [IsProbabilityMeasure R]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Z : Ω → ℝ}
    (hZ_pos : ∀ ω, 0 < Z ω) (hZ_int : Integrable Z R) (hZi_int : Integrable (fun ω ↦ (Z ω)⁻¹) R) :
    ∀ᵐ ω ∂R, 0 < R[Z | m] ω ∧ (R[Z | m] ω)⁻¹ ≤ R[fun ω' ↦ (Z ω')⁻¹ | m] ω := by
  let D : Ω → ℝ := R[Z | m]
  let I : Ω → ℝ := R[fun ω' ↦ (Z ω')⁻¹ | m]
  have hI_nn : 0 ≤ᵐ[R] I := condExp_nonneg (.of_forall fun ω ↦ (inv_pos.mpr (hZ_pos ω)).le)
  have hrat (q : ℚ) : ∀ᵐ ω ∂R, 2 * (q : ℝ) ≤ D ω + (q : ℝ) ^ 2 * I ω := by
    have hpt : (fun _ : Ω ↦ (2 * (q : ℝ))) ≤ᵐ[R] fun ω ↦ Z ω + (q : ℝ) ^ 2 * (Z ω)⁻¹ :=
      .of_forall fun ω ↦ by
        have hpos := hZ_pos ω
        have hdiff : 0 ≤ (Z ω - (q : ℝ)) ^ 2 * (Z ω)⁻¹ :=
          mul_nonneg (sq_nonneg _) (inv_pos.mpr hpos).le
        have hpow : (Z ω - (q : ℝ)) ^ 2 * (Z ω)⁻¹ =
            Z ω - 2 * (q : ℝ) + (q : ℝ) ^ 2 * (Z ω)⁻¹ := by
          field_simp [hpos.ne']; ring
        linarith [hpow]
    have hce := condExp_mono (integrable_const (2 * (q : ℝ)))
      (hZ_int.add (hZi_int.const_mul ((q : ℝ) ^ 2))) hpt (m := m)
    have hadd := condExp_add hZ_int (hZi_int.const_mul ((q : ℝ) ^ 2)) (m := m)
    have hsmul := condExp_smul ((q : ℝ) ^ 2) (fun ω ↦ (Z ω)⁻¹) m (μ := R)
    filter_upwards [hce, hadd, hsmul] with ω h1 h2 h3
    rw [condExp_const (μ := R) (m := m) (m₀ := mΩ) hm (2 * (q : ℝ))] at h1
    rw [h2, Pi.add_apply] at h1
    change _ ≤ R[Z | m] ω + R[(q : ℝ) ^ 2 • fun ω ↦ (Z ω)⁻¹ | m] ω at h1
    rw [h3, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  have hD_pos : ∀ᵐ ω ∂R, 0 < D ω := by
    by_contra hnot
    have hD_zero : R {ω | D ω ≤ 0} ≠ 0 := by
      simpa only [ae_iff, not_lt] using hnot
    let S : Set Ω := {ω | D ω ≤ 0}
    have hS_meas : MeasurableSet[m] S :=
      (stronglyMeasurable_condExp (μ := R) (m := m) (f := Z)).measurable measurableSet_Iic
    have hS_pos : 0 < R S := pos_iff_ne_zero.mpr hD_zero
    have hS_int : ∫ ω in S, Z ω ∂R = ∫ ω in S, D ω ∂R := by
      change ∫ ω in S, Z ω ∂R = ∫ ω in S, R[Z | m] ω ∂R
      exact (setIntegral_condExp (m := m) (m₀ := mΩ) (μ := R) hm hZ_int hS_meas).symm
    have hD_le0 : ∫ ω in S, D ω ∂R ≤ 0 := setIntegral_nonpos (hm S hS_meas) fun _ hω ↦ hω
    have hZ_ae0 : (fun ω ↦ Z ω) =ᵐ[R.restrict S] 0 := by
      have hint_S : IntegrableOn Z S R := hZ_int.integrableOn
      have hZ_eq0 : ∫ ω in S, Z ω ∂R = 0 :=
        le_antisymm (hS_int.trans_le hD_le0) (integral_nonneg fun ω ↦ (hZ_pos ω).le)
      exact (integral_eq_zero_iff_of_nonneg (fun ω ↦ (hZ_pos ω).le) hint_S).mp hZ_eq0
    have hfail : ∀ᵐ ω ∂R.restrict S, False := by
      filter_upwards [hZ_ae0] with ω hω
      exact (hZ_pos ω).ne' hω
    rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfail
    exact hS_pos.ne' hfail
  filter_upwards [hD_pos, hI_nn, ae_all_iff.mpr hrat] with ω hDω hIω hqω
  refine ⟨hDω, ?_⟩
  have hprod : 1 ≤ D ω * I ω := by
    by_contra hlt
    push Not at hlt
    by_cases hI0 : I ω = 0
    · obtain ⟨n, hn⟩ := exists_nat_gt (D ω / 2)
      have hq := hqω (n : ℚ)
      rw [hI0, mul_zero, add_zero, Rat.cast_natCast] at hq
      linarith
    · have hIpos : 0 < I ω := lt_of_le_of_ne hIω (Ne.symm hI0)
      let U : Set ℝ := {r : ℝ | D ω + r ^ 2 * I ω < 2 * r}
      have hU_open : IsOpen U :=
        isOpen_lt (continuous_const.add ((continuous_pow 2).mul continuous_const))
          (continuous_const.mul continuous_id)
      have hU_mem : (I ω)⁻¹ ∈ U := by
        dsimp [U]
        rw [inv_pow, inv_mul_eq_div, sq, div_mul_eq_div_div, div_self hIpos.ne', one_div]
        have hmul : D ω < (I ω)⁻¹ := by
          rw [← one_div, lt_div_iff₀ hIpos]
          linarith [mul_comm (D ω) (I ω)]
        linarith
      obtain ⟨q, hqU⟩ := Rat.denseRange_cast.exists_mem_open hU_open ⟨_, hU_mem⟩
      exact absurd (hqω q) (not_le_of_gt hqU)
  exact (inv_le_iff_one_le_mul₀ hDω).mpr (by linarith [mul_comm (D ω) (I ω)])

/-- Convergence in $L^4(\hat{\mathbb{P}})$ of uniformly bounded stochastic exponentials along any
$\hat{\mathbb{P}}$-a.e. convergent sequence. -/
theorem tendsto_integral_pow_four_stochasticExp_sub {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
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
    Tendsto (fun k ↦ ∫ ω,
      ((isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp (G k) T ω -
        (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp H T ω) ^ 4
      ∂(refMeasure hW μ S₀ T)) atTop (𝓝 0) := by
  let R := refMeasure hW μ S₀ T
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hH_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hH_pred hK0 hH_bdd hH_gt
  obtain ⟨hH_lp8, hH_int8⟩ := integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hH_loc hH_bdd
    (p := 8) (by norm_num)
  have hG_int8 (k : ℕ) :
      ∫ ω, (hR_bm.stochasticExp (G k) T ω) ^ (8 : ℝ) ∂R ≤
        Real.exp (8 * (8 - 1) / 2 * K ^ 2 * (T : ℝ)) :=
    (integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR
      (locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ (hG_pred k) hK0 (hG_bdd k) (hG_gt k))
      (hG_bdd k) (p := 8) (by norm_num)).2
  let f : ℕ → Ω → ℝ := fun k ω ↦ (hR_bm.stochasticExp (G k) T ω - hR_bm.stochasticExp H T ω) ^ 4
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) R :=
    ((((hR_bm.stronglyAdapted_stochasticExp (hG_pred k) T).mono (ℱ.le T)).sub
      ((hR_bm.stronglyAdapted_stochasticExp hH_pred T).mono (ℱ.le T))).pow 4).aestronglyMeasurable
  let Bnd : ℝ≥0∞ := ENNReal.ofReal (256 * Real.exp (28 * K ^ 2 * (T : ℝ)))
  have hbound (k : ℕ) : ∫⁻ ω, ‖f k ω‖ₑ ^ (2 : ℝ) ∂R ≤ Bnd := by
    have hGk_lp8 := (integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR
      (locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ (hG_pred k) hK0 (hG_bdd k) (hG_gt k))
      (hG_bdd k) (p := 8) (by norm_num)).1
    have hGk_int : Integrable (fun ω ↦ (hR_bm.stochasticExp (G k) T ω) ^ (8 : ℝ)) R := by
      have h := hGk_lp8.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by norm_num)] at h
      exact h.congr (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hR_bm.stochasticExp_nonneg (G k) T ω)])
    have hH_int : Integrable (fun ω ↦ (hR_bm.stochasticExp H T ω) ^ (8 : ℝ)) R := by
      have h := hH_lp8.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by norm_num)] at h
      exact h.congr (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hR_bm.stochasticExp_nonneg H T ω)])
    have hpt (ω : Ω) : (f k ω) ^ 2 ≤
        128 * ((hR_bm.stochasticExp (G k) T ω) ^ (8 : ℝ) +
          (hR_bm.stochasticExp H T ω) ^ (8 : ℝ)) := by
      have ha : |hR_bm.stochasticExp (G k) T ω - hR_bm.stochasticExp H T ω| ≤
          hR_bm.stochasticExp (G k) T ω + hR_bm.stochasticExp H T ω :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (hR_bm.stochasticExp_nonneg (G k) T ω),
            abs_of_nonneg (hR_bm.stochasticExp_nonneg H T ω)])
      have h8 := pow_le_pow_left₀ (abs_nonneg _) ha 8
      have heq8 : (f k ω) ^ 2 =
          |hR_bm.stochasticExp (G k) T ω - hR_bm.stochasticExp H T ω| ^ 8 := by
        dsimp only [f]
        rw [← pow_mul, show (4 * 2 : ℕ) = 2 * 4 by rfl, pow_mul, ← sq_abs, ← pow_mul]
      have hb := add_pow_eight_le (hR_bm.stochasticExp_nonneg (G k) T ω)
        (hR_bm.stochasticExp_nonneg H T ω)
      rw [heq8]
      calc |hR_bm.stochasticExp (G k) T ω - hR_bm.stochasticExp H T ω| ^ 8
          ≤ (hR_bm.stochasticExp (G k) T ω + hR_bm.stochasticExp H T ω) ^ 8 := h8
        _ ≤ 128 * ((hR_bm.stochasticExp (G k) T ω) ^ 8 + (hR_bm.stochasticExp H T ω) ^ 8) := hb
        _ = 128 * ((hR_bm.stochasticExp (G k) T ω) ^ (8 : ℝ) +
              (hR_bm.stochasticExp H T ω) ^ (8 : ℝ)) := by norm_cast
    have hsub8 : Integrable (fun ω ↦ (f k ω) ^ 2) R := by
      refine ((hGk_int.add hH_int).const_mul 128).mono' ((hf_meas k).pow 2) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]
      exact hpt ω
    have hcongr : (∫⁻ ω, ‖f k ω‖ₑ ^ (2 : ℝ) ∂R) = ∫⁻ ω, ENNReal.ofReal ((f k ω) ^ 2) ∂R :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hsub8 (.of_forall fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_le : ∫ ω, (f k ω) ^ 2 ∂R ≤
        128 * (∫ ω, (hR_bm.stochasticExp (G k) T ω) ^ (8 : ℝ) ∂R +
          ∫ ω, (hR_bm.stochasticExp H T ω) ^ (8 : ℝ) ∂R) := by
      have h1 := integral_mono hsub8 ((hGk_int.add hH_int).const_mul 128) fun ω ↦ by
        dsimp only [Pi.add_apply]; exact hpt ω
      simp only [Pi.add_apply] at h1
      rwa [integral_const_mul, integral_add hGk_int hH_int] at h1
    have h8_eq : (8 : ℝ) * (8 - 1) / 2 * K ^ 2 * (T : ℝ) = 28 * K ^ 2 * (T : ℝ) := by ring
    have hsum_le : ∫ ω, (hR_bm.stochasticExp (G k) T ω) ^ (8 : ℝ) ∂R +
        ∫ ω, (hR_bm.stochasticExp H T ω) ^ (8 : ℝ) ∂R ≤ 2 * Real.exp (28 * K ^ 2 * (T : ℝ)) := by
      have := hG_int8 k; rw [h8_eq] at this hH_int8; linarith
    linarith
  have hlim_ae : ∀ᵐ ω ∂R, Tendsto (fun k ↦ f k ω) atTop (𝓝 0) :=
    hZ_ae.mono fun ω hω ↦ by
      have htend : Tendsto (fun k ↦ f k ω) atTop
          (𝓝 ((hR_bm.stochasticExp H T ω - hR_bm.stochasticExp H T ω) ^ 4)) :=
        (hω.sub tendsto_const_nhds).pow 4
      simpa only [sub_self, zero_pow (by decide : 4 ≠ 0)] using htend
  have hset := (tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (one_lt_two)
    ENNReal.ofReal_ne_top hf_meas hbound hlim_ae).2.2 univ
  simpa only [setIntegral_univ, integral_zero] using hset

/-- Convergence of the entropy and terminal-wealth term in `dualObjective` along uniformly bounded
strongly predictable drifts whose stochastic exponentials converge `refMeasure`-a.e. -/
theorem tendsto_dualEntropyPart_of_ae_tendsto {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) {Φ₀ μ S₀ : ℝ} {T : ℝ≥0} {K : ℝ} (hK0 : 0 ≤ K)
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
    Tendsto (fun k ↦
      ∫ ω, (Φ₀ * ouCenteredPrice μ S₀ W T ω -
          ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω) +
          llr (simpleDualMeasure hW hWc μ S₀ T (G k)) (refMeasure hW μ S₀ T) ω
        ∂(simpleDualMeasure hW hWc μ S₀ T (G k)))
      atTop
      (𝓝 (∫ ω, (Φ₀ * ouCenteredPrice μ S₀ W T ω -
          ouLogDensityPathwise μ S₀ (ouCenteredPrice μ S₀ W) T ω) +
          llr (simpleDualMeasure hW hWc μ S₀ T H) (refMeasure hW μ S₀ T) ω
        ∂(simpleDualMeasure hW hWc μ S₀ T H))) := by
  let R := refMeasure hW μ S₀ T
  let B := ouCenteredPrice μ S₀ W
  let W₀ : Ω → ℝ := fun ω ↦ Φ₀ * B T ω - ouLogDensityPathwise μ S₀ B T ω
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hW₀_sm : StronglyMeasurable W₀ := by
    have hBT_sm := (stronglyAdapted_ouCenteredPrice μ S₀
      (fun s ↦ (hW.adapted s).stronglyMeasurable) hWc T).mono (ℱ.le T)
    have hX_sm : StronglyMeasurable (ouLogDensityPathwise μ S₀ B T) :=
      ((measurable_ouLogDensityPathwise μ S₀ hW hWc T).mono (ℱ.le T) le_rfl).stronglyMeasurable
    exact (hBT_sm.const_mul Φ₀).sub hX_sm
  have hW₀4 := integrable_W0_pow_four_refMeasure hW hWc Φ₀ μ S₀ T
  change Integrable (fun ω ↦ W₀ ω ^ 4) R at hW₀4
  have hpiece_eq (U : ℝ≥0 → Ω → ℝ) (hU_pred : IsStronglyPredictable ℱ U)
      (hU_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |U s ω| ≤ K) (hU_gt : ∀ s > T, ∀ ω, U s ω = 0) :
      (∫ ω, W₀ ω + llr (simpleDualMeasure hW hWc μ S₀ T U) R ω
          ∂(simpleDualMeasure hW hWc μ S₀ T U)) =
        ∫ ω, hR_bm.stochasticExp U T ω *
          (W₀ ω + Real.log (hR_bm.stochasticExp U T ω)) ∂R := by
    let Q := simpleDualMeasure hW hWc μ S₀ T U
    have hU_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hU_pred hK0 hU_bdd hU_gt
    obtain ⟨_, hQR, _, _, _, _, _⟩ :=
      isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hU_loc hU_bdd
    have hQ_eq : Q = R.withDensity (fun ω ↦ ENNReal.ofReal (hR_bm.stochasticExp U T ω)) := by
      dsimp only [Q, R]; rw [simpleDualMeasure_def, girsanovMeasure_def]
    have hlog_meas : Measurable fun ω ↦
        hR_bm.localItoIntegral U T ω - (1 / 2 : ℝ) * itoQuadVar U T ω := by
      have hI := ((hR_bm.isStronglyPredictable_localItoIntegral U).stronglyAdapted T).mono (ℱ.le T)
      have hqv := ((isStronglyPredictable_itoQuadVar hU_pred).stronglyAdapted T).mono (ℱ.le T)
      exact (hI.sub (hqv.const_mul (1 / 2 : ℝ))).measurable
    have hQ_exp_eq : Q = R.withDensity (fun ω ↦ ENNReal.ofReal
        (Real.exp (hR_bm.localItoIntegral U T ω - (1 / 2 : ℝ) * itoQuadVar U T ω))) := by
      rw [hQ_eq]; congr 1; ext ω; rw [hR_bm.stochasticExp_apply]
    have hllr_R : llr Q R =ᵐ[R] fun ω ↦ Real.log (hR_bm.stochasticExp U T ω) := by
      have hll := TauCeti.llr_withDensity_exp (R := R) hlog_meas.aemeasurable
      rw [← hQ_exp_eq] at hll
      filter_upwards [hll] with ω hω
      rwa [hR_bm.stochasticExp_apply, Real.log_exp]
    have hZ_sm := (hR_bm.stronglyAdapted_stochasticExp hU_pred T).mono (ℱ.le T)
    calc ∫ ω, W₀ ω + llr Q R ω ∂Q
        = ∫ ω, W₀ ω + Real.log (hR_bm.stochasticExp U T ω) ∂Q :=
          integral_congr_ae (by filter_upwards [hQR hllr_R] with ω hω; rw [hω])
      _ = ∫ ω, hR_bm.stochasticExp U T ω * (W₀ ω + Real.log (hR_bm.stochasticExp U T ω)) ∂R := by
          rw [hQ_eq]
          exact TauCeti.Probability.integral_withDensity_ofReal hZ_sm.aemeasurable
            (.of_forall fun ω ↦ hR_bm.stochasticExp_nonneg U T ω)
            (fun ω ↦ W₀ ω + Real.log (hR_bm.stochasticExp U T ω))
  have hG_eq (k : ℕ) := hpiece_eq (G k) (hG_pred k) (hG_bdd k) (hG_gt k)
  have hH_eq := hpiece_eq H hH_pred hH_bdd hH_gt
  change Tendsto (fun k ↦ ∫ ω, W₀ ω + llr (simpleDualMeasure hW hWc μ S₀ T (G k)) R ω
      ∂(simpleDualMeasure hW hWc μ S₀ T (G k))) atTop
    (𝓝 (∫ ω, W₀ ω + llr (simpleDualMeasure hW hWc μ S₀ T H) R ω
      ∂(simpleDualMeasure hW hWc μ S₀ T H)))
  simp_rw [hG_eq, hH_eq]
  let f : ℕ → Ω → ℝ := fun k ω ↦ hR_bm.stochasticExp (G k) T ω *
    (W₀ ω + Real.log (hR_bm.stochasticExp (G k) T ω))
  let g : Ω → ℝ := fun ω ↦ hR_bm.stochasticExp H T ω * (W₀ ω + Real.log (hR_bm.stochasticExp H T ω))
  have hf_meas (k : ℕ) : AEStronglyMeasurable (f k) R := by
    have hZk := ((hR_bm.stronglyAdapted_stochasticExp (hG_pred k) T).mono (ℱ.le T))
    exact (hZk.mul
      (hW₀_sm.add
        (Real.measurable_log.comp hZk.measurable).stronglyMeasurable)).aestronglyMeasurable
  let M : ℝ := 2 + 3 * Real.exp (6 * K ^ 2 * (T : ℝ)) + ∫ ω, W₀ ω ^ 4 ∂R
  have hbound (k : ℕ) : ∫⁻ ω, ‖f k ω‖ₑ ^ (2 : ℝ) ∂R ≤ ENNReal.ofReal M := by
    have hGk_loc :=
      locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ (hG_pred k) hK0 (hG_bdd k) (hG_gt k)
    obtain ⟨hZk_lp4, hZk_int4⟩ :=
      integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hGk_loc (hG_bdd k) (p := 4)
        (by norm_num)
    have hZk4_int : Integrable (fun ω ↦ (hR_bm.stochasticExp (G k) T ω) ^ (4 : ℝ)) R := by
      have h := hZk_lp4.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by norm_num)] at h
      exact h.congr (.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hR_bm.stochasticExp_nonneg (G k) T ω)])
    have hf2_pt (ω : Ω) : (f k ω) ^ 2 ≤
        2 + 3 * (hR_bm.stochasticExp (G k) T ω) ^ (4 : ℝ) + W₀ ω ^ 4 := by
      let z := hR_bm.stochasticExp (G k) T ω
      have hz : 0 < z := hR_bm.stochasticExp_pos (G k) T ω
      have h1 : (z * (W₀ ω + Real.log z)) ^ 2 ≤ 2 * (z * W₀ ω) ^ 2 + 2 * (z * Real.log z) ^ 2 := by
        nlinarith [sq_nonneg (z * W₀ ω - z * Real.log z)]
      have h2 : 2 * (z * W₀ ω) ^ 2 ≤ z ^ 4 + W₀ ω ^ 4 := by
        nlinarith [sq_nonneg (z ^ 2 - W₀ ω ^ 2)]
      have h3 := sq_mul_log_le_one_add_pow_four hz
      have h4 : z ^ 4 = z ^ (4 : ℝ) := by norm_cast
      have hle : (z * (W₀ ω + Real.log z)) ^ 2 ≤ 2 + 3 * z ^ 4 + W₀ ω ^ 4 := by linarith
      change (z * (W₀ ω + Real.log z)) ^ 2 ≤ 2 + 3 * z ^ (4 : ℝ) + W₀ ω ^ 4
      exact hle.trans_eq (by rw [h4])
    have hf2_int : Integrable (fun ω ↦ (f k ω) ^ 2) R :=
      (((integrable_const (2 : ℝ)).add (hZk4_int.const_mul 3)).add hW₀4).mono'
        ((hf_meas k).pow 2) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact hf2_pt ω)
    have hcongr : (∫⁻ ω, ‖f k ω‖ₑ ^ (2 : ℝ) ∂R) = ∫⁻ ω, ENNReal.ofReal ((f k ω) ^ 2) ∂R :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hf2_int (.of_forall fun _ ↦ sq_nonneg _)]
    have hsum_int : Integrable (fun ω ↦
        2 + 3 * (hR_bm.stochasticExp (G k) T ω) ^ (4 : ℝ) + W₀ ω ^ 4) R :=
      ((integrable_const (2 : ℝ)).add (hZk4_int.const_mul 3)).add hW₀4
    have hint_le : ∫ ω, f k ω ^ 2 ∂R ≤ M := by
      calc ∫ ω, f k ω ^ 2 ∂R
          ≤ ∫ ω, 2 + 3 * (hR_bm.stochasticExp (G k) T ω) ^ (4 : ℝ) + W₀ ω ^ 4 ∂R :=
            integral_mono hf2_int hsum_int hf2_pt
        _ = (∫ ω, 2 + 3 * (hR_bm.stochasticExp (G k) T ω) ^ (4 : ℝ) ∂R) +
              ∫ ω, W₀ ω ^ 4 ∂R :=
            integral_add ((integrable_const (2 : ℝ)).add (hZk4_int.const_mul 3)) hW₀4
        _ = 2 + 3 * (∫ ω, (hR_bm.stochasticExp (G k) T ω) ^ (4 : ℝ) ∂R) +
              ∫ ω, W₀ ω ^ 4 ∂R := by
            rw [integral_add (integrable_const (2 : ℝ)) (hZk4_int.const_mul 3), integral_const,
              probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
        _ ≤ M := by
            have h6 : (4 : ℝ) * (4 - 1) / 2 * K ^ 2 * (T : ℝ) = 6 * K ^ 2 * (T : ℝ) := by ring
            rw [h6] at hZk_int4
            dsimp only [M]; linarith
    exact ENNReal.ofReal_le_ofReal hint_le
  have hlim : ∀ᵐ ω ∂R, Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hZ_ae] with ω hω
    have hlog := (Real.continuousAt_log (hR_bm.stochasticExp_pos H T ω).ne').tendsto.comp hω
    exact hω.mul (tendsto_const_nhds.add hlog)
  have hset := (tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le (one_lt_two)
    ENNReal.ofReal_ne_top hf_meas hbound hlim).2.2 univ
  simpa only [setIntegral_univ] using hset

/-- Bayes' formula rewriting of `∫ (Q[B_T - B_t | ℱ_t])^2 dQ` under `refMeasure hW μ S₀ T`. -/
theorem integral_sq_condExp_sub_eq_refMeasure {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T t : ℝ≥0} (ht : t ≤ T)
    {U : ℝ≥0 → Ω → ℝ} (hU_pred : IsStronglyPredictable ℱ U) {K : ℝ} (hK0 : 0 ≤ K)
    (hU_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |U s ω| ≤ K) (hU_gt : ∀ s > T, ∀ ω, U s ω = 0) :
    ∫ ω, ((simpleDualMeasure hW hWc μ S₀ T U)[
        fun ω' ↦ ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω' | ℱ t] ω) ^ 2
      ∂(simpleDualMeasure hW hWc μ S₀ T U) =
      ∫ ω, ((refMeasure hW μ S₀ T)[
          fun ω' ↦ (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp U T ω' *
            (ouCenteredPrice μ S₀ W T ω' - ouCenteredPrice μ S₀ W t ω') | ℱ t] ω) ^ 2 *
        ((refMeasure hW μ S₀ T)[
          (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp U T | ℱ t] ω)⁻¹
        ∂(refMeasure hW μ S₀ T) := by
  let R := refMeasure hW μ S₀ T
  let Q := simpleDualMeasure hW hWc μ S₀ T U
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  let B := ouCenteredPrice μ S₀ W
  let Z := hR_bm.stochasticExp U T
  let Y : Ω → ℝ := fun ω ↦ B T ω - B t ω
  let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Z ω)
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hU_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hU_pred hK0 hU_bdd hU_gt
  obtain ⟨hQ_prob, hQR, hRQ, _, _, _, _⟩ :=
    isFilteredPreBrownianReal_simpleDualMeasure hW hWc μ S₀ T hU_loc hU_bdd
  obtain ⟨_, _, hkl⟩ :=
    llr_simpleDualMeasure_bounded_ae_eq hW hWc μ S₀ T hU_pred hK0 hU_bdd hU_gt
  have hBT_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl le_rfl
  have hBt_lp := memLp_ouCenteredPrice_of_klDiv_ne_top hW hWc μ S₀ T hQR hkl ht
  have hY_lp : MemLp Y 2 Q := hBT_lp.sub hBt_lp
  have hCE_lp : MemLp (Q[Y | ℱ t]) 2 Q := hY_lp.condExp one_le_two
  have hQ_eq : Q = R.withDensity w := by
    dsimp only [Q, R, w, Z]; rw [simpleDualMeasure_def, girsanovMeasure_def]
  have hZ_sm : StronglyMeasurable Z := (hR_bm.stronglyAdapted_stochasticExp hU_pred T).mono (ℱ.le T)
  have hw_aem : AEMeasurable w R :=
    (ENNReal.continuous_ofReal.measurable.comp hZ_sm.measurable).aemeasurable
  have hw_toReal (ω : Ω) : (w ω).toReal = Z ω :=
    ENNReal.toReal_ofReal (hR_bm.stochasticExp_nonneg U T ω)
  have : IsFiniteMeasure (R.withDensity w) := hQ_eq ▸ inferInstance
  have hY_int : Integrable Y (R.withDensity w) := hQ_eq ▸ hY_lp.integrable one_le_two
  have hbayes := MeasureTheory.condExp_withDensity_eq_div (ℱ.le t) hw_aem hY_int
  have hpos := MeasureTheory.condExp_toReal_pos_withDensity (ℱ.le t) hw_aem
  have hCE2_sm : AEStronglyMeasurable[ℱ t] (fun ω ↦ (Q[Y | ℱ t] ω) ^ 2) R :=
    ((stronglyMeasurable_condExp (m := ℱ t) (μ := Q) (f := Y)).pow 2).aestronglyMeasurable
  have hCE2_int : Integrable (fun ω ↦ (Q[Y | ℱ t] ω) ^ 2) (R.withDensity w) :=
    hQ_eq ▸ hCE_lp.integrable_sq
  have hset := (hCE2_sm.setIntegral_condExp_toReal_smul (ℱ.le t) hw_aem hCE2_int
    (MeasurableSet.univ (m := ℱ t))).symm
  simp only [setIntegral_univ, smul_eq_mul] at hset
  rw [← hQ_eq] at hset hbayes hpos
  simp_rw [hw_toReal] at hset hbayes hpos
  refine hset.trans (integral_congr_ae ?_)
  filter_upwards [hRQ hbayes, hRQ hpos] with ω hω hposω
  rw [hω]
  change R[fun y ↦ Z y | ℱ t] ω *
      (R[fun y ↦ Z y * Y y | ℱ t] ω / R[fun y ↦ Z y | ℱ t] ω) ^ 2 =
    R[fun y ↦ Z y * Y y | ℱ t] ω ^ 2 * (R[fun y ↦ Z y | ℱ t] ω)⁻¹
  field_simp [hposω.ne']

/-- Uniform $L^8(\hat{\mathbb{P}})$ bound on `(R[Z | ℱ_t])⁻¹` and strict a.e. positivity for
uniformly bounded strongly predictable drifts. -/
theorem condExp_stochasticExp_pos_and_inv_pow_eight_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {T : ℝ≥0} (t : ℝ≥0)
    {U : ℝ≥0 → Ω → ℝ} (hU_pred : IsStronglyPredictable ℱ U) {K : ℝ} (hK0 : 0 ≤ K)
    (hU_bdd : ∀ s ∈ Ioc 0 T, ∀ ω, |U s ω| ≤ K) (hU_gt : ∀ s > T, ∀ ω, U s ω = 0) :
    (∀ᵐ ω ∂(refMeasure hW μ S₀ T), 0 < (refMeasure hW μ S₀ T)[
      (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp U T | ℱ t] ω) ∧
      Integrable (fun ω ↦ ((refMeasure hW μ S₀ T)[
        (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp U T | ℱ t] ω)⁻¹ ^ 8)
        (refMeasure hW μ S₀ T) ∧
      ∫ ω, ((refMeasure hW μ S₀ T)[
        (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1.stochasticExp U T | ℱ t] ω)⁻¹ ^ 8
        ∂(refMeasure hW μ S₀ T) ≤ Real.exp (36 * K ^ 2 * (T : ℝ)) := by
  let R := refMeasure hW μ S₀ T
  let hR_bm := (isFilteredPreBrownianReal_ouRefBrownian hW hWc μ S₀ T).1
  let Z := hR_bm.stochasticExp U T
  let D := R[Z | ℱ t]
  let I := R[fun ω' ↦ (Z ω')⁻¹ | ℱ t]
  have : IsProbabilityMeasure R := isProbabilityMeasure_refMeasure hW hWc μ S₀ T
  have hcR : ∀ᵐ ω ∂R, Continuous fun t : ℝ≥0 ↦ ouRefBrownian μ S₀ W T t ω :=
    .of_forall fun ω ↦ continuous_ouRefBrownian μ S₀ (hWc ω)
  have hU_loc := locallyBrownianIntegrable_of_bdd_Ioc_gt hW hWc μ S₀ hU_pred hK0 hU_bdd hU_gt
  obtain ⟨hZ_lp, _⟩ :=
    integral_rpow_stochasticExp_le_of_bdd_on_Ioc hR_bm hcR hU_loc hU_bdd (p := 1) le_rfl
  have hinv := inv_stochasticExp_le_ae hW hWc μ S₀ hU_pred hK0 hU_bdd hU_gt
  obtain ⟨hZi_lp1, _⟩ := hinv.2 (q := 1) le_rfl
  obtain ⟨hZi_lp8, hZi_int8⟩ := hinv.2 (q := 8) (by norm_num)
  have hZ_int : Integrable Z R := by
    rw [ENNReal.ofReal_one] at hZ_lp; exact memLp_one_iff_integrable.mp hZ_lp
  have hZi_int : Integrable (fun ω ↦ (Z ω)⁻¹) R := by
    rw [ENNReal.ofReal_one] at hZi_lp1; exact memLp_one_iff_integrable.mp hZi_lp1
  have hle_ae := condExp_inv_le_condExp_inv (ℱ.le t) (hR_bm.stochasticExp_pos U T) hZ_int hZi_int
  have hZi8_int : Integrable (fun ω ↦ ‖(Z ω)⁻¹‖ ^ (8 : ℝ)) R := by
    have h := hZi_lp8.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hI8_int : Integrable (fun ω ↦ ‖I ω‖ ^ (8 : ℝ)) R := by
    have h := (hZi_lp8.condExp (m := ℱ t)
      (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 8)).integrable_norm_rpow
      (by norm_num) ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  have hI8_le := integral_norm_condExp_rpow_le (m := ℱ t) (μ := R) (f := fun ω ↦ (Z ω)⁻¹)
    (p := 8) (by norm_num) hZi8_int
  have hD_meas : StronglyMeasurable D :=
    (stronglyMeasurable_condExp (m := ℱ t) (μ := R) (f := Z)).mono (ℱ.le t)
  have hDi8_int : Integrable (fun ω ↦ (D ω)⁻¹ ^ 8) R := by
    refine hI8_int.mono'
      ((hD_meas.measurable.inv.pow_const 8).stronglyMeasurable.aestronglyMeasurable) ?_
    filter_upwards [hle_ae] with ω ⟨hD_pos, hD_le⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hD_pos.le) 8)]
    refine (?_ : (D ω)⁻¹ ^ 8 ≤ ‖I ω‖ ^ 8).trans_eq (by norm_cast)
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hD_pos.le) hD_le 8).trans
      (pow_le_pow_left₀ ((inv_nonneg.mpr hD_pos.le).trans hD_le) (Real.le_norm_self _) 8)
  have hDi8_le : ∫ ω, (D ω)⁻¹ ^ 8 ∂R ≤ ∫ ω, ‖I ω‖ ^ (8 : ℝ) ∂R := by
    refine integral_mono_ae hDi8_int hI8_int ?_
    filter_upwards [hle_ae] with ω ⟨hD_pos, hD_le⟩
    refine (?_ : (D ω)⁻¹ ^ 8 ≤ ‖I ω‖ ^ 8).trans_eq (by norm_cast)
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hD_pos.le) hD_le 8).trans
      (pow_le_pow_left₀ ((inv_nonneg.mpr hD_pos.le).trans hD_le) (Real.le_norm_self _) 8)
  have hZi8_eq : ∫ ω, ‖(Z ω)⁻¹‖ ^ (8 : ℝ) ∂R = ∫ ω, ((Z ω)⁻¹) ^ (8 : ℝ) ∂R :=
    integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hR_bm.stochasticExp_nonneg U T ω))])
  have h8_eq : ((8 : ℝ) * (8 + 1) / 2) * K ^ 2 * (T : ℝ) = 36 * K ^ 2 * (T : ℝ) := by ring
  rw [h8_eq] at hZi_int8
  exact ⟨hle_ae.mono fun _ h ↦ h.1, hDi8_int, hDi8_le.trans (hI8_le.trans (hZi8_eq ▸ hZi_int8))⟩

/-- Sixteenth moment of the centered price increment `B_T - B_t` under `refMeasure hW μ S₀ T`
(`t ≤ T`). -/
theorem integrable_ouCenteredPrice_sub_pow_sixteen {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hWc : ∀ ω, Continuous fun t : ℝ≥0 ↦ W t ω) (μ S₀ : ℝ) {t T : ℝ≥0} (ht : t ≤ T) :
    Integrable (fun ω ↦ (ouCenteredPrice μ S₀ W T ω - ouCenteredPrice μ S₀ W t ω) ^ 16)
      (refMeasure hW μ S₀ T) := by
  let B := ouCenteredPrice μ S₀ W
  have hW_adp : StronglyAdapted ℱ W := fun s ↦ (hW.adapted s).stronglyMeasurable
  have hB_sm : StronglyMeasurable (fun ω ↦ B T ω - B t ω) :=
    ((stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc T).mono (ℱ.le T)).sub
      ((stronglyAdapted_ouCenteredPrice μ S₀ hW_adp hWc t).mono (ℱ.le t))
  have hsup8 := integrable_pathSupSq_pow_refMeasure hW hWc μ S₀ T 8
  refine (hsup8.const_mul (4 ^ 8)).mono' (hB_sm.pow 16).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hB_cont := continuous_ouCenteredPrice μ S₀ (hWc ω)
  have hBT_sq := sq_le_pathSupSq (le_refl T) hB_cont
  have hBt_sq := sq_le_pathSupSq ht hB_cont
  have hdiff_sq : (B T ω - B t ω) ^ 2 ≤ 4 * pathSupSq B T ω := by
    nlinarith [sq_nonneg (B T ω + B t ω)]
  have hpow8 := pow_le_pow_left₀ (sq_nonneg (B T ω - B t ω)) hdiff_sq 8
  rw [← pow_mul, mul_pow] at hpow8
  rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (by decide : Even 16) _)]
  exact hpow8

end SimpleDualMomentBounds

end Papers.arxiv_2509_25472

end
