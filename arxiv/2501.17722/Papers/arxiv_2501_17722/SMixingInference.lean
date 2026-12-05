module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadezhda Gribkova, Mengqi Wang, Ričardas
   Zitikis, "Fundamentals of non-parametric statistical inference for integrated quantiles",
   arXiv:2501.17722, https://arxiv.org/abs/2501.17722, DOI:
   https://doi.org/10.1016/j.risk.2025.100026. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17722.GeneralInference
public import Papers.arxiv_2501_17722.SrsComputations
public import PaperLib.Statistics.TimeSeries.SMixingTightness

import PaperLib.Statistics.TimeSeries.MMixingCLT
import TauCeti.Probability.Independence.InfinitePi

/-!
# Stationary $S$-Mixing Time Series Empirical Quantile Expansions and Sign Counterexamples

Bridge identities between the time-series empirical cumulative distribution function
`ProbabilityTheory.tsEmpiricalCdf` and `Papers.«arxiv-2501.17722».srsEmpiricalCdf`, causal AR(1)
$S$-mixing tail bounds, $\sqrt{n}$-tightness of the empirical Kolmogorov supremum distance under
Hölder-continuous or bounded-density marginals, $o_{\mathbb{P}}(1)$ Bahadur-type linearizations for
empirical upper-, lower-, and middle-layer integrated quantiles, and counterexamples refuting the
un-negated lower- and middle-layer formulas printed in the source paper.

## Main declarations

* `Papers.«arxiv-2501.17722».tsEmpiricalCdf_eq_srsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».isUpperMomentCdf_tsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».isLowerMomentCdf_tsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».isMomentCdf_tsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».measurable_tsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».setIntegral_one_sub_tsEmpiricalCdf_Ioi`,
  `Papers.«arxiv-2501.17722».setIntegral_tsEmpiricalCdf_Iic`,
  `Papers.«arxiv-2501.17722».intervalIntegral_tsEmpiricalCdf`: time-series empirical cumulative
  distribution function bridge, moment classes, measurability, and linearized excess-sum formulas.
* `Papers.«arxiv-2501.17722».ar1Process_measureReal_sub_ar1Approx_ge_le`,
  `Papers.«arxiv-2501.17722».ar1Process_stationary_and_isSMixingWith_rpow`,
  `Papers.«arxiv-2501.17722».isTight_kolmogorovCdfDist_tsEmpiricalCdf`,
  `Papers.«arxiv-2501.17722».isTight_kolmogorovCdfDist_tsEmpiricalCdf_of_withDensity_le`:
  causal AR(1) $S$-mixing verification and $\sqrt{n}$-tightness of `tsEmpiricalCdf`.
* `Papers.«arxiv-2501.17722».sqrt_mul_upperLayerInt_tsEmpiricalCdf_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».sqrt_mul_lowerLayerInt_tsEmpiricalCdf_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».sqrt_mul_middleLayerInt_tsEmpiricalCdf_tendstoInMeasure`,
  `Papers.«arxiv-2501.17722».cor_smix_2_sign_counterexample`,
  `Papers.«arxiv-2501.17722».cor_smix_3_sign_counterexample`: $o_{\mathbb{P}}(1)$ excess-sum
  expansions under $S$-mixing and disproofs of the un-negated lower- and middle-layer equations.

## Source correspondence

Formalizes Nadezhda Gribkova, Mengqi Wang, and Ričardas Zitikis, *Fundamentals of non-parametric
statistical inference for integrated quantiles*, `arXiv:2501.17722v3` (Section 8.1,
`IntegratedQ-21.tex`):
* `\label{time-series-data}`, `\label{section-smix}`, `\label{cond-a}`, `\eqref{cond-a1}`,
  `\label{cond-b}`, `\eqref{cond-b1}`, `\label{ex-ar-1}`, `\eqref{ar-1}`, `\eqref{ar-1a}`:
  `tsEmpiricalCdf_eq_srsEmpiricalCdf`, `ar1Process_measureReal_sub_ar1Approx_ge_le`,
  `ar1Process_stationary_and_isSMixingWith_rpow`.
* `\label{bhs-theorem}`, `\eqref{bhs-1}`, `\eqref{bhs-2}`, `\eqref{cond-2upper-smix}`,
  `\label{bhs-note-1}`: `isTight_kolmogorovCdfDist_tsEmpiricalCdf`,
  `isTight_kolmogorovCdfDist_tsEmpiricalCdf_of_withDensity_le`.
* `\label{cor-smix-1}`, `\eqref{eq-1dupper-smix}`, `\label{cor-smix-2}`, `\eqref{eq-1da-smix}`,
  `\label{cor-smix-3}`, `\eqref{eq-1db-smix}`:
  `sqrt_mul_upperLayerInt_tsEmpiricalCdf_tendstoInMeasure`,
  `sqrt_mul_lowerLayerInt_tsEmpiricalCdf_tendstoInMeasure`,
  `sqrt_mul_middleLayerInt_tsEmpiricalCdf_tendstoInMeasure`,
  `cor_smix_2_sign_counterexample`, `cor_smix_3_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2501_17722

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal ProbabilityTheory Topology

/-! ### Private index, measure, and convergence-in-probability helpers -/

private lemma sum_Icc_one_natCast_eq_sum_range_smix (g : ℤ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), g t =
      ∑ k ∈ Finset.range n, g ((k : ℤ) + 1) :=
  (Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ) + 1)
    (fun k hk ↦ by
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun t ht ↦ ⟨(t - 1).toNat, by
      simp only [Finset.mem_Icc] at ht
      simp only [Finset.mem_range]; omega, by
      simp only [Finset.mem_Icc] at ht; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma cdf_map_eq_of_measureReal_le_smix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {F : ℝ → ℝ}
    (hFX : ∀ x, P.real {ω | X ω ≤ x} = F x) :
    (cdf (P.map X) : ℝ → ℝ) = F ∧ IsCdf F := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr
    inferInstance
  have heq : (cdf (P.map X) : ℝ → ℝ) = F :=
    funext fun x ↦ (Measure.cdf_map P X hX x).trans (hFX x)
  exact ⟨heq, heq ▸ isCdf_cdf (P.map X)⟩

private lemma tendsto_sqrt_natCast_atTop_smix : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendstoInMeasure_of_eventually_eq_smix {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hXY : ∀ᶠ n : ℕ in atTop, ∀ ω, X n ω = Y n ω)
    (hX : TendstoInMeasure P X atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P Y atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hX ⊢
  intro ε hε
  exact (hX ε hε).congr' (hXY.mono fun n hn ↦ by simp_rw [hn])

private lemma tendstoInMeasure_sub_zero_smix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure P X atTop (fun _ ↦ (0 : ℝ)))
    (hY : TendstoInMeasure P Y atTop (fun _ ↦ (0 : ℝ))) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ X n ω - Y n ω) atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at hX hY ⊢
  intro ε hε
  have hsum : Tendsto (fun n : ℕ ↦ P.real {ω | ε / 2 < |X n ω - 0|} +
      P.real {ω | ε / 2 < |Y n ω - 0|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  have hsub : {ω | ε < |X n ω - Y n ω - 0|} ⊆
      {ω | ε / 2 < |X n ω - 0|} ∪ {ω | ε / 2 < |Y n ω - 0|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_union] at hω ⊢
    by_contra! hle
    linarith [abs_sub (X n ω) (Y n ω), hle.1, hle.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-! ### Time-series empirical CDF bridge, moment classes, and linearized excess sums -/

section EmpiricalCdfBridge

/-- For every sample size `n`, the time-series empirical cumulative distribution function
`tsEmpiricalCdf X n ω` coincides with `srsEmpiricalCdf (fun k ω' ↦ X ((k : ℤ) + 1) ω') n ω`. -/
theorem tsEmpiricalCdf_eq_srsEmpiricalCdf {Ω : Type*} (X : ℤ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    tsEmpiricalCdf X n ω = srsEmpiricalCdf (fun k ω' ↦ X ((k : ℤ) + 1) ω') n ω := by
  ext x
  rw [tsEmpiricalCdf_apply, srsEmpiricalCdf_apply,
    sum_Icc_one_natCast_eq_sum_range_smix (fun t ↦ (Set.Iic x).indicator (1 : ℝ → ℝ) (X t ω)) n]

/-- For `1 ≤ n` and `r > 0`, `tsEmpiricalCdf X n ω` belongs to `IsUpperMomentCdf r`. -/
theorem isUpperMomentCdf_tsEmpiricalCdf {Ω : Type*} (X : ℤ → Ω → ℝ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    IsUpperMomentCdf r (tsEmpiricalCdf X n ω) := by
  rw [tsEmpiricalCdf_eq_srsEmpiricalCdf]
  exact isUpperMomentCdf_srsEmpiricalCdf (fun k ω' ↦ X ((k : ℤ) + 1) ω') hr hn ω

/-- For `1 ≤ n` and `r > 0`, `tsEmpiricalCdf X n ω` belongs to `IsLowerMomentCdf r`. -/
theorem isLowerMomentCdf_tsEmpiricalCdf {Ω : Type*} (X : ℤ → Ω → ℝ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    IsLowerMomentCdf r (tsEmpiricalCdf X n ω) := by
  rw [tsEmpiricalCdf_eq_srsEmpiricalCdf]
  exact isLowerMomentCdf_srsEmpiricalCdf (fun k ω' ↦ X ((k : ℤ) + 1) ω') hr hn ω

/-- For `1 ≤ n` and `r > 0`, `tsEmpiricalCdf X n ω` belongs to `IsMomentCdf r`. -/
theorem isMomentCdf_tsEmpiricalCdf {Ω : Type*} (X : ℤ → Ω → ℝ) {r : ℝ} (hr : 0 < r)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    IsMomentCdf r (tsEmpiricalCdf X n ω) := by
  rw [tsEmpiricalCdf_eq_srsEmpiricalCdf]
  exact isMomentCdf_srsEmpiricalCdf (fun k ω' ↦ X ((k : ℤ) + 1) ω') hr hn ω

/-- Coordinatewise measurability of `ω ↦ tsEmpiricalCdf X n ω x` when each `X t` is measurable. -/
theorem measurable_tsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω] {X : ℤ → Ω → ℝ}
    (hX : ∀ t : ℤ, Measurable (X t)) (n : ℕ) (x : ℝ) :
    Measurable (fun ω ↦ tsEmpiricalCdf X n ω x) := by
  simp_rw [tsEmpiricalCdf_eq_srsEmpiricalCdf]
  exact measurable_srsEmpiricalCdf (fun k _ ↦ hX ((k : ℤ) + 1)) x

/-- Linearized empirical upper-layer survival integral identity for `tsEmpiricalCdf` (`1 ≤ n`). -/
theorem setIntegral_one_sub_tsEmpiricalCdf_Ioi {Ω : Type*} (X : ℤ → Ω → ℝ) (F : ℝ → ℝ) (p : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∫ x in Set.Ioi (genInvCdf F p), (1 - tsEmpiricalCdf X n ω x) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, upperExcessRV F p (X ((k : ℤ) + 1) ω) := by
  rw [tsEmpiricalCdf_eq_srsEmpiricalCdf]
  exact setIntegral_one_sub_srsEmpiricalCdf_Ioi (fun k ω' ↦ X ((k : ℤ) + 1) ω') F p hn ω

/-- Linearized empirical lower-layer cumulative integral identity for `tsEmpiricalCdf`. -/
theorem setIntegral_tsEmpiricalCdf_Iic {Ω : Type*} (X : ℤ → Ω → ℝ) (F : ℝ → ℝ) (p : ℝ)
    (n : ℕ) (ω : Ω) :
    ∫ x in Set.Iic (genInvCdf F p), tsEmpiricalCdf X n ω x =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, lowerExcessRV F p (X ((k : ℤ) + 1) ω) := by
  rw [tsEmpiricalCdf_eq_srsEmpiricalCdf]
  exact setIntegral_srsEmpiricalCdf_Iic (fun k ω' ↦ X ((k : ℤ) + 1) ω') F p n ω

/-- Linearized empirical middle-layer interval integral identity for `tsEmpiricalCdf`. -/
theorem intervalIntegral_tsEmpiricalCdf {Ω : Type*} (X : ℤ → Ω → ℝ) {F : ℝ → ℝ} (hF : IsCdf F)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1) (n : ℕ) (ω : Ω) :
    ∫ x in genInvCdf F p₁..genInvCdf F p₂, tsEmpiricalCdf X n ω x =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, middleExcessRV F p₁ p₂ (X ((k : ℤ) + 1) ω) := by
  rw [tsEmpiricalCdf_eq_srsEmpiricalCdf]
  exact intervalIntegral_srsEmpiricalCdf (fun k ω' ↦ X ((k : ℤ) + 1) ω') hF hp₁ hp₁₂ hp₂ n ω

end EmpiricalCdfBridge

/-! ### $S$-mixing, causal AR(1), Kolmogorov $\sqrt{n}$-tightness, and layer expansions -/

section SMixingExpansions

/-- Markov $L^2$ tail bound for the order-`m` causal AR(1) approximation error: for `|φ| < 1`,
centered i.i.d. innovations `ε` in `L²(P)`, and `γ > 0`,
`P(|X_t - Υ_t^(m)| ≥ γ) ≤ φ^(2(m+1)) / γ^2 * (Var(ε_0) / (1 - φ^2))`. -/
theorem ar1Process_measureReal_sub_ar1Approx_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} (hφ : |φ| < 1) {ε : ℤ → Ω → ℝ}
    (hindep : iIndepFun ε P) (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P)
    (hmean0 : ∫ ω, ε 0 ω ∂P = 0) (hmem0 : MemLp (ε 0) 2 P) {γ : ℝ} (hγ : 0 < γ) (m : ℕ)
    (t : ℤ) :
    P.real {ω | γ ≤ |ar1Process φ ε t ω - ar1Approx φ ε m t ω|} ≤
      φ ^ (2 * (m + 1)) / γ ^ 2 * (Var[ε 0; P] / (1 - φ ^ 2)) := by
  let D : Ω → ℝ := fun ω ↦ ar1Process φ ε t ω - ar1Approx φ ε m t ω
  have hD_mem2 : MemLp D 2 P := by
    refine (memLp_ar1Process hφ hindep hident hmean0 hmem0 t).sub ?_
    rw [show ar1Approx φ ε m t =
        ∑ k ∈ Finset.range (m + 1), fun ω ↦ φ ^ k * ε (t - (k : ℤ)) ω by
      ext ω; simp [ar1Approx_apply]]
    exact memLp_finsetSum' (Finset.range (m + 1)) fun k _ ↦
      ((hident (t - (k : ℤ))).memLp_iff.mpr hmem0).const_mul (φ ^ k)
  have hset_eq : {ω | γ ≤ |D ω|} = {ω | γ ^ 2 ≤ (D ω) ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [← sq_abs (D ω)]
    exact ⟨fun h ↦ pow_le_pow_left₀ hγ.le h 2,
      fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg _) h⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω ↦ (D ω) ^ 2)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hD_mem2.integrable_sq (γ ^ 2)
  rw [← hset_eq, integral_ar1Process_sub_ar1Approx_sq hφ hindep hident hmean0 hmem0 m t] at hmarkov
  exact ((le_div_iff₀' (sq_pos_of_pos hγ)).mpr hmarkov).trans_eq (by ring)

/-- Strict stationarity and polynomial $S$-mixing of the causal AR(1) process with threshold
`γ m = (m : ℝ) ^ (-a)` (`a > 0`) and tail rate `δ =O[atTop] (m : ℝ) ^ (-A)` for every `A : ℝ`. -/
theorem ar1Process_stationary_and_isSMixingWith_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ} (hφ : |φ| < 1) {ε : ℤ → Ω → ℝ}
    (hmeas : ∀ t : ℤ, Measurable (ε t)) (hindep : iIndepFun ε P)
    (hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P)
    (hmean0 : ∫ ω, ε 0 ω ∂P = 0) (hmem0 : MemLp (ε 0) 2 P) {a : ℝ} (ha : 0 < a) (A : ℝ) :
    let δ : ℕ → ℝ := fun m ↦
      φ ^ (2 * (m + 1)) / ((m : ℝ) ^ (-a)) ^ 2 * (Var[ε 0; P] / (1 - φ ^ 2))
    IsIntStationary (ar1Process φ ε) P ∧
      IsSMixingFamily (ar1Process φ ε) P (ar1Approx φ ε) (fun m ↦ (m : ℝ) ^ (-a)) δ ∧
      IsSMixingWith (ar1Process φ ε) P (fun m ↦ (m : ℝ) ^ (-a)) δ ∧
      (δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :=
  ⟨isIntStationary_ar1Process hmeas hindep hident,
    isSMixingFamily_ar1Process_rpow hφ hmeas hindep hident hmean0 hmem0 ha,
    isSMixingWith_ar1Process_rpow hφ hmeas hindep hident hmean0 hmem0 ha,
    isBigO_ar1_sMixingDelta_rpow hφ a (Var[ε 0; P] / (1 - φ ^ 2)) A⟩

/-- $\sqrt{n}$-tightness of `kolmogorovCdfDist (tsEmpiricalCdf X n ω) F` for a strictly stationary
$S$-mixing time series with `θ`-Hölder marginal cumulative distribution function `F` and polynomial
mixing rates `γ m = m ^ (-(A / θ))`, `δ = O(m ^ (-A))` (`A > 4`). -/
theorem isTight_kolmogorovCdfDist_tsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {δ : ℕ → ℝ}
    {θ c A : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X P)
    (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) {η : ℝ} (hη : 0 < η) :
    ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      P.real {ω | K < √(n : ℝ) * kolmogorovCdfDist (tsEmpiricalCdf X n ω) F} < η := by
  obtain ⟨Υ, hfam⟩ := hmix
  obtain ⟨hcdf_eq, _⟩ :=
    cdf_map_eq_of_measureReal_le_smix (hfam.measurable_process 0).aemeasurable hFX
  have hmix' : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-A / θ)) δ := by
    simpa only [neg_div] using hfam.isSMixingWith
  have hholder' : ∀ x y : ℝ, |cdf (P.map (X 0)) x - cdf (P.map (X 0)) y| ≤ c * |x - y| ^ θ := by
    simpa only [hcdf_eq] using hholder
  simpa only [hcdf_eq] using
    isTight_sqrt_mul_kolmogorovCdfDist_tsEmpiricalCdf hθ hc hA hstat hholder' hmix' hδ η hη

private lemma eventually_tight_tsEmpiricalCdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {δ : ℕ → ℝ}
    {θ c A : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X P)
    (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    ∀ η > 0, ∃ K > 0, ∀ᶠ n : ℕ in atTop,
      P.real {ω | K < √(n : ℝ) * kolmogorovCdfDist (tsEmpiricalCdf X n ω) F} < η := fun _ hη ↦ by
  obtain ⟨K, hK_pos, hK⟩ :=
    isTight_kolmogorovCdfDist_tsEmpiricalCdf hθ hc hA hstat hFX hholder hmix hδ hη
  exact ⟨K, hK_pos, (eventually_ge_atTop 1).mono hK⟩

/-- Bounded-density specialization: if `P.map (X 0)` has a Lebesgue density bounded above by
`c > 0`, then `|F x - F y| ≤ c * |x - y| ^ (1 : ℝ)` holds and `γ m = m ^ (-A)` (`A > 4`) yields
$\sqrt{n}$-tightness of `kolmogorovCdfDist (tsEmpiricalCdf X n ω) F`. -/
theorem isTight_kolmogorovCdfDist_tsEmpiricalCdf_of_withDensity_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F f : ℝ → ℝ} {δ : ℕ → ℝ}
    {c A : ℝ} (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X P)
    (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hdens : P.map (X 0) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_le : ∀ x : ℝ, f x ≤ c)
    (hmix : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-A)) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A)) :
    (∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ (1 : ℝ)) ∧
      ∀ η > 0, ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
        P.real {ω | K < √(n : ℝ) * kolmogorovCdfDist (tsEmpiricalCdf X n ω) F} < η := by
  obtain ⟨Υ, hfam⟩ := hmix
  have hX0 : AEMeasurable (X 0) P := (hfam.measurable_process 0).aemeasurable
  have : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff hX0).mpr inferInstance
  obtain ⟨hcdf_eq, _⟩ := cdf_map_eq_of_measureReal_le_smix hX0 hFX
  have hlip : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ (1 : ℝ) := fun x y ↦ by
    rw [← hcdf_eq]
    exact abs_cdf_sub_le_rpow_one_of_withDensity_le (P.map (X 0)) hdens hf_le x y
  have hmix1 : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A / 1))) δ := by
    simpa only [div_one] using hfam.isSMixingWith
  exact ⟨hlip, fun η hη ↦
    isTight_kolmogorovCdfDist_tsEmpiricalCdf zero_lt_one hc hA hstat hFX hlip hmix1 hδ hη⟩

/-- Asymptotic $o_{\mathbb{P}}(1)$ upper-layer quantile expansion under $S$-mixing:
$\sqrt{n}(\int_p^1 F_{n,\mathrm{ts}}^{-1}(u)\,\mathrm{d}u - \int_p^1 F^{-1}(u)\,\mathrm{d}u)
= \sqrt{n}(n^{-1}\sum_{i=1}^n h_{\mathbf{1}}(X_i) - \mathbb{E}[h_{\mathbf{1}}(X_0)]) +
o_{\mathbb{P}}(1)$. -/
theorem sqrt_mul_upperLayerInt_tsEmpiricalCdf_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {δ : ℕ → ℝ}
    {θ c A p : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X P)
    (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x) (hF : IsUpperMomentCdf 1 F)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A))
    (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (upperLayerInt (tsEmpiricalCdf X n ω) p - upperLayerInt F p) -
        √(n : ℝ) * ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, upperExcessRV F p (X ((k : ℤ) + 1) ω)) -
          ∫ ω', upperExcessRV F p (X 0 ω') ∂P)) atTop (fun _ ↦ (0 : ℝ)) := by
  obtain ⟨Υ, hfam⟩ := hmix
  have hX0 : AEMeasurable (X 0) P := (hfam.measurable_process 0).aemeasurable
  have h_tight := eventually_tight_tsEmpiricalCdf hθ hc hA hstat hFX hholder hfam.isSMixingWith hδ
  have hFn_cdf : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, IsCdf (tsEmpiricalCdf X n ω) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ Eventually.of_forall (isCdf_tsEmpiricalCdf X hn)
  have hFn_mom : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, IsUpperMomentCdf 1 (tsEmpiricalCdf X n ω) :=
    (eventually_ge_atTop 1).mono fun n hn ↦
      Eventually.of_forall (isUpperMomentCdf_tsEmpiricalCdf X zero_lt_one hn)
  have h_q_cons : ∀ δ_q > 0, Tendsto
      (fun n : ℕ ↦ P.real {ω | δ_q < |genInvCdf (tsEmpiricalCdf X n ω) p - genInvCdf F p|})
      atTop (𝓝 0) := fun _ hδ_q ↦
    tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF.isCdf hFn_cdf hp hcont
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_of_tight tendsto_sqrt_natCast_atTop_smix
        h_tight hη) hδ_q
  have hbase := mul_upperLayerInt_sub_tendstoInMeasure hF hFn_mom hp
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) h_q_cons h_tight
  refine tendstoInMeasure_of_eventually_eq_smix
    ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_) hbase
  rw [hF.setIntegral_Ioi_sub_eq_one_sub_sub (isUpperMomentCdf_tsEmpiricalCdf X zero_lt_one hn ω)
    hp, setIntegral_one_sub_tsEmpiricalCdf_Ioi X F p hn ω,
    hF.integral_upperExcessRV_eq_setIntegral_one_sub hX0 hFX hp]

/-- Repaired asymptotic $o_{\mathbb{P}}(1)$ lower-layer quantile expansion under $S$-mixing (with
the minus sign on the centered lower excess average):
$\sqrt{n}(\int_0^p F_{n,\mathrm{ts}}^{-1}(u)\,\mathrm{d}u - \int_0^p F^{-1}(u)\,\mathrm{d}u)
= -\sqrt{n}(n^{-1}\sum_{i=1}^n h_{\mathbf{0}}(X_i) - \mathbb{E}[h_{\mathbf{0}}(X_0)]) +
o_{\mathbb{P}}(1)$. -/
theorem sqrt_mul_lowerLayerInt_tsEmpiricalCdf_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {δ : ℕ → ℝ}
    {θ c A p : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X P)
    (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x) (hF : IsLowerMomentCdf 1 F)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A))
    (hp : p ∈ Set.Ioo 0 1) (hcont : ContinuousAt (genInvCdf F) p) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (lowerLayerInt (tsEmpiricalCdf X n ω) p - lowerLayerInt F p) -
        (-√(n : ℝ) * ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, lowerExcessRV F p (X ((k : ℤ) + 1) ω)) -
          ∫ ω', lowerExcessRV F p (X 0 ω') ∂P))) atTop (fun _ ↦ (0 : ℝ)) := by
  obtain ⟨Υ, hfam⟩ := hmix
  have hX0 : AEMeasurable (X 0) P := (hfam.measurable_process 0).aemeasurable
  have h_tight := eventually_tight_tsEmpiricalCdf hθ hc hA hstat hFX hholder hfam.isSMixingWith hδ
  have hFn_cdf : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, IsCdf (tsEmpiricalCdf X n ω) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ Eventually.of_forall (isCdf_tsEmpiricalCdf X hn)
  have hFn_mom : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, IsLowerMomentCdf 1 (tsEmpiricalCdf X n ω) :=
    (eventually_ge_atTop 1).mono fun n hn ↦
      Eventually.of_forall (isLowerMomentCdf_tsEmpiricalCdf X zero_lt_one hn)
  have h_q_cons : ∀ δ_q > 0, Tendsto
      (fun n : ℕ ↦ P.real {ω | δ_q < |genInvCdf (tsEmpiricalCdf X n ω) p - genInvCdf F p|})
      atTop (𝓝 0) := fun _ hδ_q ↦
    tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF.isCdf hFn_cdf hp hcont
      (fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_of_tight tendsto_sqrt_natCast_atTop_smix
        h_tight hη) hδ_q
  have hbase := mul_lowerLayerInt_sub_tendstoInMeasure hF hFn_mom hp
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) h_q_cons h_tight
  refine tendstoInMeasure_of_eventually_eq_smix
    ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_) hbase
  rw [hF.setIntegral_Iic_sub_eq (isLowerMomentCdf_tsEmpiricalCdf X zero_lt_one hn ω) hp,
    setIntegral_tsEmpiricalCdf_Iic X F p n ω,
    hF.integral_lowerExcessRV_eq_setIntegral hX0 hFX hp]
  ring

/-- Repaired asymptotic $o_{\mathbb{P}}(1)$ middle-layer quantile expansion under $S$-mixing
(requiring no moment hypothesis on `F`, with the minus sign on the centered middle excess average):
$\sqrt{n}(\int_{p_1}^{p_2} F_{n,\mathrm{ts}}^{-1}(u)\,\mathrm{d}u -
\int_{p_1}^{p_2} F^{-1}(u)\,\mathrm{d}u)
= -\sqrt{n}(n^{-1}\sum_{i=1}^n h_{1/2}(X_i) - \mathbb{E}[h_{1/2}(X_0)]) + o_{\mathbb{P}}(1)$. -/
theorem sqrt_mul_middleLayerInt_tsEmpiricalCdf_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ} {F : ℝ → ℝ} {δ : ℕ → ℝ}
    {θ c A p₁ p₂ : ℝ} (hθ : 0 < θ) (hc : 0 < c) (hA : 4 < A) (hstat : IsIntStationary X P)
    (hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x)
    (hholder : ∀ x y : ℝ, |F x - F y| ≤ c * |x - y| ^ θ)
    (hmix : IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(A / θ))) δ)
    (hδ : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-A))
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂ : p₂ < 1)
    (hcont₁ : ContinuousAt (genInvCdf F) p₁) (hcont₂ : ContinuousAt (genInvCdf F) p₂) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (middleLayerInt (tsEmpiricalCdf X n ω) p₁ p₂ -
          middleLayerInt F p₁ p₂) -
        (-√(n : ℝ) * ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n,
            middleExcessRV F p₁ p₂ (X ((k : ℤ) + 1) ω)) -
          ∫ ω', middleExcessRV F p₁ p₂ (X 0 ω') ∂P))) atTop (fun _ ↦ (0 : ℝ)) := by
  obtain ⟨Υ, hfam⟩ := hmix
  have hX0 : AEMeasurable (X 0) P := (hfam.measurable_process 0).aemeasurable
  obtain ⟨_, hF⟩ := cdf_map_eq_of_measureReal_le_smix hX0 hFX
  have h_tight := eventually_tight_tsEmpiricalCdf hθ hc hA hstat hFX hholder hfam.isSMixingWith hδ
  have hFn_cdf : ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, IsCdf (tsEmpiricalCdf X n ω) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ Eventually.of_forall (isCdf_tsEmpiricalCdf X hn)
  have h_unif : ∀ η > 0,
      Tendsto (fun n : ℕ ↦ P.real {ω | η < kolmogorovCdfDist (tsEmpiricalCdf X n ω) F})
        atTop (𝓝 0) :=
    fun _ hη ↦ tendsto_measureReal_kolmogorovCdfDist_of_tight tendsto_sqrt_natCast_atTop_smix
      h_tight hη
  have h_q1 : ∀ δ_q > 0, Tendsto
      (fun n : ℕ ↦ P.real {ω | δ_q < |genInvCdf (tsEmpiricalCdf X n ω) p₁ - genInvCdf F p₁|})
      atTop (𝓝 0) := fun _ hδ_q ↦
    tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF hFn_cdf ⟨hp₁, hp₁₂.trans hp₂⟩
      hcont₁ h_unif hδ_q
  have h_q2 : ∀ δ_q > 0, Tendsto
      (fun n : ℕ ↦ P.real {ω | δ_q < |genInvCdf (tsEmpiricalCdf X n ω) p₂ - genInvCdf F p₂|})
      atTop (𝓝 0) := fun _ hδ_q ↦
    tendsto_measureReal_abs_genInvCdf_sub_gt_of_continuousAt hF hFn_cdf ⟨hp₁.trans hp₁₂, hp₂⟩
      hcont₂ h_unif hδ_q
  have hbase := mul_middleLayerInt_sub_tendstoInMeasure hF hFn_cdf hp₁ hp₁₂ hp₂
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) h_q1 h_q2 h_tight
  refine tendstoInMeasure_of_eventually_eq_smix
    ((eventually_ge_atTop 1).mono fun n hn ω ↦ ?_) hbase
  have hG : IsCdf (tsEmpiricalCdf X n ω) := isCdf_tsEmpiricalCdf X hn ω
  rw [intervalIntegral.integral_sub hF.monotone.intervalIntegrable hG.monotone.intervalIntegrable,
    intervalIntegral_tsEmpiricalCdf X hF hp₁ hp₁₂ hp₂ n ω,
    integral_middleExcessRV_eq_intervalIntegral hF hX0 hFX hp₁ hp₁₂ hp₂]
  ring

end SMixingExpansions

/-! ### Counterexamples refuting the un-negated lower- and middle-layer formulas -/

section SignCounterexamples

private lemma genInvCdf_eq_two_mul_sub_one_smix {F : ℝ → ℝ} (hF : IsCdf F)
    (haff : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F x = (x + 1) / 2)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    genInvCdf F u = 2 * u - 1 := by
  refine le_antisymm ?_ ?_
  · rw [hF.genInvCdf_le_iff hu.1 hu.2,
      haff (2 * u - 1) ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    linarith
  · by_contra! hlt
    let y : ℝ := max (-1) (genInvCdf F u)
    have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hu.2])⟩
    have hFy_ge : u ≤ F y := (hF.genInvCdf_le_iff hu.1 hu.2).mp (le_max_right _ _)
    have hFy_lt : F y < u := by
      rw [haff y hy_mem]
      have hy_lt : y < 2 * u - 1 := max_lt (by linarith [hu.1]) hlt
      linarith
    linarith

private lemma variance_pos_on_Ioo_zero_one {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hlow : ∀ u ∈ Set.Ioo (0 : ℝ) (1 / 8), (3 / 4 : ℝ) ≤ g u)
    (hhigh : ∀ u ∈ Set.Ioo (7 / 8 : ℝ) 1, g u ≤ 0) :
    0 < Var[g; volume.restrict (Set.Ioo (0 : ℝ) 1)] := by
  set ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; simp⟩
  set m : ℝ := ∫ u, g u ∂ν
  rw [variance_eq_integral hg.aemeasurable]
  have hint_sq : Integrable (fun u ↦ (g u - m) ^ 2) ν := (hg.sub (memLp_const m)).integrable_sq
  rcases le_total m (3 / 8) with hm | hm
  · have hsub : Set.Ioo (0 : ℝ) (1 / 8) ⊆ Set.Ioo 0 1 :=
      Set.Ioo_subset_Ioo le_rfl (by norm_num)
    have hle : ∫ _u in Set.Ioo (0 : ℝ) (1 / 8), ((3 / 8 : ℝ) ^ 2) ∂ν ≤
        ∫ u in Set.Ioo (0 : ℝ) (1 / 8), (g u - m) ^ 2 ∂ν :=
      setIntegral_mono_on (integrableOn_const (by finiteness)) hint_sq.integrableOn
        measurableSet_Ioo fun u hu ↦ by nlinarith [hlow u hu]
    have hge : ∫ u in Set.Ioo (0 : ℝ) (1 / 8), (g u - m) ^ 2 ∂ν ≤ ∫ u, (g u - m) ^ 2 ∂ν :=
      setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpos : 0 < ∫ _u in Set.Ioo (0 : ℝ) (1 / 8), ((3 / 8 : ℝ) ^ 2) ∂ν := by
      rw [setIntegral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      norm_num
    linarith
  · have hsub : Set.Ioo (7 / 8 : ℝ) 1 ⊆ Set.Ioo 0 1 :=
      Set.Ioo_subset_Ioo (by norm_num) le_rfl
    have hle : ∫ _u in Set.Ioo (7 / 8 : ℝ) 1, ((3 / 8 : ℝ) ^ 2) ∂ν ≤
        ∫ u in Set.Ioo (7 / 8 : ℝ) 1, (g u - m) ^ 2 ∂ν :=
      setIntegral_mono_on (integrableOn_const (by finiteness)) hint_sq.integrableOn
        measurableSet_Ioo fun u hu ↦ by nlinarith [hhigh u hu]
    have hge : ∫ u in Set.Ioo (7 / 8 : ℝ) 1, (g u - m) ^ 2 ∂ν ≤ ∫ u, (g u - m) ^ 2 ∂ν :=
      setIntegral_le_integral hint_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hpos : 0 < ∫ _u in Set.Ioo (7 / 8 : ℝ) 1, ((3 / 8 : ℝ) ^ 2) ∂ν := by
      rw [setIntegral_const, smul_eq_mul, Measure.real,
        Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      norm_num
    linarith

private lemma not_tendstoInMeasure_zero_of_clt_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY_meas : ∀ n : ℕ, AEMeasurable (Y n) P) {v : ℝ≥0} (hv : v ≠ 0)
    (hclt : TendstoInDistribution Y atTop id (fun _ ↦ P) (gaussianReal 0 v)) :
    ¬ TendstoInMeasure P Y atTop (fun _ ↦ (0 : ℝ)) := by
  intro hY0
  have hdiff : TendstoInMeasure P (fun (n : ℕ) ω ↦ (0 : ℝ) - Y n ω) atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_tendsto_measureReal_lt]
    intro ε hε
    simpa only [zero_sub, sub_zero, abs_neg] using
      (tendstoInMeasure_iff_tendsto_measureReal_lt.mp hY0) ε hε
  have h0_dist : TendstoInDistribution (fun (_ : ℕ) (_ : Ω) ↦ (0 : ℝ)) atTop id
      (fun _ ↦ P) (gaussianReal 0 v) :=
    (tendstoInDistribution_iff_of_tendstoInMeasure_sub (fun _ ↦ aemeasurable_const) hY_meas
      hdiff).mpr hclt
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub hv
    (fun _ ↦ aemeasurable_const) ⟨aemeasurable_id, Measure.map_id⟩).mp h0_dist
  have hsSup_eq : sSup (Set.range fun x : ℝ ↦
      |P.real {ω : Ω | (0 : ℝ) ≤ x} - cdf (gaussianReal 0 v) x|) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hpolya
  have hbdd : BddAbove (Set.range fun x : ℝ ↦
      |P.real {ω : Ω | (0 : ℝ) ≤ x} - cdf (gaussianReal 0 v) x|) :=
    ⟨2, by
      rintro _ ⟨x, rfl⟩
      have h1 : 0 ≤ P.real {ω : Ω | (0 : ℝ) ≤ x} ∧ P.real {ω : Ω | (0 : ℝ) ≤ x} ≤ 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩
      have h2 := (isCdf_cdf (gaussianReal 0 v)).mem_Icc x
      exact abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2],
        by linarith [h1.1, h1.2, h2.1, h2.2]⟩⟩
  have hpt (x : ℝ) : P.real {ω : Ω | (0 : ℝ) ≤ x} = cdf (gaussianReal 0 v) x :=
    sub_eq_zero.mp (abs_nonpos_iff.mp ((le_ciSup hbdd x).trans_eq hsSup_eq))
  let L : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
  have hL_nn : 0 ≤ L := by positivity
  let δ : ℝ := 1 / (2 * (L + 1))
  have hδ_pos : 0 < δ := by positivity
  have h_at_0 : cdf (gaussianReal 0 v) 0 = 1 := by simpa using (hpt 0).symm
  have h_at_neg : cdf (gaussianReal 0 v) (-δ) = 0 := by
    have hnot : ¬ ((0 : ℝ) ≤ -δ) := by linarith
    simpa [hnot] using (hpt (-δ)).symm
  have hlip := abs_cdf_gaussianReal_sub_le 0 hv 0 (-δ)
  rw [h_at_0, h_at_neg, sub_zero, abs_one, sub_neg_eq_add, zero_add, abs_of_pos hδ_pos] at hlip
  have hlt1 : L * δ < 1 := by
    dsimp only [δ]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

private lemma exists_ar1_zero_uniform_smix_counterexample_base :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℤ → Ω → ℝ) (F : ℝ → ℝ) (δ : ℕ → ℝ),
      IsIntStationary X P ∧
        AEMeasurable (X 0) P ∧
        (∀ x, P.real {ω | X 0 ω ≤ x} = F x) ∧
        IsCdf F ∧
        IsLowerMomentCdf 2 F ∧
        (∀ x y : ℝ, |F x - F y| ≤ (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ)) ∧
        IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(8 / (1 : ℝ)))) δ ∧
        (δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ)) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, genInvCdf F u = 2 * u - 1) ∧
        (∀ {h : ℝ → ℝ}, Measurable h → (∀ x y : ℝ, |h x - h y| ≤ |x - y|) →
          ∀ {Lseq : ℕ → Ω → ℝ},
          TendstoInMeasure P
            (fun (n : ℕ) ω ↦ Lseq n ω - (-√(n : ℝ) * ((n : ℝ)⁻¹ *
              (∑ k ∈ Finset.range n, h (X ((k : ℤ) + 1) ω)) - ∫ ω', h (X 0 ω') ∂P)))
            atTop (fun _ ↦ (0 : ℝ)) →
          MemLp (fun ω ↦ h (X 0 ω)) 2 P →
          0 < Var[fun ω ↦ h (X 0 ω); P] →
          ¬ TendstoInMeasure P
            (fun (n : ℕ) ω ↦ Lseq n ω - √(n : ℝ) * ((n : ℝ)⁻¹ *
              (∑ k ∈ Finset.range n, h (X ((k : ℤ) + 1) ω)) - ∫ ω', h (X 0 ω') ∂P))
            atTop (fun _ ↦ (0 : ℝ))) := by
  let U₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have : IsProbabilityMeasure U₁ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  set P : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ ↦ U₁)
  let ε : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ ω t
  let X : ℤ → (ℤ → ℝ) → ℝ := ar1Process 0 ε
  let F : ℝ → ℝ := cdf (P.map (X 0))
  let δ : ℕ → ℝ := fun m ↦
    (0 : ℝ) ^ (2 * (m + 1)) / ((m : ℝ) ^ (-(8 : ℝ))) ^ 2 * (Var[ε 0; P] / (1 - 0 ^ 2))
  have hmeas : ∀ t : ℤ, Measurable (ε t) := fun t ↦ measurable_pi_apply t
  have hindep : iIndepFun ε P := TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ U₁)
  have hmap : ∀ t : ℤ, P.map (ε t) = U₁ :=
    fun t ↦ (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ U₁) t).map_eq
  have hident : ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P :=
    fun t ↦ ⟨(hmeas t).aemeasurable, (hmeas 0).aemeasurable, by rw [hmap t, hmap 0]⟩
  have hae_abs : ∀ᵐ ω ∂P, |ε 0 ω| ≤ 1 := by
    have hmem : ∀ᵐ x ∂(P.map (ε 0)), x ∈ Set.Ioc (-1 : ℝ) 1 :=
      (hmap 0).symm ▸ TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    filter_upwards [(ae_map_iff (hmeas 0).aemeasurable measurableSet_Ioc).mp hmem] with ω hω
    exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
  have hmean0 : ∫ ω, ε 0 ω ∂P = 0 := by
    have hi : ∫ x, x ∂(P.map (ε 0)) = ∫ ω, ε 0 ω ∂P :=
      integral_map (hmeas 0).aemeasurable aestronglyMeasurable_id
    rw [hmap 0, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)] at hi
    simpa using hi.symm
  have hmem2 : MemLp (ε 0) 2 P :=
    MemLp.of_bound (hmeas 0).aestronglyMeasurable 1 (by simpa [Real.norm_eq_abs] using hae_abs)
  have hmem3 : MemLp (ε 0) (ENNReal.ofReal 3) P :=
    MemLp.of_bound (hmeas 0).aestronglyMeasurable 1 (by simpa [Real.norm_eq_abs] using hae_abs)
  have hX_eq : ∀ t ω, X t ω = ε t ω := fun t ω ↦ by
    dsimp only [X]; rw [ar1Process_apply, tsum_eq_single 0]
    · simp
    · intro k hk; simp [zero_pow hk]
  have hstat := isIntStationary_ar1Process (φ := 0) hmeas hindep hident
  have hX0_aem : AEMeasurable (X 0) P := (measurable_ar1Process hmeas 0).aemeasurable
  have hFX : ∀ x, P.real {ω | X 0 ω ≤ x} = F x := fun x ↦ (Measure.cdf_map P (X 0) hX0_aem x).symm
  have hF_cdf : IsCdf F := isCdf_cdf _
  have hF_aff : ∀ x ∈ Set.Icc (-1 : ℝ) 1, F x = (x + 1) / 2 := fun x hx ↦ by
    dsimp only [F]
    rw [show X 0 = ε 0 from funext (hX_eq 0), hmap 0,
      TauCeti.Probability.cdf_uniformMeasure (by norm_num) x]
    split_ifs with h1 h2
    · rw [le_antisymm h1 hx.1]; ring
    · rw [le_antisymm hx.2 h2]; ring
    · ring
  have hq_eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, genInvCdf F u = 2 * u - 1 :=
    fun _ hu ↦ genInvCdf_eq_two_mul_sub_one_smix hF_cdf hF_aff hu
  have hF2 : IsLowerMomentCdf 2 F := isLowerMomentCdf_iff.mpr ⟨hF_cdf,
    (integrableOn_const (C := (1 : ℝ))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
      (((measurable_genInvCdf hF_cdf).neg.max measurable_const).pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ by
        rw [hq_eq u hu, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hle1 : max (-(2 * u - 1)) 0 ≤ 1 := max_le (by linarith [hu.1]) zero_le_one
        nlinarith [le_max_right (-(2 * u - 1)) 0]))⟩
  have hholder : ∀ x y : ℝ, |F x - F y| ≤ (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ) := fun x y ↦ by
    rw [Real.rpow_one]; exact abs_cdf_ar1Process_uniform_sub_le (by norm_num) hmeas hindep hmap x y
  have hmix_s : IsSMixingWith X P (fun m ↦ (m : ℝ) ^ (-(8 / (1 : ℝ)))) δ := by
    simpa only [div_one] using
      isSMixingWith_ar1Process_rpow (φ := 0) (by norm_num) hmeas hindep hident hmean0 hmem2
        (by norm_num : (0 : ℝ) < 8)
  have hδ_O : δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ) :=
    isBigO_ar1_sMixingDelta_rpow (φ := 0) (by norm_num) 8 (Var[ε 0; P] / (1 - 0 ^ 2)) 8
  have hnt : Nontrivial (ℤ → ℝ) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ zero_ne_one (congrFun h 0)⟩
  refine ⟨ℤ → ℝ, inferInstance, hnt, P, inferInstance, X, F, δ, hstat, hX0_aem, hFX, hF_cdf, hF2,
    hholder, hmix_s, hδ_O, hq_eq, fun {h} hh_meas hh_lip {Lseq} hcorr hLp2_0 hvar_pos hwrong ↦ ?_⟩
  let Yseq : ℕ → (ℤ → ℝ) → ℝ := fun n ω ↦
    √(n : ℝ) * ((n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, h (X ((k : ℤ) + 1) ω)) - ∫ ω', h (X 0 ω') ∂P)
  have h2Y : TendstoInMeasure P (fun (n : ℕ) ω ↦ 2 * Yseq n ω) atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_eventually_eq_smix
      (Eventually.of_forall fun n ω ↦ by dsimp only [Yseq]; ring)
      (tendstoInMeasure_sub_zero_smix hcorr hwrong)
  have hY0 : TendstoInMeasure P Yseq atTop (fun _ ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_tendsto_measureReal_lt] at h2Y ⊢
    intro η hη
    refine (h2Y (2 * η) (by positivity)).congr fun n ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, sub_zero, abs_mul, abs_two]
    exact ⟨fun h1 ↦ by linarith, fun h1 ↦ by linarith⟩
  let Zproc : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ h (X t ω)
  have hZ_stat : IsIntStationary Zproc P := hstat.comp_measurable hh_meas
  have hZ_indep : iIndepFun Zproc P := by
    rw [show Zproc = fun t ↦ h ∘ ε t from funext fun t ↦ funext fun ω ↦ by simp [Zproc, hX_eq]]
    exact hindep.comp (fun _ ↦ h) (fun _ ↦ hh_meas)
  have hZ_ident : ∀ t : ℤ, IdentDistrib (Zproc t) (Zproc 0) P P := fun t ↦ by
    have hm : ∀ s : ℤ, Measurable (Zproc s) := fun s ↦ hh_meas.comp (measurable_ar1Process hmeas s)
    refine ⟨(hm t).aemeasurable, (hm 0).aemeasurable, ?_⟩
    have hs : ∀ s : ℤ, P.map (Zproc s) = U₁.map h := fun s ↦ by
      rw [show Zproc s = h ∘ ε s from funext fun ω ↦ by simp [Zproc, hX_eq],
        ← Measure.map_map hh_meas (hmeas s), hmap s]
    rw [hs t, hs 0]
  have hZ_Lp2 : ∀ t : ℤ, MemLp (Zproc t) 2 P := fun t ↦ (hZ_ident t).memLp_iff.mpr hLp2_0
  let Zc : ℤ → (ℤ → ℝ) → ℝ := fun t ω ↦ Zproc t ω - ∫ ω', Zproc 0 ω' ∂P
  have hZc_wn : IsWhiteNoise Zc (Var[Zproc 0; P]) P := by
    refine ⟨fun t ↦ (hZ_Lp2 t).sub (memLp_const _),
      fun t ↦ by
        rw [integral_sub ((hZ_Lp2 t).integrable one_le_two) (integrable_const _),
          (hZ_ident t).integral_eq, integral_const, probReal_univ, one_smul, sub_self],
      fun t ↦ by
        rw [variance_sub_const (hZ_Lp2 t).aestronglyMeasurable, (hZ_ident t).variance_eq],
      fun t s hts ↦ ((hZ_indep.indepFun hts).comp (measurable_sub_const _)
        (measurable_sub_const _)).covariance_eq_zero ((hZ_Lp2 t).sub (memLp_const _))
        ((hZ_Lp2 s).sub (memLp_const _))⟩
  have hlrv_eq : longRunVariance Zproc P = Var[Zproc 0; P] := by
    rw [← (hZ_stat.isWeaklyStationary (hZ_Lp2 0)).longRunVariance_sub_mean]
    exact hZc_wn.longRunVariance_eq
  have hfam3 := isMMixingFamily_causalLinearProcess_pow (p := 3) (by norm_num : (2 : ℝ) ≤ 3)
    (by norm_num : |(0 : ℝ)| < 1) hmeas hindep hident hmean0 hmem3
  rw [← ar1Process_eq_causalLinearProcess] at hfam3
  have hZ_mix3 := hfam3.isMMixingWith.comp_lipschitz_one hh_lip
  have hϱ_O := isBigO_ar1_mMixingRate_rpow (φ := 0) (by norm_num)
    (eLpNorm (ε 0) (ENNReal.ofReal 3) P).toReal 2
  have hclt := hZ_stat.tendstoInDistribution_sqrt_mul_avg_sub_of_isMMixingWith hZ_mix3
    (by norm_num) (by norm_num) hϱ_O ⟨aemeasurable_id, Measure.map_id⟩
  simp_rw [sum_Icc_one_natCast_eq_sum_range_smix] at hclt
  have hv_ne : (longRunVariance Zproc P).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (hlrv_eq.symm ▸ hvar_pos)).ne'
  have hY_meas : ∀ n : ℕ, AEMeasurable (Yseq n) P := fun n ↦
    (measurable_const.mul ((measurable_const.mul
      (Finset.measurable_sum (Finset.range n) fun k _ ↦
        hh_meas.comp (measurable_ar1Process hmeas ((k : ℤ) + 1)))).sub_const _)).aemeasurable
  exact not_tendstoInMeasure_zero_of_clt_gaussian hY_meas hv_ne hclt hY0

/-- Counterexample refuting the un-negated lower-layer $S$-mixing equation: there exists a
`[Nontrivial]` probability space and a strictly stationary $S$-mixing process satisfying all
hypotheses for `p = 1 / 2`, `θ = 1`, `c = 1 / 2`, `A = 8` for which the un-negated difference
does not converge in probability to `0`. -/
theorem cor_smix_2_sign_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℤ → Ω → ℝ) (F : ℝ → ℝ) (δ : ℕ → ℝ),
      IsIntStationary X P ∧
        (∀ x, P.real {ω | X 0 ω ≤ x} = F x) ∧
        IsLowerMomentCdf 1 F ∧
        (∀ x y : ℝ, |F x - F y| ≤ (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ)) ∧
        IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(8 / (1 : ℝ)))) δ ∧
        (δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ)) ∧
        ContinuousAt (genInvCdf F) (1 / 2) ∧
        ¬ TendstoInMeasure P
          (fun (n : ℕ) ω ↦ √(n : ℝ) *
              (lowerLayerInt (tsEmpiricalCdf X n ω) (1 / 2) - lowerLayerInt F (1 / 2)) -
            √(n : ℝ) * ((n : ℝ)⁻¹ *
              (∑ k ∈ Finset.range n, lowerExcessRV F (1 / 2) (X ((k : ℤ) + 1) ω)) -
                ∫ ω', lowerExcessRV F (1 / 2) (X 0 ω') ∂P)) atTop (fun _ ↦ (0 : ℝ)) := by
  obtain ⟨Ω, _, hnt, P, _, X, F, δ, hstat, hX0_aem, hFX, hF_cdf, hF2, hholder, hmix_s, hδ_O,
    hq_eq, hrefute⟩ := exists_ar1_zero_uniform_smix_counterexample_base
  have hF1 : IsLowerMomentCdf 1 F := hF2.to_one
  have hcont : ContinuousAt (genInvCdf F) (1 / 2) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.congr
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
        fun u hu ↦ (hq_eq u hu).symm)
  have hcorr := sqrt_mul_lowerLayerInt_tsEmpiricalCdf_tendstoInMeasure zero_lt_one (by norm_num)
    (by norm_num) hstat hFX hF1 hholder hmix_s hδ_O ⟨by norm_num, by norm_num⟩ hcont
  have hvar_pos : 0 < Var[fun ω ↦ lowerExcessRV F (1 / 2) (X 0 ω); P] := by
    rw [hF2.variance_lowerExcessRV_eq_variance_genInvCdf hX0_aem hFX]
    refine variance_pos_on_Ioo_zero_one
      (MemLp.of_bound (((measurable_const.sub (measurable_genInvCdf hF_cdf)).max
        measurable_const).aestronglyMeasurable) 1
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u hu ↦ by
          rw [hq_eq u hu, hq_eq (1 / 2) ⟨by norm_num, by norm_num⟩, Real.norm_eq_abs,
            abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [hu.1]) zero_le_one)))
      (fun u hu ↦ by
        rw [hq_eq u ⟨hu.1, hu.2.trans (by norm_num)⟩, hq_eq (1 / 2) ⟨by norm_num, by norm_num⟩]
        exact le_trans (by linarith [hu.2]) (le_max_left _ _))
      (fun u hu ↦ by
        rw [hq_eq u ⟨(by norm_num : (0 : ℝ) < 7 / 8).trans hu.1, hu.2⟩,
          hq_eq (1 / 2) ⟨by norm_num, by norm_num⟩, max_eq_right (by linarith [hu.1])])
  exact ⟨Ω, inferInstance, hnt, P, inferInstance, X, F, δ, hstat, hFX, hF1, hholder, hmix_s,
    hδ_O, hcont, hrefute (measurable_lowerExcessRV F (1 / 2)) (abs_lowerExcessRV_sub_le F (1 / 2))
      hcorr (hF2.memLp_two_lowerExcessRV hX0_aem hFX) hvar_pos⟩

/-- Counterexample refuting the un-negated middle-layer $S$-mixing equation: there exists a
`[Nontrivial]` probability space and a strictly stationary $S$-mixing process satisfying all
hypotheses for `p₁ = 1 / 4`, `p₂ = 3 / 4`, `θ = 1`, `c = 1 / 2`, `A = 8` for which the un-negated
difference does not converge in probability to `0`. -/
theorem cor_smix_3_sign_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (X : ℤ → Ω → ℝ) (F : ℝ → ℝ) (δ : ℕ → ℝ),
      IsIntStationary X P ∧
        (∀ x, P.real {ω | X 0 ω ≤ x} = F x) ∧
        (∀ x y : ℝ, |F x - F y| ≤ (1 / 2 : ℝ) * |x - y| ^ (1 : ℝ)) ∧
        IsSMixingWith X P (fun m : ℕ ↦ (m : ℝ) ^ (-(8 / (1 : ℝ)))) δ ∧
        (δ =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (-8 : ℝ)) ∧
        ContinuousAt (genInvCdf F) (1 / 4) ∧
        ContinuousAt (genInvCdf F) (3 / 4) ∧
        ¬ TendstoInMeasure P
          (fun (n : ℕ) ω ↦ √(n : ℝ) *
              (middleLayerInt (tsEmpiricalCdf X n ω) (1 / 4) (3 / 4) -
                middleLayerInt F (1 / 4) (3 / 4)) -
            √(n : ℝ) * ((n : ℝ)⁻¹ *
              (∑ k ∈ Finset.range n,
                middleExcessRV F (1 / 4) (3 / 4) (X ((k : ℤ) + 1) ω)) -
                ∫ ω', middleExcessRV F (1 / 4) (3 / 4) (X 0 ω') ∂P)) atTop (fun _ ↦ (0 : ℝ)) := by
  obtain ⟨Ω, _, hnt, P, _, X, F, δ, hstat, hX0_aem, hFX, hF_cdf, _, hholder, hmix_s, hδ_O,
    hq_eq, hrefute⟩ := exists_ar1_zero_uniform_smix_counterexample_base
  have hcont1 : ContinuousAt (genInvCdf F) (1 / 4) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.congr
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
        fun u hu ↦ (hq_eq u hu).symm)
  have hcont2 : ContinuousAt (genInvCdf F) (3 / 4) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousAt.congr
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num))
        fun u hu ↦ (hq_eq u hu).symm)
  have hcorr := sqrt_mul_middleLayerInt_tsEmpiricalCdf_tendstoInMeasure zero_lt_one (by norm_num)
    (by norm_num) hstat hFX hholder hmix_s hδ_O (by norm_num) (by norm_num) (by norm_num)
    hcont1 hcont2
  have hvar_pos : 0 < Var[fun ω ↦ middleExcessRV F (1 / 4) (3 / 4) (X 0 ω); P] := by
    rw [variance_middleExcessRV_eq_variance_genInvCdf hF_cdf hX0_aem hFX]
    refine variance_pos_on_Ioo_zero_one
      (MemLp.of_bound (((measurable_middleExcessRV F (1 / 4) (3 / 4)).comp
        (measurable_genInvCdf hF_cdf)).aestronglyMeasurable) 1
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun u _ ↦ by
          have hmem := middleExcessRV_mem_Icc (p₁ := 1 / 4) (p₂ := 3 / 4) hF_cdf (by norm_num)
            (by norm_num) (by norm_num) (genInvCdf F u)
          rw [hq_eq (1 / 4) ⟨by norm_num, by norm_num⟩,
            hq_eq (3 / 4) ⟨by norm_num, by norm_num⟩] at hmem
          rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
          linarith [hmem.2])))
      (fun u hu ↦ by
        rw [middleExcessRV_apply, hq_eq u ⟨hu.1, hu.2.trans (by norm_num)⟩,
          hq_eq (1 / 4) ⟨by norm_num, by norm_num⟩, hq_eq (3 / 4) ⟨by norm_num, by norm_num⟩,
          max_eq_left (by linarith [hu.2]), max_eq_left (by linarith [hu.2])]
        norm_num)
      (fun u hu ↦ by
        rw [middleExcessRV_apply, hq_eq u ⟨(by norm_num : (0 : ℝ) < 7 / 8).trans hu.1, hu.2⟩,
          hq_eq (1 / 4) ⟨by norm_num, by norm_num⟩, hq_eq (3 / 4) ⟨by norm_num, by norm_num⟩,
          max_eq_right (by linarith [hu.1]), max_eq_right (by linarith [hu.1])]
        norm_num)
  exact ⟨Ω, inferInstance, hnt, P, inferInstance, X, F, δ, hstat, hFX, hholder, hmix_s, hδ_O,
    hcont1, hcont2, hrefute (measurable_middleExcessRV F (1 / 4) (3 / 4))
      (abs_middleExcessRV_sub_le F (hF_cdf.genInvCdf_mono (by norm_num) (by norm_num)
        (by norm_num))) hcorr
      (memLp_middleExcessRV hF_cdf hX0_aem (by norm_num) (by norm_num) (by norm_num) 2) hvar_pos⟩

end SignCounterexamples

end Papers.arxiv_2501_17722
