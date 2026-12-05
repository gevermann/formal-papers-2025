module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.BiasReducedVariance
public import Papers.arxiv_2511_16389.SingleBandwidthSpecializations

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.Independence.Integration

/-!
# Asymptotic Normality Constants and Oracle Moment Helpers

This module provides the limiting variance and bias constants (`asymNormVarFactor`,
`asymNormBiasCoeff`) and the oracle row-sum variance, second-order radial Taylor remainder,
and fourth-moment Lyapunov convergence lemmas used in the proof of Theorem 3.9
(`TheoAsymNorm`, labeled Theorem 3.8 in Appendix A.3) from Birke and Greger (`arXiv:2511.16389v1`).

## Main declarations

- `Papers.«arxiv-2511.16389».asymNormVarFactor`: limiting Gaussian variance parameter $\Gamma$.
- `Papers.«arxiv-2511.16389».asymNormBiasCoeff`: leading quadratic bandwidth bias coefficient
  $S(\chi, \Phi)$.
- `Papers.«arxiv-2511.16389».oracleRowWeight`: deterministic-denominator oracle row weight.
- `Papers.«arxiv-2511.16389».oracle_row_variance_tendsto`: convergence of the normalized oracle
  row variance to $\Gamma$.
- `Papers.«arxiv-2511.16389».oracle_row_lyapunov_tendsto`: Lyapunov $\delta = 2$ fourth-moment
  convergence to $0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Asymptotic Variance and Bias Constants -/

section Constants

/-- Limiting Gaussian variance factor
$\Gamma = \frac{1}{M_{1,\chi}^2} \sum_{i_1, i_2 = 1}^B g_{i_1} g_{i_2} \tau_{0,\chi}(1 / C_{i_1})
M_{2, i_1, i_2, \chi}^{\mathrm{corr}}$ in Theorem 3.9 (`TheoAsymNorm`). -/
@[expose] noncomputable def asymNormVarFactor {B : ℕ} (K τ₀ : ℝ → ℝ) (C g : Fin B → ℝ) : ℝ :=
  (kernelMomentOne K τ₀)⁻¹ ^ 2 *
    ∑ i₁ : Fin B, ∑ i₂ : Fin B,
      g i₁ * g i₂ * τ₀ ((C i₁)⁻¹) * kernelCrossMomentTwo K τ₀ (C i₁) (C i₂)

/-- Unfolding lemma for `asymNormVarFactor`. -/
theorem asymNormVarFactor_def {B : ℕ} (K τ₀ : ℝ → ℝ) (C g : Fin B → ℝ) :
    asymNormVarFactor K τ₀ C g =
      (kernelMomentOne K τ₀)⁻¹ ^ 2 *
        ∑ i₁ : Fin B, ∑ i₂ : Fin B,
          g i₁ * g i₂ * τ₀ ((C i₁)⁻¹) * kernelCrossMomentTwo K τ₀ (C i₁) (C i₂) := rfl

/-- Pointwise evaluation of `asymNormVarFactor`. -/
@[simp, grind =]
theorem asymNormVarFactor_apply {B : ℕ} (K τ₀ : ℝ → ℝ) (C g : Fin B → ℝ) :
    asymNormVarFactor K τ₀ C g =
      (kernelMomentOne K τ₀)⁻¹ ^ 2 *
        ∑ i₁ : Fin B, ∑ i₂ : Fin B,
          g i₁ * g i₂ * τ₀ ((C i₁)⁻¹) * kernelCrossMomentTwo K τ₀ (C i₁) (C i₂) := rfl

/-- Leading quadratic bandwidth bias coefficient
$S(\chi, \Phi) = \frac{1}{2} \sum_{i=1}^B g_i C_i^2 \varphi''_{\Phi,\chi}(0)
\frac{M_{3,\chi}^{\mathrm{corr}}}{M_{1,\chi}}$ from Theorems 3.3 and 3.9. -/
@[expose] noncomputable def asymNormBiasCoeff {B : ℕ} (K τ₀ : ℝ → ℝ) (C g : Fin B → ℝ)
    (φ''₀ : ℝ) : ℝ :=
  (1 / 2) * (∑ i : Fin B, g i * C i ^ 2) * φ''₀ *
    (kernelMomentThree K τ₀ / kernelMomentOne K τ₀)

/-- Unfolding lemma for `asymNormBiasCoeff`. -/
theorem asymNormBiasCoeff_def {B : ℕ} (K τ₀ : ℝ → ℝ) (C g : Fin B → ℝ) (φ''₀ : ℝ) :
    asymNormBiasCoeff K τ₀ C g φ''₀ =
      (1 / 2) * (∑ i : Fin B, g i * C i ^ 2) * φ''₀ *
        (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) := rfl

/-- Pointwise evaluation of `asymNormBiasCoeff`. -/
@[simp, grind =]
theorem asymNormBiasCoeff_apply {B : ℕ} (K τ₀ : ℝ → ℝ) (C g : Fin B → ℝ) (φ''₀ : ℝ) :
    asymNormBiasCoeff K τ₀ C g φ''₀ =
      (1 / 2) * (∑ i : Fin B, g i * C i ^ 2) * φ''₀ *
        (kernelMomentThree K τ₀ / kernelMomentOne K τ₀) := rfl

/-- Deterministic-denominator oracle row kernel weight
$W_n(x) = \sum_{i=1}^B g_i K(\|x - \chi\| / (C_i h_0(n))) / \mu_{K,n,i}$. -/
@[expose] noncomputable def oracleRowWeight {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (μK : Fin B → ℝ) (h : ℝ) (χ x : E) : ℝ :=
  ∑ i : Fin B, g i * (K (‖x - χ‖ / (C i * h)) / μK i)

/-- Unfolding lemma for `oracleRowWeight`. -/
theorem oracleRowWeight_def {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (μK : Fin B → ℝ) (h : ℝ) (χ : E) :
    oracleRowWeight K C g μK h χ = fun x ↦
      ∑ i : Fin B, g i * (K (‖x - χ‖ / (C i * h)) / μK i) := rfl

/-- Pointwise evaluation of `oracleRowWeight`. -/
@[simp, grind =]
theorem oracleRowWeight_apply {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (μK : Fin B → ℝ) (h : ℝ) (χ x : E) :
    oracleRowWeight K C g μK h χ x =
      ∑ i : Fin B, g i * (K (‖x - χ‖ / (C i * h)) / μK i) := rfl

end Constants

/-! ### 2. Oracle Moment, Taylor, Variance, and Lyapunov Convergence Lemmas -/

section Helpers

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Chebyshev tail bound in `Measure.real` for an $L^2$ random variable. -/
theorem measureReal_abs_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |Z ω|} ≤ ε⁻¹ ^ 2 * ∫ ω, Z ω ^ 2 ∂P := by
  have hs : NullMeasurableSet {ω | ε ≤ |Z ω|} P :=
    (continuous_abs.measurable.comp_aemeasurable hZ.aemeasurable).nullMeasurable
      measurableSet_Ici
  have h1 : ε ^ 2 * P.real {ω | ε ≤ |Z ω|} ≤ ∫ ω, Z ω ^ 2 ∂P := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator₀ hs]
    refine integral_mono_ae ((integrable_const (ε ^ 2)).indicator₀ hs) hZ.integrable_sq ?_
    filter_upwards with ω
    by_cases hω : ω ∈ {ω | ε ≤ |Z ω|}
    · rw [Set.indicator_of_mem hω, ← sq_abs (Z ω)]; exact pow_le_pow_left₀ hε.le hω 2
    · rw [Set.indicator_of_notMem hω]; exact sq_nonneg _
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀' (sq_pos_of_pos hε)]
  exact h1

/-- Fourth central moment inequality `∫ |Z - 𝔼 Z|^4 ≤ 16 ∫ |Z|^4` for `Z ∈ L^4(P)`. -/
lemma integral_sub_mean_pow_four_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 4 P) :
    ∫ ω, |Z ω - ∫ ω', Z ω' ∂P| ^ 4 ∂P ≤ 16 * ∫ ω, |Z ω| ^ 4 ∂P := by
  have hZ2 : MemLp Z 2 P := hZ.mono_exponent (by norm_num)
  have hZ1 : Integrable Z P := hZ2.integrable one_le_two
  have hZ4_int : Integrable (fun ω ↦ |Z ω| ^ 4) P := by
    simpa [Real.rpow_natCast] using hZ.integrable_norm_rpow (by norm_num) (by norm_num)
  have hZ2_sq_int : Integrable (fun ω ↦ (Z ω ^ 2) ^ 2) P :=
    hZ4_int.congr (.of_forall fun ω ↦ by dsimp only; rw [← sq_abs (Z ω)]; ring)
  have hZ2_lp2 : MemLp (fun ω ↦ Z ω ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq (hZ2.aestronglyMeasurable.pow 2)).mpr hZ2_sq_int
  have h1_lp2 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hcs1 := integral_mul_norm_le_Lp_mul_Lq hpq (h2 ▸ hZ2) (h2 ▸ h1_lp2)
  have hcs2 := integral_mul_norm_le_Lp_mul_Lq hpq (h2 ▸ hZ2_lp2) (h2 ▸ h1_lp2)
  simp only [Real.norm_eq_abs, Real.rpow_two, one_pow, abs_one, mul_one, integral_const,
    probReal_univ, smul_eq_mul, Real.one_rpow, sq_abs] at hcs1 hcs2
  have hsq_abs : ∀ x : ℝ, |x ^ 2| = x ^ 2 := fun x ↦ abs_of_nonneg (sq_nonneg x)
  simp only [hsq_abs] at hcs2
  have hmean_pow4 : |∫ ω', Z ω' ∂P| ^ 4 ≤ ∫ ω', |Z ω'| ^ 4 ∂P := by
    have h1 : |∫ ω', Z ω' ∂P| ≤ ∫ ω', |Z ω'| ∂P := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm Z
    have h2' : (∫ ω', |Z ω'| ∂P) ^ 2 ≤ ∫ ω', Z ω' ^ 2 ∂P := by
      calc (∫ ω', |Z ω'| ∂P) ^ 2 ≤ ((∫ ω', Z ω' ^ 2 ∂P) ^ ((1 : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _) hcs1 2
        _ = ∫ ω', Z ω' ^ 2 ∂P := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
            norm_num
    have h3 : (∫ ω', Z ω' ^ 2 ∂P) ^ 2 ≤ ∫ ω', |Z ω'| ^ 4 ∂P := by
      calc (∫ ω', Z ω' ^ 2 ∂P) ^ 2 ≤ ((∫ ω', (Z ω' ^ 2) ^ 2 ∂P) ^ ((1 : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hcs2 2
        _ = ∫ ω', |Z ω'| ^ 4 ∂P := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
            norm_num
            exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [← sq_abs (Z ω)]; ring)
    calc |∫ ω', Z ω' ∂P| ^ 4 ≤ (∫ ω', |Z ω'| ∂P) ^ 4 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 4
      _ = ((∫ ω', |Z ω'| ∂P) ^ 2) ^ 2 := by ring
      _ ≤ (∫ ω', Z ω' ^ 2 ∂P) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h2' 2
      _ ≤ ∫ ω', |Z ω'| ^ 4 ∂P := h3
  set μ : ℝ := ∫ ω', Z ω' ∂P
  have hsub4_int : Integrable (fun ω ↦ |Z ω - μ| ^ 4) P := by
    have hsub4 : MemLp (fun ω ↦ Z ω - μ) 4 P := hZ.sub (memLp_const μ)
    simpa [Real.rpow_natCast] using hsub4.integrable_norm_rpow (by norm_num) (by norm_num)
  calc ∫ ω, |Z ω - μ| ^ 4 ∂P ≤ ∫ ω, 8 * (|Z ω| ^ 4 + |μ| ^ 4) ∂P := by
        refine integral_mono hsub4_int ((hZ4_int.add (integrable_const _)).const_mul 8) fun ω ↦ ?_
        have htri : |Z ω - μ| ≤ |Z ω| + |μ| := by
          simpa using abs_sub_le (Z ω) 0 μ
        have hsq : |Z ω - μ| ^ 2 ≤ 2 * (|Z ω| ^ 2 + |μ| ^ 2) := by
          nlinarith [abs_nonneg (Z ω - μ), abs_nonneg (Z ω), abs_nonneg μ,
            sq_nonneg (|Z ω| - |μ|)]
        nlinarith [sq_nonneg (|Z ω - μ| ^ 2), sq_nonneg (|Z ω| ^ 2 - |μ| ^ 2)]
    _ = 8 * ((∫ ω, |Z ω| ^ 4 ∂P) + |μ| ^ 4) := by
        rw [integral_const_mul, integral_add hZ4_int (integrable_const _), integral_const,
          probReal_univ, one_smul]
    _ ≤ 16 * ∫ ω, |Z ω| ^ 4 ∂P := by linarith

/-- Measurability of `oracleRowWeight`. -/
theorem measurable_oracleRowWeight {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {K : ℝ → ℝ} (hK : Measurable K)
    (C g μK : Fin B → ℝ) (h : ℝ) (χ : E) :
    Measurable (oracleRowWeight K C g μK h χ) := by
  rw [oracleRowWeight_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_
  exact (hK.comp (((continuous_sub_right χ).norm.measurable).div_const _)).div_const _

/-- Support vanishing of `oracleRowWeight` outside the largest ball `‖x - χ‖ ≤ Cmax * h`. -/
theorem oracleRowWeight_eq_zero_of_gt {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C : Fin B → ℝ} (hC : ∀ i, 0 < C i)
    (g μK : Fin B → ℝ) {h Cmax : ℝ} (hh : 0 < h) (hCmax : ∀ i, C i ≤ Cmax) (χ x : E)
    (hgt : Cmax * h < ‖x - χ‖) :
    oracleRowWeight K C g μK h χ x = 0 := by
  rw [oracleRowWeight_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : 1 < ‖x - χ‖ / (C i * h) := by
    rw [one_lt_div (mul_pos (hC i) hh)]
    exact (mul_le_mul_of_nonneg_right (hCmax i) hh.le).trans_lt hgt
  rw [hK.1 _ fun hm ↦ h1.not_ge hm.2, zero_div, mul_zero]

/-- Pointwise upper bound on `|oracleRowWeight K C g μK h χ x|`. -/
theorem abs_oracleRowWeight_le {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C : Fin B → ℝ}
    (g : Fin B → ℝ) {L : ℝ} (hL : 0 < L)
    {μK : Fin B → ℝ} (hμK : ∀ i, K 1 * L ≤ μK i) (h : ℝ) (χ x : E) :
    |oracleRowWeight K C g μK h χ x| ≤ (∑ i : Fin B, |g i|) * (K 0 / (K 1 * L)) := by
  rw [oracleRowWeight_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hK1L : 0 < K 1 * L := mul_pos hK.2.2.1 hL
  have hμi : 0 < μK i := hK1L.trans_le (hμK i)
  rw [abs_mul, abs_of_nonneg (div_nonneg (hK.nonneg _) hμi.le)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ hK.pos_zero.le (hK.le_zero _) hK1L (hμK i)) (abs_nonneg _)

/-- Rescaling `BandwidthSmallBallCond` by a constant `c ≥ 1`. -/
theorem bandwidthSmallBallCond_mul_const {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} {χ : E}
    {h : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h) {c : ℝ} (hc : 1 ≤ c) :
    BandwidthSmallBallCond P X₀ χ (fun n ↦ c * h n) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  refine ⟨fun n ↦ mul_pos hc_pos (hb.1 n), ?_, hb.2.2.1, ?_⟩
  · simpa using tendsto_const_nhds.mul hb.2.1
  · refine tendsto_atTop_mono (fun n ↦ ?_) hb.2.2.2
    refine mul_le_mul_of_nonneg_left (smallBallProb_mono P X₀ χ ?_) (Nat.cast_nonneg n)
    nlinarith [hb.1 n]

private lemma integrable_kernel_mul_kernel {E Ω : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ : Ω → E} (hX₀ : Measurable X₀) {K : ℝ → ℝ} (hK : IsOneSidedKernel K)
    (χ : E) (h₁ h₂ : ℝ) :
    Integrable (fun ω ↦ K (‖X₀ ω - χ‖ / h₁) * K (‖X₀ ω - χ‖ / h₂)) P := by
  have hK1 : Measurable (fun ω ↦ K (‖X₀ ω - χ‖ / h₁)) :=
    hK.measurable.comp ((((continuous_sub_right χ).norm.measurable).comp hX₀).div_const _)
  have hK2 : Measurable (fun ω ↦ K (‖X₀ ω - χ‖ / h₂)) :=
    hK.measurable.comp ((((continuous_sub_right χ).norm.measurable).comp hX₀).div_const _)
  refine Integrable.of_bound (hK1.mul hK2).aestronglyMeasurable (K 0 ^ 2) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _), abs_of_nonneg (hK.nonneg _), sq]
  exact mul_le_mul (hK.le_zero _) (hK.le_zero _) (hK.nonneg _) hK.pos_zero.le

/-- Asymptotic second moment of the oracle row weight `oracleRowWeight` normalized by
`smallBallProb P X₀ χ (h₀ n)`. -/
theorem oracle_kernel_second_moment_tendsto {B : ℕ} (hB : 0 < B) {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} (hX₀ : Measurable X₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C : Fin B → ℝ} (hC : ∀ i, 1 ≤ C i) (g : Fin B → ℝ)
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s))) :
    Tendsto (fun n ↦
      smallBallProb P X₀ χ (h₀ n) *
        ∫ ω, oracleRowWeight K C g
          (fun i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P) (h₀ n) χ (X₀ ω) ^ 2 ∂P)
      atTop (𝓝 (asymNormVarFactor K τ₀ C g)) ∧
    0 ≤ asymNormVarFactor K τ₀ C g := by
  let i₀ : Fin B := ⟨0, hB⟩
  have hC_pos : ∀ i, 0 < C i := fun i ↦ zero_lt_one.trans_le (hC i)
  have hτ_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ τ₀ s := fun s hs ↦
    ge_of_tendsto' (hτ i₀ s hs) fun n ↦ smallBallRatio_nonneg P X₀ χ (C i₀ * h₀ n) s
  have hM1_pos : 0 < kernelMomentOne K τ₀ := kernelMomentOne_pos hK hτ_nn
  let μK : ℕ → Fin B → ℝ := fun n i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P
  have hpair_lim : ∀ i₁ i₂ : Fin B,
      Tendsto (fun n ↦
        smallBallProb P X₀ χ (h₀ n) * (g i₁ * g i₂ / (μK n i₁ * μK n i₂)) *
          ∫ ω, K (‖X₀ ω - χ‖ / (C i₁ * h₀ n)) * K (‖X₀ ω - χ‖ / (C i₂ * h₀ n)) ∂P)
      atTop (𝓝 ((kernelMomentOne K τ₀)⁻¹ ^ 2 *
        (g i₁ * g i₂ * τ₀ ((C i₁)⁻¹) * kernelCrossMomentTwo K τ₀ (C i₁) (C i₂)))) := by
    intro i₁ i₂
    have hinv_mem : (C i₁)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr (hC_pos i₁).le, inv_le_one_of_one_le₀ (hC i₁)⟩
    have hratio1 := hτ i₁ (C i₁)⁻¹ hinv_mem
    have hnum := tendsto_integral_kernel_mul_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK
      (hC_pos i₁) (hC_pos i₂) hb.1 (hτ i₂)
    have hden1 := tendsto_integral_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK
      (bandwidthSmallBallCond_mul_const hb (hC i₁)) (hτ i₁)
    have hden2 := tendsto_integral_kernel_div_smallBallProb (P := P) (χ := χ) hX₀ hK
      (bandwidthSmallBallCond_mul_const hb (hC i₂)) (hτ i₂)
    have hcomb := ((tendsto_const_nhds (x := g i₁ * g i₂)).mul
      (hratio1.mul hnum)).div (hden1.mul hden2) (mul_ne_zero hM1_pos.ne' hM1_pos.ne')
    have hlim_eq : g i₁ * g i₂ * (τ₀ (C i₁)⁻¹ * kernelCrossMomentTwo K τ₀ (C i₁) (C i₂)) /
        (kernelMomentOne K τ₀ * kernelMomentOne K τ₀) =
        (kernelMomentOne K τ₀)⁻¹ ^ 2 *
          (g i₁ * g i₂ * τ₀ (C i₁)⁻¹ * kernelCrossMomentTwo K τ₀ (C i₁) (C i₂)) := by
      rw [div_eq_mul_inv, mul_inv, sq]; ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨_, hL⟩
    have hh₀ : 0 < h₀ n := hb.1 n
    have hLi : ∀ i : Fin B, 0 < smallBallProb P X₀ χ (C i * h₀ n) := fun i ↦
      hL.trans_le (smallBallProb_mono P X₀ χ (by nlinarith [hC i]))
    have hμi : ∀ i : Fin B, 0 < μK n i := fun i ↦
      (mul_pos hK.2.2.1 (hLi i)).trans_le
        (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK (mul_pos (hC_pos i) hh₀)).1
    have hL_eq : smallBallProb P X₀ χ (h₀ n) =
        smallBallRatio P X₀ χ (C i₁ * h₀ n) (C i₁)⁻¹ *
          smallBallProb P X₀ χ (C i₁ * h₀ n) := by
      rw [smallBallRatio_apply, mul_assoc, mul_comm (h₀ n), ← mul_assoc,
        mul_inv_cancel₀ (hC_pos i₁).ne', one_mul, div_mul_cancel₀ _ (hLi i₁).ne']
    have hL1_ne : smallBallProb P X₀ χ (C i₁ * h₀ n) ≠ 0 := (hLi i₁).ne'
    have hL2_ne : smallBallProb P X₀ χ (h₀ n * C i₂) ≠ 0 := by
      rw [mul_comm]; exact (hLi i₂).ne'
    have hμ1_ne : ∫ ω', K (‖X₀ ω' - χ‖ / (C i₁ * h₀ n)) ∂P ≠ 0 := (hμi i₁).ne'
    have hμ2_ne : ∫ ω', K (‖X₀ ω' - χ‖ / (h₀ n * C i₂)) ∂P ≠ 0 := by
      simp_rw [mul_comm (h₀ n)]; exact (hμi i₂).ne'
    simp only [Pi.div_apply]
    dsimp only [μK]
    simp_rw [mul_comm (C _) (h₀ n)]
    rw [hL_eq]
    field_simp
  have hsum_lim : Tendsto (fun n ↦
      ∑ i₁ : Fin B, ∑ i₂ : Fin B,
        smallBallProb P X₀ χ (h₀ n) * (g i₁ * g i₂ / (μK n i₁ * μK n i₂)) *
          ∫ ω, K (‖X₀ ω - χ‖ / (C i₁ * h₀ n)) * K (‖X₀ ω - χ‖ / (C i₂ * h₀ n)) ∂P)
      atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := by
    rw [asymNormVarFactor_apply, Finset.mul_sum]
    refine tendsto_sum_finset Finset.univ fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact tendsto_sum_finset Finset.univ fun i₂ _ ↦ hpair_lim i₁ i₂
  have htend : Tendsto (fun n ↦
      smallBallProb P X₀ χ (h₀ n) *
        ∫ ω, oracleRowWeight K C g (μK n) (h₀ n) χ (X₀ ω) ^ 2 ∂P)
      atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := by
    refine hsum_lim.congr fun n ↦ ?_
    have hsq_eq : (fun ω ↦ oracleRowWeight K C g (μK n) (h₀ n) χ (X₀ ω) ^ 2) =
        fun ω ↦ ∑ i₁ : Fin B, ∑ i₂ : Fin B,
          (g i₁ * g i₂ / (μK n i₁ * μK n i₂)) *
            (K (‖X₀ ω - χ‖ / (C i₁ * h₀ n)) * K (‖X₀ ω - χ‖ / (C i₂ * h₀ n))) := by
      ext ω; rw [oracleRowWeight_apply, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ by ring
    rw [hsq_eq, integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
        (integrable_kernel_mul_kernel hX₀ hK χ (C i₁ * h₀ n) (C i₂ * h₀ n)).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finsetSum _ fun i₂ _ ↦
        (integrable_kernel_mul_kernel hX₀ hK χ (C i₁ * h₀ n) (C i₂ * h₀ n)).const_mul _,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [integral_const_mul]; ring
  exact ⟨htend, ge_of_tendsto' htend fun n ↦
    mul_nonneg (smallBallProb_nonneg P X₀ χ (h₀ n)) (integral_nonneg fun _ ↦ sq_nonneg _)⟩

/-- Second-order right-hand Taylor bound on `(0, δ)` from first and second right derivatives
at `0`. -/
theorem secondOrder_taylor_bound_of_hasDerivWithinAt {φ : ℝ → ℝ} {φ'₀ φ''₀ δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) (hφ0 : φ 0 = 0)
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ico 0 δ₁))
    (hφ_deriv : HasDerivWithinAt φ φ'₀ (Set.Ici 0) 0)
    (hφ_deriv2 : HasDerivWithinAt (derivWithin φ (Set.Ici 0)) φ''₀ (Set.Ici 0) 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Ioo (0 : ℝ) δ,
      |φ s - φ'₀ * s - (1 / 2) * φ''₀ * s ^ 2| ≤ ε * s ^ 2 := by
  have hd0 : derivWithin φ (Set.Ici 0) 0 = φ'₀ :=
    hφ_deriv.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  have hslope2 : Tendsto (slope (derivWithin φ (Set.Ici 0)) 0) (𝓝[Set.Ioi 0] 0) (𝓝 φ''₀) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv2
    have heq : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := Set.ext fun x ↦
      ⟨fun hx ↦ lt_of_le_of_ne hx.1 (Ne.symm hx.2), fun hx ↦ ⟨hx.le, hx.ne'⟩⟩
    rwa [heq] at h1
  intro ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope2 ε hε
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂_pos
  refine ⟨δ, hδ_pos, fun s hs ↦ ?_⟩
  let ψ : ℝ → ℝ := fun t ↦ φ t - φ'₀ * t - (1 / 2) * φ''₀ * t ^ 2
  have hψ0 : ψ 0 = 0 := by simp [ψ, hφ0]
  have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Ico 0 δ₁ := fun t ht ↦
    ⟨ht.1, ht.2.trans_lt (hs.2.trans_le (min_le_left _ _))⟩
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 s) :=
    ((hφ_diff.continuousOn.mono hsub).sub (continuousOn_const.mul continuousOn_id)).sub
      (continuousOn_const.mul (continuousOn_id.pow 2))
  have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) s,
      HasDerivAt ψ (derivWithin φ (Set.Ici 0) t - φ'₀ - φ''₀ * t) t := by
    intro t ht
    have ht_Ico : t ∈ Set.Ico (0 : ℝ) δ₁ := hsub ⟨ht.1.le, ht.2.le⟩
    have hd_at : HasDerivAt φ (deriv φ t) t :=
      ((hφ_diff t ht_Ico).differentiableAt (Ico_mem_nhds ht.1 ht_Ico.2)).hasDerivAt
    have hdw_eq : derivWithin φ (Set.Ici 0) t = deriv φ t :=
      hd_at.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1.le)
    rw [hdw_eq]
    have hlin : HasDerivAt (fun x : ℝ ↦ φ'₀ * x) (φ'₀ * 1) t :=
      (hasDerivAt_id t).const_mul φ'₀
    have hquad : HasDerivAt (fun x : ℝ ↦ (1 / 2) * φ''₀ * x ^ 2)
        ((1 / 2) * φ''₀ * (2 * t ^ 1 * 1)) t :=
      ((hasDerivAt_id t).pow 2).const_mul ((1 / 2) * φ''₀)
    exact ((hd_at.sub hlin).sub hquad).congr_deriv (by ring)
  have hg_cont : ContinuousOn (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 s) := continuousOn_id.pow 2
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) s, HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t :=
    fun t _ ↦ ((hasDerivAt_id t).pow 2).congr_deriv (by simp [mul_comm])
  obtain ⟨c, hc, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope ψ
    (fun t ↦ derivWithin φ (Set.Ici 0) t - φ'₀ - φ''₀ * t) hs.1 hψ_cont hψ_deriv
    (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ 2 * t) hg_cont hg_deriv
  rw [hψ0, sub_zero, zero_pow two_ne_zero, sub_zero] at hcmv
  have hc_dist : dist c 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans (hs.2.trans_le (min_le_right _ _))
  have hc_bound := hδ₂_bound hc.1 hc_dist
  rw [Real.dist_eq, slope_def_field, hd0, sub_zero, div_sub' hc.1.ne', abs_div,
    abs_of_pos hc.1, div_lt_iff₀ hc.1, mul_comm c φ''₀] at hc_bound
  have h2c : 0 < 2 * c := mul_pos two_pos hc.1
  have habs_eq : (2 * c) * |ψ s| = s ^ 2 * |derivWithin φ (Set.Ici 0) c - φ'₀ - φ''₀ * c| := by
    rw [← abs_of_pos h2c, ← abs_mul, ← abs_of_nonneg (sq_nonneg s), ← abs_mul, hcmv,
      mul_comm (2 * c)]
  have hle : (2 * c) * |ψ s| ≤ (2 * c) * (ε * s ^ 2) := by
    have hs_pos : 0 < s := hs.1
    calc (2 * c) * |ψ s|
        = s ^ 2 * |derivWithin φ (Set.Ici 0) c - φ'₀ - φ''₀ * c| := habs_eq
      _ ≤ s ^ 2 * (ε * c) := mul_le_mul_of_nonneg_left hc_bound.le (sq_nonneg s)
      _ ≤ (2 * c) * (ε * s ^ 2) := by
          have hc_pos : 0 < c := hc.1
          have hε_nn : 0 ≤ ε :=
            nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hc_bound.le) hc_pos
          have hpos : 0 ≤ ε * s ^ 2 * c := by positivity
          linarith
  exact le_of_mul_le_mul_left hle h2c

/-- Convergence of the normalized oracle row variance to `asymNormVarFactor K τ₀ C g`
for a response centered at $m_\Phi(\chi) = 0$ with $R_n(\chi)^2 / D_{\Phi,n}(\chi) \to 0$. -/
theorem oracle_row_variance_tendsto {B : ℕ} (hB : 0 < B) {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → E} {Y₀ : Ω → ℝ}
    (hX₀ : Measurable X₀)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) {Cmax : ℝ} (hCmax_pos : 0 < Cmax) (hCmax : ∀ i, C i ≤ Cmax)
    {Φ : ℕ → ℝ → ℝ}
    {mΦ : E → ℝ} {R : ℕ → E → ℝ} {D : ℕ → E → ℝ}
    (hcv : ∀ n, IsCondVarVersion P X₀ (fun ω ↦ Φ n (Y₀ ω)) (fun x ↦ mΦ x + R n x) (D n))
    {χ : E} {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀) {τ₀ : ℝ → ℝ}
    (hτ : ∀ i : Fin B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ smallBallRatio P X₀ χ (C i * h₀ n) s) atTop (𝓝 (τ₀ s)))
    (hmΦ_zero : mΦ χ = 0) (hmΦ_cont : ContinuousAt mΦ χ)
    (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    (hD_cont : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → |D n x - D n χ| ≤ ε * D n χ)
    (hR_var : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x, ‖x - χ‖ ≤ δ → (R n x - R n χ) ^ 2 ≤ ε * D n χ)
    (hR_chi : Tendsto (fun n ↦ R n χ ^ 2 / D n χ) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      (smallBallProb P X₀ χ (h₀ n) / D n χ) *
        ∫ ω, (oracleRowWeight K C g
          (fun i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P) (h₀ n) χ (X₀ ω) * Φ n (Y₀ ω) -
            ∫ ω', oracleRowWeight K C g
              (fun i ↦ ∫ ω'', K (‖X₀ ω'' - χ‖ / (C i * h₀ n)) ∂P) (h₀ n) χ (X₀ ω') *
              Φ n (Y₀ ω') ∂P) ^ 2 ∂P)
      atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := by
  have hC_pos : ∀ i, 0 < C i := fun i ↦ zero_lt_one.trans_le (hC i)
  let μK : ℕ → Fin B → ℝ := fun n i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P
  let W : ℕ → E → ℝ := fun n x ↦ oracleRowWeight K C g (μK n) (h₀ n) χ x
  let m : ℕ → E → ℝ := fun n x ↦ mΦ x + R n x
  let A : ℕ → Ω → ℝ := fun n ω ↦ W n (X₀ ω) * (Φ n (Y₀ ω) - m n (X₀ ω))
  let Bw : ℕ → Ω → ℝ := fun n ω ↦
    W n (X₀ ω) * m n (X₀ ω) - ∫ ω', W n (X₀ ω') * m n (X₀ ω') ∂P
  obtain ⟨hW2_lim, _⟩ := oracle_kernel_second_moment_tendsto hB hX₀ hK hC g hb hτ
  have hW2_lim' : Tendsto (fun n ↦ smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P)
      atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := hW2_lim
  obtain ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  have h_decomp : ∀ᶠ n in atTop,
      ∫ ω, (W n (X₀ ω) * Φ n (Y₀ ω) - ∫ ω', W n (X₀ ω') * Φ n (Y₀ ω') ∂P) ^ 2 ∂P =
        (∫ ω, W n (X₀ ω) ^ 2 * D n (X₀ ω) ∂P) + ∫ ω, Bw n ω ^ 2 ∂P := by
    filter_upwards [hb.eventually_smallBallProb_pos] with n ⟨_, hL⟩
    have hμi : ∀ i : Fin B, K 1 * smallBallProb P X₀ χ (h₀ n) ≤ μK n i := fun i ↦
      (mul_le_mul_of_nonneg_left (smallBallProb_mono P X₀ χ (by nlinarith [hC i, hb.1 n]))
        hK.2.2.1.le).trans
        (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK
          (mul_pos (hC_pos i) (hb.1 n))).1
    let MW : ℝ := (∑ i : Fin B, |g i|) * (K 0 / (K 1 * smallBallProb P X₀ χ (h₀ n)))
    have hMW_nn : 0 ≤ MW :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (div_nonneg hK.pos_zero.le (mul_pos hK.2.2.1 hL).le)
    have hW_meas : Measurable (W n) := measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ
    have hW_bdd : ∀ x, |W n x| ≤ MW := abs_oracleRowWeight_le hK g hL hμi (h₀ n) χ
    have hW_sq_bdd : ∀ x, |W n x ^ 2| ≤ MW ^ 2 := fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg hMW_nn]
      exact hW_bdd x
    have hA_mean : ∫ ω, A n ω ∂P = 0 := by
      have hcongr : A n = fun ω ↦ Φ n (Y₀ ω) * W n (X₀ ω) - m n (X₀ ω) * W n (X₀ ω) := by
        ext ω; dsimp [A]; ring
      obtain ⟨hi1, hi2⟩ := (hcv n).1.integrable_mul_comp hX₀ hW_meas ⟨MW, hW_bdd⟩
      rw [hcongr, integral_sub hi1 hi2, (hcv n).1.integral_mul_comp hX₀ hW_meas ⟨MW, hW_bdd⟩,
        sub_self]
    have hU_eq : (fun ω ↦ W n (X₀ ω) * Φ n (Y₀ ω) - ∫ ω', W n (X₀ ω') * Φ n (Y₀ ω') ∂P) =
        fun ω ↦ A n ω + Bw n ω := by
      have hU_split : (fun ω ↦ W n (X₀ ω) * Φ n (Y₀ ω)) =
          fun ω ↦ A n ω + W n (X₀ ω) * m n (X₀ ω) := by
        ext ω; dsimp [A]; ring
      obtain ⟨hi1, hi2⟩ := (hcv n).1.integrable_mul_comp hX₀ hW_meas ⟨MW, hW_bdd⟩
      have hWm_int : Integrable (fun ω ↦ W n (X₀ ω) * m n (X₀ ω)) P :=
        hi2.congr (.of_forall fun ω ↦ by dsimp only; ring)
      have hA_int : Integrable (A n) P := by
        have hc : A n = fun ω ↦ Φ n (Y₀ ω) * W n (X₀ ω) - m n (X₀ ω) * W n (X₀ ω) := by
          ext ω; dsimp [A]; ring
        rw [hc]; exact hi1.sub hi2
      have hmean_eq : ∫ ω', W n (X₀ ω') * Φ n (Y₀ ω') ∂P =
          ∫ ω', W n (X₀ ω') * m n (X₀ ω') ∂P := by
        have h1_int := integral_add hA_int hWm_int
        rw [hU_split, h1_int, hA_mean, zero_add]
      ext ω; rw [hmean_eq, congrFun hU_split ω]; dsimp [Bw]; ring
    have hZ_L2 : MemLp (fun ω ↦ Φ n (Y₀ ω) - m n (X₀ ω)) 2 P :=
      (hcv n).2.1.sub (((hcv n).2.1.condExp one_le_two).ae_eq (hcv n).1.2.2)
    have hA_L2 : MemLp (A n) 2 P :=
      hZ_L2.of_le_mul ((hW_meas.comp hX₀).aestronglyMeasurable.mul hZ_L2.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
          exact (mul_le_mul_of_nonneg_left (hW_bdd _) (abs_nonneg _)).trans_eq (mul_comm _ _))
    have hm_L2 : MemLp (fun ω ↦ m n (X₀ ω)) 2 P :=
      ((hcv n).2.1.condExp one_le_two).ae_eq (hcv n).1.2.2
    have hB_L2 : MemLp (Bw n) 2 P := by
      have h1 : MemLp (fun ω ↦ W n (X₀ ω) * m n (X₀ ω)) 2 P :=
        hm_L2.of_le_mul ((hW_meas.comp hX₀).aestronglyMeasurable.mul hm_L2.aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
            exact (mul_le_mul_of_nonneg_left (hW_bdd _) (abs_nonneg _)).trans_eq (mul_comm _ _))
      exact h1.sub (memLp_const _)
    have hAB_zero : ∫ ω, A n ω * Bw n ω ∂P = 0 := by
      let wB : E → ℝ := fun x ↦
        W n x * m n x - ∫ ω', W n (X₀ ω') * m n (X₀ ω') ∂P
      have hwB_meas : Measurable wB :=
        (hW_meas.mul (hcv n).1.2.1).sub measurable_const
      have hcongr : (fun ω ↦ A n ω * Bw n ω) =
          fun ω ↦ Φ n (Y₀ ω) * (W n (X₀ ω) * wB (X₀ ω)) -
            m n (X₀ ω) * (W n (X₀ ω) * wB (X₀ ω)) := by
        ext ω; dsimp [A, Bw, wB]; ring
      have hprod_int : Integrable (fun ω ↦ A n ω * Bw n ω) P := hA_L2.integrable_mul hB_L2
      have hterm2_int : Integrable (fun ω ↦ m n (X₀ ω) * (W n (X₀ ω) * wB (X₀ ω))) P := by
        have h1 : MemLp (fun ω ↦ m n (X₀ ω) * W n (X₀ ω)) 2 P :=
          hm_L2.of_le_mul (hm_L2.aestronglyMeasurable.mul (hW_meas.comp hX₀).aestronglyMeasurable)
            (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul_of_nonneg_left (hW_bdd _) (abs_nonneg _)).trans_eq (mul_comm _ _))
        exact (h1.integrable_mul hB_L2).congr (.of_forall fun ω ↦ by
          dsimp only [Pi.mul_apply, Bw, wB]; ring)
      have hterm1_int : Integrable (fun ω ↦ Φ n (Y₀ ω) * (W n (X₀ ω) * wB (X₀ ω))) P := by
        have hc : (fun ω ↦ Φ n (Y₀ ω) * (W n (X₀ ω) * wB (X₀ ω))) =
            fun ω ↦ A n ω * Bw n ω + m n (X₀ ω) * (W n (X₀ ω) * wB (X₀ ω)) := by
          ext ω; have h := congrFun hcongr ω; linarith
        rw [hc]; exact hprod_int.add hterm2_int
      have hce_pull : ∫ ω, Φ n (Y₀ ω) * (W n (X₀ ω) * wB (X₀ ω)) ∂P =
          ∫ ω, m n (X₀ ω) * (W n (X₀ ω) * wB (X₀ ω)) ∂P := by
        have hm : MeasurableSpace.comap X₀ inferInstance ≤ _ := hX₀.comap_le
        have hw_sm : StronglyMeasurable[MeasurableSpace.comap X₀ inferInstance]
            (fun ω ↦ W n (X₀ ω) * wB (X₀ ω)) :=
          (hW_meas.mul hwB_meas).stronglyMeasurable.comp_measurable
            (measurable_iff_comap_le.mpr le_rfl)
        rw [← integral_condExp hm (f := fun ω ↦ Φ n (Y₀ ω) * (W n (X₀ ω) * wB (X₀ ω)))]
        refine integral_congr_ae ?_
        filter_upwards [condExp_mul_of_aestronglyMeasurable_right hw_sm.aestronglyMeasurable
          hterm1_int (hcv n).1.1, (hcv n).1.2.2] with ω h1 h2
        dsimp only [Pi.mul_apply, Function.comp_apply] at h1 h2 ⊢
        exact h1.trans (by rw [h2])
      rw [hcongr, integral_sub hterm1_int hterm2_int, hce_pull, sub_self]
    have hsq_exp : (fun ω ↦ (A n ω + Bw n ω) ^ 2) =
        fun ω ↦ A n ω ^ 2 + 2 * (A n ω * Bw n ω) + Bw n ω ^ 2 := by ext ω; ring
    have hA2_pull : ∫ ω, A n ω ^ 2 ∂P = ∫ ω, W n (X₀ ω) ^ 2 * D n (X₀ ω) ∂P := by
      have hc : (fun ω ↦ A n ω ^ 2) = fun ω ↦ (Φ n (Y₀ ω) - m n (X₀ ω)) ^ 2 * (W n (X₀ ω) ^ 2) := by
        ext ω; dsimp [A]; ring
      rw [hc, (hcv n).integral_sub_sq_mul_comp hX₀ (hW_meas.pow_const 2) ⟨MW ^ 2, hW_sq_bdd⟩]
      exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
    have hU_sq : (fun ω ↦ (W n (X₀ ω) * Φ n (Y₀ ω) - ∫ ω', W n (X₀ ω') * Φ n (Y₀ ω') ∂P) ^ 2) =
        fun ω ↦ (A n ω + Bw n ω) ^ 2 := funext fun ω ↦ congrArg (· ^ 2) (congrFun hU_eq ω)
    have h1_add := integral_add (hA_L2.integrable_sq.add
      ((hA_L2.integrable_mul hB_L2).const_mul 2)) hB_L2.integrable_sq
    have h2_add := integral_add hA_L2.integrable_sq ((hA_L2.integrable_mul hB_L2).const_mul 2)
    simp only [Pi.add_apply, Pi.mul_apply] at h1_add h2_add
    rw [hU_sq, hsq_exp, h1_add, h2_add, integral_const_mul, hAB_zero, mul_zero, add_zero, hA2_pull]
  have hA_term : Tendsto (fun n ↦
      (smallBallProb P X₀ χ (h₀ n) / D n χ) * ∫ ω, W n (X₀ ω) ^ 2 * D n (X₀ ω) ∂P)
      atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := by
    suffices hdiff : Tendsto (fun n ↦
        (smallBallProb P X₀ χ (h₀ n) / D n χ) * ∫ ω, W n (X₀ ω) ^ 2 * D n (X₀ ω) ∂P -
          smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) atTop (𝓝 0) by
      simpa only [sub_add_cancel, zero_add] using hdiff.add hW2_lim'
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, hD_loc⟩ :=
      hD_cont (ε / (2 * (asymNormVarFactor K τ₀ C g + 1))) (by positivity)
    filter_upwards [hb.eventually_smallBallProb_pos, hD_ev, hD_loc,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 (δ / Cmax) (by positivity)),
      (tendsto_order.mp hW2_lim').2 (asymNormVarFactor K τ₀ C g + 1) (by linarith)]
      with n ⟨_, hL⟩ hDn_pos hDn_loc hh_lt hW2_ub
    have hh₀ : 0 < h₀ n := hb.1 n
    have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
    have hCmax_h : Cmax * h₀ n ≤ δ := by
      have hd : dist (h₀ n) 0 < δ / Cmax := hh_lt
      rw [Real.dist_eq, sub_zero, abs_of_pos hh₀, lt_div_iff₀' hCmax_pos] at hd
      exact hd.le
    have hμi : ∀ i : Fin B, K 1 * smallBallProb P X₀ χ (h₀ n) ≤ μK n i := fun i ↦
      (mul_le_mul_of_nonneg_left (smallBallProb_mono P X₀ χ (by nlinarith [hC i]))
        hK.2.2.1.le).trans
        (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK (mul_pos (hC_pos i) hh₀)).1
    let MW : ℝ := (∑ i : Fin B, |g i|) * (K 0 / (K 1 * smallBallProb P X₀ χ (h₀ n)))
    have hMW_nn : 0 ≤ MW :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (div_nonneg hK.pos_zero.le (mul_pos hK.2.2.1 hL).le)
    have hW_meas : Measurable (W n) := measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ
    have hW_bdd : ∀ x, |W n x| ≤ MW := abs_oracleRowWeight_le hK g hL hμi (h₀ n) χ
    have hW2_int : Integrable (fun ω ↦ W n (X₀ ω) ^ 2) P :=
      Integrable.of_bound ((hW_meas.pow_const 2).comp hX₀).aestronglyMeasurable (MW ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg hMW_nn]
          exact hW_bdd _)
    have hWD_int : Integrable (fun ω ↦ W n (X₀ ω) ^ 2 * D n (X₀ ω)) P :=
      ((hcv n).2.2.integrable_comp.norm.const_mul (MW ^ 2)).mono'
        (((hW_meas.pow_const 2).mul (hcv n).2.2.2.1).comp hX₀).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [sq_le_sq, abs_of_nonneg hMW_nn]
          exact hW_bdd _)
    have hrew : (smallBallProb P X₀ χ (h₀ n) / D n χ) * ∫ ω, W n (X₀ ω) ^ 2 * D n (X₀ ω) ∂P -
        smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P =
        (smallBallProb P X₀ χ (h₀ n) / D n χ) *
          ∫ ω, W n (X₀ ω) ^ 2 * (D n (X₀ ω) - D n χ) ∂P := by
      have hc : (fun ω ↦ W n (X₀ ω) ^ 2 * (D n (X₀ ω) - D n χ)) =
          fun ω ↦ W n (X₀ ω) ^ 2 * D n (X₀ ω) - D n χ * W n (X₀ ω) ^ 2 := by ext ω; ring
      rw [hc, integral_sub hWD_int (hW2_int.const_mul _), integral_const_mul]
      field_simp
    rw [Real.dist_eq, sub_zero, hrew, abs_mul, abs_of_pos (div_pos hL hD_pos)]
    have hint_le : |∫ ω, W n (X₀ ω) ^ 2 * (D n (X₀ ω) - D n χ) ∂P| ≤
        (ε / (2 * (asymNormVarFactor K τ₀ C g + 1)) * D n χ) * ∫ ω, W n (X₀ ω) ^ 2 ∂P := by
      calc |∫ ω, W n (X₀ ω) ^ 2 * (D n (X₀ ω) - D n χ) ∂P|
          ≤ ∫ ω, |W n (X₀ ω) ^ 2 * (D n (X₀ ω) - D n χ)| ∂P := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ W n (X₀ ω) ^ 2 * (D n (X₀ ω) - D n χ))
        _ ≤ ∫ ω, (ε / (2 * (asymNormVarFactor K τ₀ C g + 1)) * D n χ) * W n (X₀ ω) ^ 2 ∂P := by
            refine integral_mono ((hWD_int.sub (hW2_int.const_mul _)).congr
              (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)).norm
              (hW2_int.const_mul _) fun ω ↦ ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
            by_cases hball : ‖X₀ ω - χ‖ ≤ Cmax * h₀ n
            · exact mul_le_mul_of_nonneg_right
                (hDn_loc (X₀ ω) (hball.trans hCmax_h)) (sq_nonneg _)
            · have hW0 : W n (X₀ ω) = 0 :=
                oracleRowWeight_eq_zero_of_gt hK hC_pos g (μK n) hh₀ hCmax χ (X₀ ω)
                  (not_le.mp hball)
              rw [hW0, zero_pow two_ne_zero, mul_zero, mul_zero]
        _ = (ε / (2 * (asymNormVarFactor K τ₀ C g + 1)) * D n χ) * ∫ ω, W n (X₀ ω) ^ 2 ∂P :=
            integral_const_mul _ _
    have hprod_le : (smallBallProb P X₀ χ (h₀ n) / D n χ) *
        ((ε / (2 * (asymNormVarFactor K τ₀ C g + 1)) * D n χ) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) ≤
        ε / 2 := by
      have heq : (smallBallProb P X₀ χ (h₀ n) / D n χ) *
          ((ε / (2 * (asymNormVarFactor K τ₀ C g + 1)) * D n χ) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) =
          (ε / (2 * (asymNormVarFactor K τ₀ C g + 1))) *
            (smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) := by
        field_simp
      rw [heq]
      calc (ε / (2 * (asymNormVarFactor K τ₀ C g + 1))) *
            (smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P)
          ≤ (ε / (2 * (asymNormVarFactor K τ₀ C g + 1))) *
              (asymNormVarFactor K τ₀ C g + 1) :=
            mul_le_mul_of_nonneg_left hW2_ub.le (by positivity)
        _ = ε / 2 := by field_simp
    nlinarith [div_pos hL hD_pos]
  have hB_term : Tendsto (fun n ↦ (smallBallProb P X₀ χ (h₀ n) / D n χ) * ∫ ω, Bw n ω ^ 2 ∂P)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let η : ℝ := ε / (10 * (asymNormVarFactor K τ₀ C g + 1))
    obtain ⟨δ₁, hδ₁_pos, hm_loc⟩ := Metric.continuousAt_iff.mp hmΦ_cont (Real.sqrt (η * cD))
      (Real.sqrt_pos.mpr (by positivity))
    obtain ⟨δ₂, hδ₂_pos, hR_loc⟩ := hR_var η (by positivity)
    let δ : ℝ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
    filter_upwards [hb.eventually_smallBallProb_pos, hD_ev, hR_loc,
      hR_chi.eventually (gt_mem_nhds (show 0 < η by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hb.2.1 (δ / Cmax) (by positivity)),
      (tendsto_order.mp hW2_lim').2 (asymNormVarFactor K τ₀ C g + 1) (by linarith)]
      with n ⟨_, hL⟩ hDn_pos hRn_loc hRχ_lt hh_lt hW2_ub
    have hh₀ : 0 < h₀ n := hb.1 n
    have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
    have hCmax_h : Cmax * h₀ n < δ := by
      have hd : dist (h₀ n) 0 < δ / Cmax := hh_lt
      rw [Real.dist_eq, sub_zero, abs_of_pos hh₀, lt_div_iff₀' hCmax_pos] at hd
      exact hd
    have hμi : ∀ i : Fin B, K 1 * smallBallProb P X₀ χ (h₀ n) ≤ μK n i := fun i ↦
      (mul_le_mul_of_nonneg_left (smallBallProb_mono P X₀ χ (by nlinarith [hC i]))
        hK.2.2.1.le).trans
        (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK (mul_pos (hC_pos i) hh₀)).1
    let MW : ℝ := (∑ i : Fin B, |g i|) * (K 0 / (K 1 * smallBallProb P X₀ χ (h₀ n)))
    have hMW_nn : 0 ≤ MW :=
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (div_nonneg hK.pos_zero.le (mul_pos hK.2.2.1 hL).le)
    have hW_meas : Measurable (W n) := measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ
    have hW_bdd : ∀ x, |W n x| ≤ MW := abs_oracleRowWeight_le hK g hL hμi (h₀ n) χ
    have hW2_int : Integrable (fun ω ↦ W n (X₀ ω) ^ 2) P :=
      Integrable.of_bound ((hW_meas.pow_const 2).comp hX₀).aestronglyMeasurable (MW ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq_le_sq, abs_of_nonneg hMW_nn]
          exact hW_bdd _)
    have hm_L2 : MemLp (fun ω ↦ m n (X₀ ω)) 2 P :=
      ((hcv n).2.1.condExp one_le_two).ae_eq (hcv n).1.2.2
    let Z : Ω → ℝ := fun ω ↦ W n (X₀ ω) * m n (X₀ ω)
    have hZ_L2 : MemLp Z 2 P :=
      hm_L2.of_le_mul ((hW_meas.comp hX₀).aestronglyMeasurable.mul hm_L2.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
          exact (mul_le_mul_of_nonneg_left (hW_bdd _) (abs_nonneg _)).trans_eq (mul_comm _ _))
    have hB_le_Z : ∫ ω, Bw n ω ^ 2 ∂P ≤ ∫ ω, Z ω ^ 2 ∂P := by
      have hexp : (fun ω ↦ Bw n ω ^ 2) =
          fun ω ↦ Z ω ^ 2 - (2 * (∫ ω', Z ω' ∂P) * Z ω - (∫ ω', Z ω' ∂P) ^ 2) := by
        ext ω; dsimp [Bw, Z]; ring
      have hlin : Integrable (fun ω ↦ 2 * (∫ ω', Z ω' ∂P) * Z ω - (∫ ω', Z ω' ∂P) ^ 2) P :=
        ((hZ_L2.integrable one_le_two).const_mul _).sub (integrable_const _)
      have hlin_val : ∫ ω, (2 * (∫ ω', Z ω' ∂P) * Z ω - (∫ ω', Z ω' ∂P) ^ 2) ∂P =
          (∫ ω', Z ω' ∂P) ^ 2 := by
        rw [integral_sub ((hZ_L2.integrable one_le_two).const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ, one_smul]; ring
      rw [hexp, integral_sub hZ_L2.integrable_sq hlin, hlin_val]
      linarith [sq_nonneg (∫ ω', Z ω' ∂P)]
    have hZ_le : ∫ ω, Z ω ^ 2 ∂P ≤ (10 * η * D n χ) * ∫ ω, W n (X₀ ω) ^ 2 ∂P := by
      rw [← integral_const_mul]
      refine integral_mono hZ_L2.integrable_sq (hW2_int.const_mul (10 * η * D n χ)) fun ω ↦ ?_
      dsimp only [Z]
      by_cases hball : ‖X₀ ω - χ‖ ≤ Cmax * h₀ n
      · have hdist1 : dist (X₀ ω) χ < δ₁ := by
          rw [dist_eq_norm]
          exact (hball.trans_lt hCmax_h).trans_le (min_le_left δ₁ δ₂)
        have hm1 : |mΦ (X₀ ω) - mΦ χ| < Real.sqrt (η * cD) := by
          simpa [Real.dist_eq] using hm_loc hdist1
        have hm1_sq : (mΦ (X₀ ω) - mΦ χ) ^ 2 ≤ η * D n χ := by
          have hsq : (mΦ (X₀ ω) - mΦ χ) ^ 2 ≤ η * cD := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hm1.le 2).trans_eq
              (Real.sq_sqrt (by positivity))
          nlinarith [show 0 ≤ η by positivity]
        have hR1_sq : (R n (X₀ ω) - R n χ) ^ 2 ≤ η * D n χ :=
          hRn_loc (X₀ ω) ((hball.trans_lt hCmax_h).le.trans (min_le_right _ _))
        have hRχ_sq : R n χ ^ 2 ≤ η * D n χ := ((div_lt_iff₀ hD_pos).mp hRχ_lt).le
        have hm_sq : m n (X₀ ω) ^ 2 ≤ 10 * η * D n χ := by
          have heq : m n (X₀ ω) =
              ((mΦ (X₀ ω) - mΦ χ) + (R n (X₀ ω) - R n χ)) + R n χ := by
            dsimp [m]; rw [hmΦ_zero]; ring
          rw [heq]
          nlinarith [sq_nonneg ((mΦ (X₀ ω) - mΦ χ) - (R n (X₀ ω) - R n χ)),
            sq_nonneg (((mΦ (X₀ ω) - mΦ χ) + (R n (X₀ ω) - R n χ)) - R n χ)]
        rw [mul_pow, mul_comm (10 * η * D n χ)]
        exact mul_le_mul_of_nonneg_left hm_sq (sq_nonneg _)
      · have hW0 : W n (X₀ ω) = 0 :=
          oracleRowWeight_eq_zero_of_gt hK hC_pos g (μK n) hh₀ hCmax χ (X₀ ω) (not_le.mp hball)
        rw [hW0, zero_mul, zero_pow two_ne_zero, mul_zero]
    have hB_nn : 0 ≤ (smallBallProb P X₀ χ (h₀ n) / D n χ) * ∫ ω, Bw n ω ^ 2 ∂P :=
      mul_nonneg (div_nonneg (smallBallProb_nonneg _ _ _ _) hD_pos.le)
        (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_nn]
    have hstep : (smallBallProb P X₀ χ (h₀ n) / D n χ) * ∫ ω, Bw n ω ^ 2 ∂P ≤
        (10 * η) * (smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) := by
      have heq : (smallBallProb P X₀ χ (h₀ n) / D n χ) *
          ((10 * η * D n χ) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) =
          (10 * η) * (smallBallProb P X₀ χ (h₀ n) * ∫ ω, W n (X₀ ω) ^ 2 ∂P) := by field_simp
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (hB_le_Z.trans hZ_le)
        (div_nonneg (smallBallProb_nonneg _ _ _ _) hD_pos.le)
    have h10η : (10 * η) * (asymNormVarFactor K τ₀ C g + 1) = ε := by
      dsimp [η]
      rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (10 : ℝ) ≠ 0)]
      exact div_mul_cancel₀ ε (show asymNormVarFactor K τ₀ C g + 1 ≠ 0 by linarith)
    nlinarith [show 0 ≤ η by positivity]
  have hsum_lim : Tendsto (fun n ↦
      (smallBallProb P X₀ χ (h₀ n) / D n χ) *
        (∫ ω, (W n (X₀ ω) * Φ n (Y₀ ω) - ∫ ω', W n (X₀ ω') * Φ n (Y₀ ω') ∂P) ^ 2 ∂P))
      atTop (𝓝 (asymNormVarFactor K τ₀ C g)) := by
    have hadd := hA_term.add hB_term
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [h_decomp] with n hn
    rw [hn, mul_add]
  exact hsum_lim

/-- Lyapunov $\delta = 2$ fourth-moment convergence to $0$ for the normalized oracle row sum. -/
theorem oracle_row_lyapunov_tendsto {B : ℕ} {E Ω : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C g : Fin B → ℝ}
    (hC : ∀ i, 1 ≤ C i) {Cmax : ℝ} (hCmax : ∀ i, C i ≤ Cmax)
    {Φ : ℕ → ℝ → ℝ} (hΦ_meas : ∀ n, Measurable (Φ n))
    (hΦ_L4 : ∀ n, MemLp (fun ω ↦ Φ n (Y₀ ω)) 4 P)
    {χ : E} {D : ℕ → E → ℝ} (hD_lower : ∃ cD > 0, ∀ᶠ n in atTop, cD ≤ D n χ)
    {h₀ : ℕ → ℝ} (hb : BandwidthSmallBallCond P X₀ χ h₀)
    (hlyap_loc : Tendsto (fun n : ℕ ↦
      ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) ^ 2 * D n χ ^ 2)⁻¹ *
        ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ n (Y₀ ω)| ^ 4 ∂P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n,
      ∫ ω, |(Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) / (n : ℝ)) *
        (oracleRowWeight K C g (fun i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P) (h₀ n) χ (X k ω) *
            Φ n (Y k ω) -
          ∫ ω', oracleRowWeight K C g (fun i ↦ ∫ ω'', K (‖X₀ ω'' - χ‖ / (C i * h₀ n)) ∂P)
            (h₀ n) χ (X₀ ω') * Φ n (Y₀ ω') ∂P)| ^ (2 + (2 : ℝ)) ∂P)
      atTop (𝓝 0) := by
  have hC_pos : ∀ i, 0 < C i := fun i ↦ zero_lt_one.trans_le (hC i)
  let μK : ℕ → Fin B → ℝ := fun n i ↦ ∫ ω', K (‖X₀ ω' - χ‖ / (C i * h₀ n)) ∂P
  let W : ℕ → E → ℝ := fun n x ↦ oracleRowWeight K C g (μK n) (h₀ n) χ x
  let Mg : ℝ := ∑ i : Fin B, |g i|
  let C_const : ℝ := 16 * (Mg * (K 0 / K 1)) ^ 4
  have hC_const_nn : 0 ≤ C_const := by positivity
  obtain ⟨cD, hcD_pos, hD_ev⟩ := hD_lower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hlyap_loc.const_mul C_const)
    (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) ?_
  filter_upwards [hb.eventually_smallBallProb_pos, hD_ev] with n ⟨hn1, hL⟩ hDn_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hD_pos : 0 < D n χ := hcD_pos.trans_le hDn_pos
  have hh₀ : 0 < h₀ n := hb.1 n
  have hμi : ∀ i : Fin B, K 1 * smallBallProb P X₀ χ (h₀ n) ≤ μK n i := fun i ↦
    (mul_le_mul_of_nonneg_left (smallBallProb_mono P X₀ χ (by nlinarith [hC i]))
      hK.2.2.1.le).trans
      (integral_kernel_bounds_smallBallProb (P := P) (χ := χ) hX₀ hK (mul_pos (hC_pos i) hh₀)).1
  let MW : ℝ := Mg * (K 0 / (K 1 * smallBallProb P X₀ χ (h₀ n)))
  have hMW_nn : 0 ≤ MW :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (div_nonneg hK.pos_zero.le (mul_pos hK.2.2.1 hL).le)
  have hW_meas : Measurable (W n) := measurable_oracleRowWeight hK.measurable C g (μK n) (h₀ n) χ
  have hW_bdd : ∀ x, |W n x| ≤ MW := abs_oracleRowWeight_le hK g hL hμi (h₀ n) χ
  let U₀ : Ω → ℝ := fun ω ↦ W n (X₀ ω) * Φ n (Y₀ ω)
  have hU₀_L4 : MemLp U₀ 4 P :=
    (hΦ_L4 n).of_le_mul ((hW_meas.comp hX₀).aestronglyMeasurable.mul (hΦ_L4 n).aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]
        exact (mul_le_mul_of_nonneg_left (hW_bdd _) (abs_nonneg _)).trans_eq (mul_comm _ _))
  let α : ℝ := Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ) / (n : ℝ)
  have hα_nn : 0 ≤ α := by positivity
  have hα_pow4 : α ^ 4 = smallBallProb P X₀ χ (h₀ n) ^ 2 / ((n : ℝ) ^ 2 * D n χ ^ 2) := by
    dsimp only [α]
    rw [div_pow, show (Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ)) ^ 4 =
        ((Real.sqrt ((n : ℝ) * smallBallProb P X₀ χ (h₀ n) / D n χ)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (div_nonneg (mul_nonneg hn_pos.le hL.le) hD_pos.le)]
    field_simp
  have hterm_eq : ∀ k : ℕ,
      (∫ ω, |α * (W n (X k ω) * Φ n (Y k ω) - ∫ ω', U₀ ω' ∂P)| ^ (2 + (2 : ℝ)) ∂P) =
        α ^ 4 * ∫ ω, |U₀ ω - ∫ ω', U₀ ω' ∂P| ^ 4 ∂P := fun k ↦ by
    have hpow : (fun ω ↦ |α * (W n (X k ω) * Φ n (Y k ω) - ∫ ω', U₀ ω' ∂P)| ^ (2 + (2 : ℝ))) =
        fun ω ↦ α ^ 4 * |W n (X k ω) * Φ n (Y k ω) - ∫ ω', U₀ ω' ∂P| ^ 4 := by
      ext ω
      rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, abs_mul,
        abs_of_nonneg hα_nn, mul_pow]
    rw [hpow, integral_const_mul]
    congr 1
    let ψ : E × ℝ → ℝ := fun p ↦ |W n p.1 * Φ n p.2 - ∫ ω', U₀ ω' ∂P| ^ 4
    have hψ_meas : Measurable ψ :=
      (((hW_meas.comp measurable_fst).mul (hΦ_meas n |>.comp measurable_snd)).sub
        measurable_const).norm.pow_const 4
    exact ((hid k).comp hψ_meas).integral_eq
  have hU₀_sub_le : ∫ ω, |U₀ ω - ∫ ω', U₀ ω' ∂P| ^ 4 ∂P ≤
      16 * MW ^ 4 * ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ n (Y₀ ω)| ^ 4 ∂P := by
    refine (integral_sub_mean_pow_four_le hU₀_L4).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let ball : Set Ω := {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}
    have hball_meas : MeasurableSet ball :=
      measurableSet_le ((continuous_sub_right χ).norm.measurable.comp hX₀) measurable_const
    have hΦ4_int : Integrable (fun ω ↦ |Φ n (Y₀ ω)| ^ 4) P := by
      simpa [Real.rpow_natCast] using (hΦ_L4 n).integrable_norm_rpow (by norm_num) (by norm_num)
    have hU4_int : Integrable (fun ω ↦ |U₀ ω| ^ 4) P := by
      simpa [Real.rpow_natCast] using hU₀_L4.integrable_norm_rpow (by norm_num) (by norm_num)
    rw [← integral_indicator hball_meas, ← integral_const_mul]
    refine integral_mono hU4_int ((hΦ4_int.indicator hball_meas).const_mul (MW ^ 4)) fun ω ↦ ?_
    dsimp only [U₀]
    by_cases hω : ω ∈ ball
    · rw [Set.indicator_of_mem hω, abs_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hW_bdd _) 4) (by positivity)
    · have hW0 : W n (X₀ ω) = 0 :=
        oracleRowWeight_eq_zero_of_gt hK hC_pos g (μK n) hh₀ hCmax χ (X₀ ω) (not_le.mp hω)
      simp [Set.indicator_of_notMem hω, hW0]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (n : ℝ) * (α ^ 4 * ∫ ω, |U₀ ω - ∫ ω', U₀ ω' ∂P| ^ 4 ∂P)
      ≤ (n : ℝ) * (α ^ 4 *
          (16 * MW ^ 4 * ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ n (Y₀ ω)| ^ 4 ∂P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU₀_sub_le (by positivity)) hn_pos.le
    _ = C_const * (((n : ℝ) * smallBallProb P X₀ χ (h₀ n) ^ 2 * D n χ ^ 2)⁻¹ *
          ∫ ω in {ω | ‖X₀ ω - χ‖ ≤ Cmax * h₀ n}, |Φ n (Y₀ ω)| ^ 4 ∂P) := by
        rw [hα_pow4]
        have hL_ne : smallBallProb P X₀ χ (h₀ n) ≠ 0 := hL.ne'
        dsimp only [C_const, MW]
        simp only [smallBallProb_apply] at hL_ne ⊢
        have hK1_ne : K 1 ≠ 0 := hK.2.2.1.ne'
        field_simp

end Helpers

end Papers.arxiv_2511_16389
