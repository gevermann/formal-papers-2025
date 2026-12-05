module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Asymptotics of the maximum
   likelihood estimator of the location parameter of Pearson Type VII distribution",
   arXiv:2511.03535, https://arxiv.org/abs/2511.03535v2, DOI:
   https://doi.org/10.1007/s13171-026-00438-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03535.AsymptoticNormality

import PaperLib.Probability.Independence.KolmogorovLIL
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.StrongLaw

/-!
# Law of the Iterated Logarithm for the Pearson Type VII Location MLE

Formalizes the law of the iterated logarithm for the maximum likelihood estimator of the
location parameter of the Pearson Type VII distribution with shape parameter `m > 1 / 2`:

1. LIL scaling `lilPhi n = √(2 n log log n)`, fluctuation term `lilFluct`, remainder term
   `lilRem`, and the normalized score decomposition `lil_score_decomp`.
2. Component limits: Kolmogorov's law of the iterated logarithm for `lilFluct`, the strong law of
   large numbers for `empScoreDeriv` at `0`, and deterministic vanishing of `lilRem`.
3. Boundedness/coboundedness (`mle_lil_isBoundedUnder`) and the almost-sure law of the iterated
   logarithm (`mle_law_of_iterated_logarithm`) for arbitrary location parameter `θ ∈ ℝ`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2511_03535

/-! ### 1. LIL Scaling, Fluctuation/Remainder Terms, and Score Decomposition -/

section ScalingAndDecomposition

variable {Ω : Type*}

/-- Law-of-the-iterated-logarithm scaling sequence `φ(n) = √(2 n log log n)`. -/
def lilPhi (n : ℕ) : ℝ := Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ)))

theorem lilPhi_def :
    lilPhi = fun n : ℕ ↦ Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  rfl

@[simp]
theorem lilPhi_apply (n : ℕ) :
    lilPhi n = Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  rfl

/-- Normalized score fluctuation term `R_n(ω) = φ(n)⁻¹ ∑_{i < n} D(X_i(ω), 0)`. -/
def lilFluct (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (lilPhi n)⁻¹ * ∑ i ∈ Finset.range n, scoreKernel (X i ω) 0

theorem lilFluct_def (X : ℕ → Ω → ℝ) (n : ℕ) :
    lilFluct X n = fun ω ↦ (lilPhi n)⁻¹ * ∑ i ∈ Finset.range n, scoreKernel (X i ω) 0 := by
  rfl

theorem lilFluct_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    lilFluct X n ω = (lilPhi n)⁻¹ * ∑ i ∈ Finset.range n, scoreKernel (X i ω) 0 := by
  rfl

/-- Second-order Taylor remainder term `T_n^(γ)(ω)` along the LIL scale `γ φ(n) / n`. -/
def lilRem (X : ℕ → Ω → ℝ) (γ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (lilPhi n)⁻¹ * ∑ i ∈ Finset.range n,
    (scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) - scoreKernel (X i ω) 0 -
      (γ * (lilPhi n / (n : ℝ))) * scoreKernelDeriv (X i ω) 0)

theorem lilRem_def (X : ℕ → Ω → ℝ) (γ : ℝ) (n : ℕ) :
    lilRem X γ n = fun ω ↦
      (lilPhi n)⁻¹ * ∑ i ∈ Finset.range n,
        (scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) - scoreKernel (X i ω) 0 -
          (γ * (lilPhi n / (n : ℝ))) * scoreKernelDeriv (X i ω) 0) := by
  rfl

theorem lilRem_apply (X : ℕ → Ω → ℝ) (γ : ℝ) (n : ℕ) (ω : Ω) :
    lilRem X γ n ω =
      (lilPhi n)⁻¹ * ∑ i ∈ Finset.range n,
        (scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) - scoreKernel (X i ω) 0 -
          (γ * (lilPhi n / (n : ℝ))) * scoreKernelDeriv (X i ω) 0) := by
  rfl

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : (1 : ℝ) < Real.log x :=
  ((Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)).mpr
    (Real.exp_one_lt_d9.trans (by norm_num))).trans_le (Real.log_le_log (by norm_num) hx)

private lemma log_log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log (Real.log x) :=
  Real.log_pos (one_lt_log_of_three_le hx)

private lemma lilPhi_pos {n : ℕ} (hn : 3 ≤ n) : 0 < lilPhi n := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hll : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn3
  rw [lilPhi_apply]
  exact Real.sqrt_pos.mpr (mul_pos (by linarith) hll)

/-- Score decomposition along the LIL scale: for `n ≥ 3`,
`R_n(ω) + γ S_n(ω) + T_n^(γ)(ω) = φ(n)⁻¹ ∑_{i < n} D(X_i(ω), γ φ(n) / n)`. -/
theorem lil_score_decomp (X : ℕ → Ω → ℝ) (γ : ℝ) {n : ℕ} (hn : 3 ≤ n) (ω : Ω) :
    lilFluct X n ω + γ * empScoreDeriv X n 0 ω + lilRem X γ n ω =
      (lilPhi n)⁻¹ * ∑ i ∈ Finset.range n, scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hphi0 : lilPhi n ≠ 0 := (lilPhi_pos hn).ne'
  rw [lilFluct_apply, empScoreDeriv_apply, lilRem_apply]
  simp_rw [sub_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcancel : (lilPhi n)⁻¹ * (γ * (lilPhi n / (n : ℝ))) = γ * (n : ℝ)⁻¹ := by
    field_simp [hphi0, hn0]
  rw [mul_sub, mul_add, ← mul_assoc (lilPhi n)⁻¹, hcancel]
  ring

end ScalingAndDecomposition

/-! ### 2. Asymptotic Limits of the Three Score Components -/

section ComponentLimits

private lemma continuous_scoreKernel_zero : Continuous (fun x ↦ scoreKernel x 0) := by
  simp_rw [scoreKernel_apply, sub_zero]
  exact continuous_id.div (by fun_prop) fun x ↦ by positivity

private lemma continuous_scoreKernelDeriv_zero :
    Continuous (fun x ↦ scoreKernelDeriv x 0) := by
  simp_rw [scoreKernelDeriv_apply, sub_zero]
  exact ((continuous_id.pow 2).sub continuous_const).div (by fun_prop) fun x ↦ by positivity

private lemma tendsto_lilPhi_div_nat :
    Tendsto (fun n : ℕ ↦ lilPhi n / (n : ℝ)) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ ↦ Real.sqrt (4 / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ 4 / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hdiv
  refine squeeze_zero' (Eventually.of_forall fun n ↦ ?_) ?_ hbound
  · by_cases hn : n = 0
    · subst hn; simp [lilPhi_apply]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [lilPhi_apply]
      positivity
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn3
    have hlog_sq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn0.le, Real.log_pow]
      ring
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ 2 * Real.sqrt (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith [one_lt_log_of_three_le hn3] :
        0 < Real.log (n : ℝ)),
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn0)]
    have hsq_le : (lilPhi n / (n : ℝ)) ^ 2 ≤ 4 / Real.sqrt (n : ℝ) := by
      rw [div_pow, lilPhi_apply, Real.sq_sqrt (by positivity)]
      have h1 : 2 * (n : ℝ) * Real.log (Real.log (n : ℝ)) / (n : ℝ) ^ 2 =
          2 * Real.log (Real.log (n : ℝ)) / (n : ℝ) := by
        field_simp [hn0.ne']
      have h2 : 2 * Real.log (Real.log (n : ℝ)) / (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hn0.le
      have h3 : 4 * Real.sqrt (n : ℝ) / (n : ℝ) = 4 / Real.sqrt (n : ℝ) := by
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
        field_simp [(Real.sqrt_pos.mpr hn0).ne']
        linarith
      linarith
    have hnonneg : 0 ≤ lilPhi n / (n : ℝ) :=
      div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg n)
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hsq_le

/-- Almost-sure upper boundedness and coboundedness of the normalized fluctuation sequence
`R_n` for `m > 1 / 2`. -/
theorem lilFluct_isBoundedUnder_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n ↦ lilFluct X n ω) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n ↦ lilFluct X n ω) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  let Z : ℕ → Ω → ℝ := fun i ω ↦ scoreKernel (X i ω) 0
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    continuous_scoreKernel_zero.measurable.comp (hX i)
  have hZ_ind : iIndepFun Z P :=
    hInd.comp (fun _ x ↦ scoreKernel x 0) (fun _ ↦ continuous_scoreKernel_zero.measurable)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp continuous_scoreKernel_zero.measurable
  have hZ_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ (1 / 2 : ℝ) :=
    Eventually.of_forall fun ω ↦ abs_scoreKernel_le (X 0 ω) 0
  have hZ_mean : ∫ ω, Z 0 ω ∂P = 0 := by
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      continuous_scoreKernel_zero.aestronglyMeasurable
    rw [hlaw 0, ← expectedScore_apply, expectedScore_zero hm] at hmap
    exact hmap.symm
  have hZ_memLp : MemLp (Z 0) 2 P :=
    MemLp.of_bound (hZ_meas 0).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le _ _)
  have hZ_var : variance (Z 0) P = scoreVariance m 0 := by
    rw [variance_eq_sub hZ_memLp, hZ_mean, zero_pow two_ne_zero, sub_zero]
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      (continuous_scoreKernel_zero.pow 2).aestronglyMeasurable
    rw [hlaw 0] at hmap
    rw [scoreVariance_apply, expectedScore_zero hm, zero_pow two_ne_zero, sub_zero]
    simpa [Z, Pi.pow_apply] using hmap.symm
  have h_var_pos : 0 < variance (Z 0) P := hZ_var ▸ scoreVariance_zero_pos hm
  have h_klil := ProbabilityTheory.kolmogorov_lil_isBoundedUnder_bounded_iid hZ_meas hZ_ind
    hZ_ident (by norm_num : (0 : ℝ) < 1 / 2) hZ_bdd hZ_mean h_var_pos
  filter_upwards [h_klil] with ω hω
  have h_eq : (fun n ↦ lilFluct X n ω) = fun n : ℕ ↦
      (∑ i ∈ Finset.range n, Z i ω) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    ext n
    rw [lilFluct_apply, lilPhi_apply, inv_mul_eq_div]
  rwa [h_eq]

/-- Almost-sure law of the iterated logarithm for the normalized score fluctuation `R_n`:
`limsup_{n → ∞} R_n = √(scoreVariance m 0)`. -/
theorem lilFluct_limsup_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, Filter.limsup (fun n ↦ lilFluct X n ω) Filter.atTop =
      Real.sqrt (scoreVariance m 0) := by
  have : IsProbabilityMeasure (pearsonVIIMeasure m 0 1) :=
    isProbabilityMeasure_pearsonVIIMeasure hm zero_lt_one
  let Z : ℕ → Ω → ℝ := fun i ω ↦ scoreKernel (X i ω) 0
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    continuous_scoreKernel_zero.measurable.comp (hX i)
  have hZ_ind : iIndepFun Z P :=
    hInd.comp (fun _ x ↦ scoreKernel x 0) (fun _ ↦ continuous_scoreKernel_zero.measurable)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp continuous_scoreKernel_zero.measurable
  have hZ_bdd : ∀ᵐ ω ∂P, |Z 0 ω| ≤ (1 / 2 : ℝ) :=
    Eventually.of_forall fun ω ↦ abs_scoreKernel_le (X 0 ω) 0
  have hZ_mean : ∫ ω, Z 0 ω ∂P = 0 := by
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      continuous_scoreKernel_zero.aestronglyMeasurable
    rw [hlaw 0, ← expectedScore_apply, expectedScore_zero hm] at hmap
    exact hmap.symm
  have hZ_memLp : MemLp (Z 0) 2 P :=
    MemLp.of_bound (hZ_meas 0).aestronglyMeasurable (1 / 2)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernel_le _ _)
  have hZ_var : variance (Z 0) P = scoreVariance m 0 := by
    rw [variance_eq_sub hZ_memLp, hZ_mean, zero_pow two_ne_zero, sub_zero]
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      (continuous_scoreKernel_zero.pow 2).aestronglyMeasurable
    rw [hlaw 0] at hmap
    rw [scoreVariance_apply, expectedScore_zero hm, zero_pow two_ne_zero, sub_zero]
    simpa [Z, Pi.pow_apply] using hmap.symm
  have h_var_pos : 0 < variance (Z 0) P := hZ_var ▸ scoreVariance_zero_pos hm
  have h_klil := ProbabilityTheory.kolmogorov_lil_bounded_iid hZ_meas hZ_ind hZ_ident
    (by norm_num : (0 : ℝ) < 1 / 2) hZ_bdd hZ_mean h_var_pos
  rw [hZ_var] at h_klil
  filter_upwards [h_klil] with ω hω
  have h_eq : (fun n ↦ lilFluct X n ω) = fun n : ℕ ↦
      (∑ i ∈ Finset.range n, Z i ω) / Real.sqrt (2 * (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    ext n
    rw [lilFluct_apply, lilPhi_apply, inv_mul_eq_div]
  rwa [h_eq]

/-- Almost-sure strong law of large numbers for the empirical score derivative `S_n` at `0`:
`empScoreDeriv X n 0 ω → -(2m - 1) / (2(m + 1))`. -/
theorem empScoreDeriv_zero_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empScoreDeriv X n 0 ω) Filter.atTop
      (𝓝 (-((2 * m - 1) / (2 * (m + 1))))) := by
  let W : ℕ → Ω → ℝ := fun i ω ↦ scoreKernelDeriv (X i ω) 0
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦
    continuous_scoreKernelDeriv_zero.measurable.comp (hX i)
  have hW_int : Integrable (W 0) P :=
    Integrable.of_bound (hW_meas 0).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_scoreKernelDeriv_le _ _)
  have hW_iind : iIndepFun W P :=
    hInd.comp (fun _ x ↦ scoreKernelDeriv x 0)
      (fun _ ↦ continuous_scoreKernelDeriv_zero.measurable)
  have hW_ind : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) W) := fun _ _ hij ↦ hW_iind.indepFun hij
  have hW_ident : ∀ i, IdentDistrib (W i) (W 0) P P := fun i ↦
    (identDistrib_of_map_eq hX hlaw i 0).comp continuous_scoreKernelDeriv_zero.measurable
  have hW_mean : ∫ ω, W 0 ω ∂P = -((2 * m - 1) / (2 * (m + 1))) := by
    have hmap := integral_map (μ := P) (hX 0).aemeasurable
      continuous_scoreKernelDeriv_zero.aestronglyMeasurable
    rw [hlaw 0, ← expectedScoreDeriv_apply, expectedScoreDeriv_zero hm] at hmap
    exact hmap.symm
  have hSLLN := ProbabilityTheory.strong_law_ae_real W hW_int hW_ind hW_ident
  rw [hW_mean] at hSLLN
  filter_upwards [hSLLN] with ω hω
  refine hω.congr fun n ↦ ?_
  simp only [W, empScoreDeriv_apply, div_eq_inv_mul]

/-- Deterministic vanishing of the Taylor remainder `T_n^(γ)(ω) → 0` for every `ω` and `γ`. -/
theorem lilRem_tendsto_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (γ : ℝ) (ω : Ω) :
    Tendsto (fun n ↦ lilRem X γ n ω) Filter.atTop (𝓝 0) := by
  have hbound : Tendsto (fun n : ℕ ↦ 3 * γ ^ 2 * (lilPhi n / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_lilPhi_div_nat.const_mul (3 * γ ^ 2)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphi_pos : 0 < lilPhi n := lilPhi_pos hn
  rw [Real.norm_eq_abs, lilRem_apply, abs_mul, abs_of_pos (inv_pos.mpr hphi_pos)]
  calc (lilPhi n)⁻¹ * |∑ i ∈ Finset.range n,
          (scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) - scoreKernel (X i ω) 0 -
            (γ * (lilPhi n / (n : ℝ))) * scoreKernelDeriv (X i ω) 0)|
      ≤ (lilPhi n)⁻¹ * ∑ i ∈ Finset.range n,
          |scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) - scoreKernel (X i ω) 0 -
            (γ * (lilPhi n / (n : ℝ))) * scoreKernelDeriv (X i ω) 0| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hphi_pos.le)
    _ ≤ (lilPhi n)⁻¹ * ∑ _i ∈ Finset.range n, 3 * (γ * (lilPhi n / (n : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦
            scoreKernel_taylor_bound (X i ω) (γ * (lilPhi n / (n : ℝ))))
          (inv_nonneg.mpr hphi_pos.le)
    _ = 3 * γ ^ 2 * (lilPhi n / (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hphi_pos.ne', hn0.ne']

end ComponentLimits

/-! ### 3. Boundedness and Law of the Iterated Logarithm for the Location MLE -/

section MainLIL

private lemma sqrt_scoreVariance_zero_eq {m : ℝ} (hm : 1 / 2 < m) :
    Real.sqrt (scoreVariance m 0) = Real.sqrt (asympVar m) * ((2 * m - 1) / (2 * (m + 1))) := by
  have hasymp : 0 ≤ (m + 1) / (m * (2 * m - 1)) :=
    div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have ha_nonneg : 0 ≤ (2 * m - 1) / (2 * (m + 1)) :=
    div_nonneg (by linarith) (by linarith)
  rw [scoreVariance_zero hm, asympVar_apply, ← Real.sqrt_sq ha_nonneg, ← Real.sqrt_mul hasymp]
  congr 1
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m + 1 ≠ 0 := by linarith
  have h2m : 2 * m - 1 ≠ 0 := by linarith
  field_simp [hm0, hm1, h2m]
  ring

private lemma sqrt_div_log_log_eq {n : ℕ} (hn : 3 ≤ n) :
    Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) =
      Real.sqrt 2 * ((n : ℝ) / lilPhi n) := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hll : 0 < Real.log (Real.log (n : ℝ)) := log_log_pos_of_three_le hn3
  have hphi_pos : 0 < lilPhi n := lilPhi_pos hn
  have hnonneg : 0 ≤ Real.sqrt 2 * ((n : ℝ) / lilPhi n) := by positivity
  rw [← Real.sqrt_sq hnonneg]
  congr 1
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), lilPhi_apply, Real.sq_sqrt (by positivity)]
  field_simp [hn0.ne', hll.ne']

private lemma sqrt_two_mul_sqrt_asympVar {m : ℝ} :
    Real.sqrt 2 * Real.sqrt (asympVar m) = Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) := by
  rw [← Real.sqrt_mul (by norm_num), asympVar_apply]
  congr 1
  ring

private lemma mle_lil_zero_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m 0 1) :
    ∀ᵐ ω ∂P,
      (∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) * mleEval θhat X n ω ≤
          Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) + ε) ∧
      (∀ ε > 0, ∃ᶠ n : ℕ in atTop,
        Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) - ε ≤
          Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) * mleEval θhat X n ω) := by
  have hr_pos : 0 < rM2 m := rM2_pos hm
  set a : ℝ := (2 * m - 1) / (2 * (m + 1)) with ha_def
  have ha_pos : 0 < a := by dsimp [a]; exact div_pos (by linarith) (by linarith)
  set σm : ℝ := Real.sqrt (asympVar m) with hσm_def
  have hsqrt_rel : Real.sqrt (scoreVariance m 0) = σm * a := sqrt_scoreVariance_zero_eq hm
  have hlim_eq : Real.sqrt 2 * σm = Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) :=
    sqrt_two_mul_sqrt_asympVar
  filter_upwards [lilFluct_isBoundedUnder_ae hm hX hInd hlaw,
    lilFluct_limsup_ae hm hX hInd hlaw,
    empScoreDeriv_zero_tendsto_ae hm hX hInd hlaw,
    ae_eventually_goodEvent hm hMLE hX hInd hlaw] with ω ⟨hR_bdd, hR_cobdd⟩ hR_lim hS_lim hA_ev
  have h_scale_mem : ∀ γ : ℝ,
      ∀ᶠ n : ℕ in atTop, γ * (lilPhi n / (n : ℝ)) ∈ Icc (-rM2 m) (rM2 m) := fun γ ↦ by
    have h0 : Tendsto (fun n : ℕ ↦ γ * (lilPhi n / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_lilPhi_div_nat.const_mul γ
    filter_upwards [h0.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hr_pos) hr_pos)] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  constructor
  · intro ε hε
    set ε' : ℝ := ε / Real.sqrt 2
    have hε' : 0 < ε' := by positivity
    set γ : ℝ := σm + ε'
    have hR_ev : ∀ᶠ n : ℕ in atTop, lilFluct X n ω < σm * a + (ε' * a) / 2 := by
      refine Filter.eventually_lt_of_limsup_lt ?_ hR_bdd
      rw [hR_lim, hsqrt_rel]
      linarith [mul_pos hε' ha_pos]
    have hST_lim : Tendsto (fun n ↦ γ * empScoreDeriv X n 0 ω + lilRem X γ n ω) atTop
        (𝓝 (-(σm * a) - ε' * a)) := by
      have h1 : Tendsto (fun n ↦ γ * empScoreDeriv X n 0 ω) atTop (𝓝 (γ * (-a))) :=
        hS_lim.const_mul γ
      have hsum := h1.add (lilRem_tendsto_zero X γ ω)
      have hlim : γ * (-a) + 0 = -(σm * a) - ε' * a := by simp only [γ]; ring
      rwa [hlim] at hsum
    have hST_ev : ∀ᶠ n : ℕ in atTop,
        γ * empScoreDeriv X n 0 ω + lilRem X γ n ω < -(σm * a) - (ε' * a) / 2 :=
      hST_lim.eventually (gt_mem_nhds (by linarith [mul_pos hε' ha_pos]))
    filter_upwards [Filter.eventually_ge_atTop 3, hA_ev, h_scale_mem γ, hR_ev, hST_ev]
      with n hn3 hAn hmem hRn hSTn
    have hphi_pos : 0 < lilPhi n := lilPhi_pos hn3
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdecomp_neg : (lilPhi n)⁻¹ *
        ∑ i ∈ Finset.range n, scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) < 0 := by
      rw [← lil_score_decomp X γ hn3 ω]
      linarith
    have hscore_neg : empScore X n (γ * (lilPhi n / (n : ℝ))) ω < 0 := by
      rw [empScore_apply]
      have hsum_neg :
          ∑ i ∈ Finset.range n, scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) < 0 := by
        have hmul := mul_lt_mul_of_pos_left hdecomp_neg hphi_pos
        rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hphi_pos.ne', one_mul] at hmul
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hn0) hsum_neg
    have hmle_lt : mleEval θhat X n ω < γ * (lilPhi n / (n : ℝ)) :=
      (mleEval_lt_iff_empScore_lt_of_mem_goodEvent hm (by omega)
        ((isLocationMLEFamily_iff.mp hMLE) n (by omega)) hAn hmem).mpr hscore_neg
    have hmul_pos : 0 < Real.sqrt 2 * ((n : ℝ) / lilPhi n) := by positivity
    have hscaled : Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) * mleEval θhat X n ω <
        Real.sqrt 2 * γ := by
      rw [sqrt_div_log_log_eq hn3]
      calc Real.sqrt 2 * ((n : ℝ) / lilPhi n) * mleEval θhat X n ω
          < Real.sqrt 2 * ((n : ℝ) / lilPhi n) * (γ * (lilPhi n / (n : ℝ))) :=
            mul_lt_mul_of_pos_left hmle_lt hmul_pos
        _ = Real.sqrt 2 * γ := by field_simp [hn0.ne', hphi_pos.ne']
    have hrhs : Real.sqrt 2 * γ = Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) + ε := by
      rw [show γ = σm + ε / Real.sqrt 2 from rfl, mul_add, hlim_eq,
        mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    linarith
  · intro ε hε
    set ε' : ℝ := ε / Real.sqrt 2
    have hε' : 0 < ε' := by positivity
    set γ : ℝ := σm - ε'
    have hR_freq : ∃ᶠ n : ℕ in atTop, σm * a - (ε' * a) / 2 < lilFluct X n ω := by
      refine Filter.frequently_lt_of_lt_limsup hR_cobdd ?_
      rw [hR_lim, hsqrt_rel]
      linarith [mul_pos hε' ha_pos]
    have hST_lim : Tendsto (fun n ↦ γ * empScoreDeriv X n 0 ω + lilRem X γ n ω) atTop
        (𝓝 (-(σm * a) + ε' * a)) := by
      have h1 : Tendsto (fun n ↦ γ * empScoreDeriv X n 0 ω) atTop (𝓝 (γ * (-a))) :=
        hS_lim.const_mul γ
      have hsum := h1.add (lilRem_tendsto_zero X γ ω)
      have hlim : γ * (-a) + 0 = -(σm * a) + ε' * a := by simp only [γ]; ring
      rwa [hlim] at hsum
    have hST_ev : ∀ᶠ n : ℕ in atTop,
        -(σm * a) + (ε' * a) / 2 < γ * empScoreDeriv X n 0 ω + lilRem X γ n ω :=
      hST_lim.eventually (lt_mem_nhds (by linarith [mul_pos hε' ha_pos]))
    have h_comb := hR_freq.and_eventually
      ((Filter.eventually_ge_atTop 3).and
        (hA_ev.and ((h_scale_mem γ).and hST_ev)))
    refine h_comb.mono fun n ⟨hRn, hn3, hAn, hmem, hSTn⟩ ↦ ?_
    have hphi_pos : 0 < lilPhi n := lilPhi_pos hn3
    have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdecomp_pos : 0 < (lilPhi n)⁻¹ *
        ∑ i ∈ Finset.range n, scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) := by
      rw [← lil_score_decomp X γ hn3 ω]
      linarith
    have hscore_pos : 0 < empScore X n (γ * (lilPhi n / (n : ℝ))) ω := by
      rw [empScore_apply]
      have hsum_pos :
          0 < ∑ i ∈ Finset.range n, scoreKernel (X i ω) (γ * (lilPhi n / (n : ℝ))) :=
        (mul_pos_iff_of_pos_left (inv_pos.mpr hphi_pos)).mp hdecomp_pos
      exact mul_pos (inv_pos.mpr hn0) hsum_pos
    have hmle_gt : γ * (lilPhi n / (n : ℝ)) < mleEval θhat X n ω :=
      (mleEval_gt_iff_empScore_gt_of_mem_goodEvent hm (by omega)
        ((isLocationMLEFamily_iff.mp hMLE) n (by omega)) hAn hmem).mpr hscore_pos
    have hmul_pos : 0 < Real.sqrt 2 * ((n : ℝ) / lilPhi n) := by positivity
    have hscaled : Real.sqrt 2 * γ <
        Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) * mleEval θhat X n ω := by
      rw [sqrt_div_log_log_eq hn3]
      calc Real.sqrt 2 * γ
          = Real.sqrt 2 * ((n : ℝ) / lilPhi n) * (γ * (lilPhi n / (n : ℝ))) := by
            field_simp [hn0.ne', hphi_pos.ne']
        _ < Real.sqrt 2 * ((n : ℝ) / lilPhi n) * mleEval θhat X n ω :=
            mul_lt_mul_of_pos_left hmle_gt hmul_pos
    have hlhs : Real.sqrt 2 * γ = Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) - ε := by
      rw [show γ = σm - ε / Real.sqrt 2 from rfl, mul_sub, hlim_eq,
        mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num))]
    linarith

/-- Almost-sure upper boundedness and coboundedness of the LIL-normalized location MLE
error sequence for arbitrary location parameter `θ : ℝ`. -/
theorem mle_lil_isBoundedUnder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    ∀ᵐ ω ∂P,
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
        Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) * (mleEval θhat X n ω - θ)) ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦
        Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) * (mleEval θhat X n ω - θ)) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - θ
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (hX i).sub_const θ
  have hIndY : iIndepFun Y P := iIndepFun_sub_const hInd θ
  have hlawY : ∀ i, P.map (Y i) = pearsonVIIMeasure m 0 1 :=
    hasLaw_sub_of_pearsonVIIMeasure hX hlaw
  have hMLE' : IsLocationMLEFamily m (shiftEstimator θ θhat) :=
    isLocationMLEFamily_shift hMLE
  filter_upwards [mle_lil_zero_bounds hm hMLE' hY hIndY hlawY] with ω ⟨h_up, h_lo⟩
  have hfun : (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) *
        mleEval (shiftEstimator θ θhat) Y n ω) =
      fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) *
        (mleEval θhat X n ω - θ) := by
    ext n
    rw [mleEval_shiftEstimator]
  rw [← hfun]
  refine ⟨⟨Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) + 1, by simpa using h_up 1 one_pos⟩,
    ⟨Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) - 1, fun a ha ↦ ?_⟩⟩
  obtain ⟨n, hlo_n, hhi_n⟩ := ((h_lo 1 one_pos).and_eventually ha).exists
  exact hlo_n.trans hhi_n

/-- Law of the iterated logarithm for the Pearson Type VII location maximum likelihood
estimator: almost surely,
`limsup_{n → ∞} √(n / log log n) (θhat_n - θ) = √(2 (m + 1) / (m (2m - 1)))`. -/
theorem mle_law_of_iterated_logarithm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m θ : ℝ} (hm : 1 / 2 < m) {X : ℕ → Ω → ℝ}
    {θhat : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hMLE : IsLocationMLEFamily m θhat)
    (hX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = pearsonVIIMeasure m θ 1) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun n : ℕ ↦
        Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) * (mleEval θhat X n ω - θ))
        Filter.atTop = Real.sqrt (2 * (m + 1) / (m * (2 * m - 1))) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - θ
  have hY : ∀ i, Measurable (Y i) := fun i ↦ (hX i).sub_const θ
  have hIndY : iIndepFun Y P := iIndepFun_sub_const hInd θ
  have hlawY : ∀ i, P.map (Y i) = pearsonVIIMeasure m 0 1 :=
    hasLaw_sub_of_pearsonVIIMeasure hX hlaw
  have hMLE' : IsLocationMLEFamily m (shiftEstimator θ θhat) :=
    isLocationMLEFamily_shift hMLE
  have h_bdd_all := mle_lil_isBoundedUnder hm hMLE' hY hIndY hlawY
  simp only [sub_zero] at h_bdd_all
  filter_upwards [mle_lil_zero_bounds hm hMLE' hY hIndY hlawY, h_bdd_all] with
    ω ⟨h_up, h_lo⟩ ⟨h_bdd, h_cobdd⟩
  have hfun : (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) *
        mleEval (shiftEstimator θ θhat) Y n ω) =
      fun n : ℕ ↦ Real.sqrt ((n : ℝ) / Real.log (Real.log (n : ℝ))) *
        (mleEval θhat X n ω - θ) := by
    ext n
    rw [mleEval_shiftEstimator]
  rw [← hfun]
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le h_cobdd (h_up ε hε))
    (le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [Filter.le_limsup_of_frequently_le (h_lo ε hε) h_bdd])

end MainLIL

end Papers.arxiv_2511_03535

end
