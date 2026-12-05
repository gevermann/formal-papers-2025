module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon van den Akker, Bas J. M. Werker, Bo
   Zhou, "Local Asymptotic Normality for Multi-Armed Bandits", arXiv:2512.12192,
   https://arxiv.org/abs/2512.12192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.MartingaleLAN.Expansion
public import Papers.arxiv_2512_12192.LikelihoodRatio

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Quadratic Expansion of Arm Log-Likelihood Ratios (Proposition 1)

Formalizes Proposition 1 (`\label{prop:likelihood_expansion}`, Equation (2),
`\label{eqn:loglikelihoodratio_sequence}`) of van den Akker, Werker, and Zhou
(`arXiv:2512.12192`, Section 3.1): for every arm $k \in \mathrm{Fin}\,K$ and every
bounded sequence $(u_T)_{T \ge 1}$ in $\mathbb{R}^p$, under $\mathrm{P}^{(T)}_{\theta, 0}$,

$$\Lambda^{(T)}_{\theta, k}(u_T) = u_T^\top \boldsymbol{\Delta}_{k,T} -
\frac{1}{2} u_T^\top \boldsymbol{\mathcal{Q}}_{k,T} u_T + o_{\mathrm{P}}(1).$$

The proof verifies the martingale difference, predictable quadratic variation tightness,
conditional Lindeberg, quadratic-mean remainder, and conditional unbiasedness hypotheses of
Hallin–van den Akker–Werker (2015, Proposition 1) via
`ProbabilityTheory.tendsto_measureReal_sum_log_sub_quad_multivariate`.

## Main declarations

* `Papers.«arxiv-2512.12192».tendsto_rateScale_atTop`,
  `Papers.«arxiv-2512.12192».tendsto_armRate_atTop`
* `Papers.«arxiv-2512.12192».tendsto_measureReal_pathPullCount_div_armRate_sq`,
  `Papers.«arxiv-2512.12192».tight_pathPullCount_div_armRate_sq`
* `Papers.«arxiv-2512.12192».tendsto_measureReal_armLogLikRatio_sub_quad` (Proposition 1, Eq. (2))

## Source correspondence

Corresponds to `banditlimit_LAN.tex` (Section 3.1, lines 473–555):
* Proposition 1 (`\label{prop:likelihood_expansion}`, Eq. (2),
  `\label{eqn:loglikelihoodratio_sequence}`): `tendsto_measureReal_armLogLikRatio_sub_quad`.
* Display (530)–(534) (conditional Lindeberg via dominated convergence):
  `tendsto_arm_score_lindeberg_integral`.
-/

public section

open Filter Finset Matrix MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_12192

/-! ### 1. Asymptotic Rate Divergence and Pull-Count Stabilization -/

section PullCountAsymptotics

/-- The suboptimal pull-count scale $s_T$ diverges to $+\infty$ as $T \to \infty$ in both
sampling regimes. -/
theorem tendsto_rateScale_atTop (regime : SamplingRegime) :
    Tendsto (rateScale regime) atTop atTop := by
  cases regime with
  | logarithmic =>
    exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  | linear =>
    exact tendsto_natCast_atTop_atTop

/-- For every arm $k \in \mathrm{Fin}\,K$, the normalization rate $a_{k,T} \to +\infty$ as
$T \to \infty$. -/
theorem tendsto_armRate_atTop {K : ℕ} (kStar : Fin K) (regime : SamplingRegime) (k : Fin K) :
    Tendsto (armRate kStar regime k) atTop atTop := by
  by_cases hk : k = kStar
  · refine (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).congr fun T ↦ ?_
    simp [armRate_def, hk]
  · refine (Real.tendsto_sqrt_atTop.comp (tendsto_rateScale_atTop regime)).congr fun T ↦ ?_
    simp [armRate_def, hk]

/-- For $T \ge 3$, $a_{k,T}^2$ equals $T$ when $k = k^*$ and $s_T$ when $k \neq k^*$. -/
theorem armRate_sq {K : ℕ} (kStar : Fin K) (regime : SamplingRegime) (k : Fin K)
    {T : ℕ} (hT : 3 ≤ T) :
    (armRate kStar regime k T) ^ 2 = if k = kStar then (T : ℝ) else rateScale regime T := by
  dsimp [armRate_def]
  split_ifs
  · exact Real.sq_sqrt (by positivity)
  · exact Real.sq_sqrt (rateScale_pos regime hT).le

/-- Under Assumption 2 (`IsValidSamplingScheme`), $D_{k,T} / a_{k,T}^2 \to C_k(\theta)$ almost
surely under $\mathrm{P}_\theta$ for every arm $k \in \mathrm{Fin}\,K$. -/
theorem ae_tendsto_infPullCount_div_armRate_sq {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) (k : Fin K) :
    ∀ᵐ ω ∂banditInfiniteMeasure M π hθ,
      Tendsto (fun T : ℕ ↦ (infPullCount k T ω : ℝ) / (armRate kStar regime k T) ^ 2)
        atTop (𝓝 (C k)) := by
  cases regime with
  | logarithmic =>
    by_cases hk : k = kStar
    · subst hk
      filter_upwards [ae_tendsto_pullCount_optArm_div M π hθ k hS] with ω hω
      refine hω.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with T hT
      simp [armRate_sq k .logarithmic k hT]
    · have hlim : ∀ᵐ ω ∂banditInfiniteMeasure M π hθ,
          Tendsto (fun T : ℕ ↦ (infPullCount k T ω : ℝ) / Real.log (T : ℝ)) atTop (𝓝 (C k)) :=
        (hS.2 k hk).2
      filter_upwards [hlim] with ω hω
      refine hω.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with T hT
      simp [armRate_sq kStar .logarithmic k hT, hk, rateScale_def]
  | linear =>
    have hlim : ∀ᵐ ω ∂banditInfiniteMeasure M π hθ,
        Tendsto (fun T : ℕ ↦ (infPullCount k T ω : ℝ) / (T : ℝ)) atTop (𝓝 (C k)) :=
      (hS k).2.2
    filter_upwards [hlim] with ω hω
    refine hω.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with T hT
    rw [armRate_sq kStar .linear k hT]
    by_cases hk : k = kStar <;> simp [hk, rateScale_def]

/-- Projection identity relating finite-horizon `pathPullCount` to `infPullCount`. -/
theorem pathPullCount_proj {K : ℕ} (k : Fin K) (T : ℕ) (ω : ℕ → Fin K × ℝ) :
    pathPullCount k (fun t : Fin T ↦ ω t.1) = infPullCount k T ω := by
  dsimp only [pathPullCount_def, infPullCount_def]
  refine Finset.card_bij (fun (t : Fin T) _ ↦ t.1) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_range.mpr t.2, ht.2⟩
  · intro t₁ _ t₂ _ h
    exact Fin.ext h
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    refine ⟨⟨s, hs.1⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hs.2⟩

/-- Under Assumption 2 (`IsValidSamplingScheme`), $D_{k,T} / a_{k,T}^2 \to C_k(\theta)$ in
$\mathrm{P}^{(T)}_{\theta, 0}$-probability for every arm $k \in \mathrm{Fin}\,K$. -/
theorem tendsto_measureReal_pathPullCount_div_armRate_sq {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) (k : Fin K) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real
      {ω | ε ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (banditInfiniteMeasure M π hθ) :=
    isProbabilityMeasure_banditInfiniteMeasure M π hθ
  have hmeas (T : ℕ) : Measurable (fun ω : ℕ → Fin K × ℝ ↦
      (infPullCount k T ω : ℝ) / (armRate kStar regime k T) ^ 2) := by
    have hinf : Measurable (fun ω : ℕ → Fin K × ℝ ↦ infPullCount k T ω) := by
      have heq : (fun ω : ℕ → Fin K × ℝ ↦ infPullCount k T ω) =
          fun ω ↦ ∑ s ∈ Finset.range T, if (ω s).1 = k then (1 : ℕ) else 0 := by
        ext ω; simp only [infPullCount_def, Finset.card_filter]
      rw [heq]
      refine Finset.measurable_sum _ fun s _ ↦ ?_
      exact Measurable.ite ((MeasurableSet.singleton k).preimage
        (measurable_fst.comp (measurable_pi_apply s))) measurable_const measurable_const
    exact (measurable_from_top.comp hinf).div_const _
  have hlim := MeasureTheory.tendsto_measureReal_dist_ge_of_tendsto_ae
    (fun T ↦ (hmeas T).aemeasurable)
    (ae_tendsto_infPullCount_div_armRate_sq M π hθ kStar hS k) hε
  refine hlim.congr fun T ↦ ?_
  rw [banditPathMeasure_def]
  dsimp only [Measure.real]
  congr 1
  have hproj : Measurable (fun (ω : ℕ → Fin K × ℝ) (t : Fin T) ↦ ω t.1) :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1
  have hpc_meas : Measurable (fun ω : Fin T → Fin K × ℝ ↦ pathPullCount k ω) := by
    have heq : (fun ω : Fin T → Fin K × ℝ ↦ pathPullCount k ω) =
        fun ω ↦ ∑ t : Fin T, if (ω t).1 = k then (1 : ℕ) else 0 := by
      ext ω; dsimp only [pathPullCount_def, pathArm_def]; exact Finset.card_filter _ _
    rw [heq]
    refine Finset.measurable_sum _ fun t _ ↦ ?_
    exact Measurable.ite ((MeasurableSet.singleton k).preimage
      (measurable_fst.comp (measurable_pi_apply t))) measurable_const measurable_const
  have hset : MeasurableSet
      {ω : Fin T → Fin K × ℝ |
        ε ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|} := by
    have hm : Measurable (fun ω : Fin T → Fin K × ℝ ↦
        |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|) :=
      continuous_abs.measurable.comp
        (((measurable_from_top.comp hpc_meas).div_const _).sub_const _)
    exact hm measurableSet_Ici
  rw [Measure.map_apply hproj hset]
  congr 1
  ext ω
  simp [Real.dist_eq, pathPullCount_proj]

/-- Tightness ($O_{\mathrm{P}}(1)$) of $D_{k,T} / a_{k,T}^2$ under
$\mathrm{P}^{(T)}_{\theta, 0}$. -/
theorem tight_pathPullCount_div_armRate_sq {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) (k : Fin K)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ B > 0, ∀ᶠ T in atTop, (banditPathMeasure M π hθ T).real
      {ω | B ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2|} ≤ ζ := by
  refine ⟨|C k| + 1, by positivity, ?_⟩
  filter_upwards [(tendsto_measureReal_pathPullCount_div_armRate_sq M π hθ kStar hS k
    zero_lt_one).eventually (gt_mem_nhds hζ)] with T hT
  have : IsProbabilityMeasure (banditPathMeasure M π hθ T) :=
    isProbabilityMeasure_banditPathMeasure M π hθ T
  have hsub : {ω : Fin T → Fin K × ℝ |
      |C k| + 1 ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2|} ⊆
      {ω : Fin T → Fin K × ℝ |
        1 ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|} := by
    intro ω hω
    change |C k| + 1 ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2| at hω
    change 1 ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2 - C k|
    have htri := abs_sub_abs_le_abs_sub
      ((pathPullCount k ω : ℝ) / (armRate kStar regime k T) ^ 2) (C k)
    linarith
  exact (measureReal_mono hsub).trans hT.le

end PullCountAsymptotics

/-! ### 2. Conditional Lindeberg Score Integral Bound -/

section ConditionalLindebergBound

private lemma tendsto_arm_score_lindeberg_integral {K p : ℕ} (M : ArmParamModel K p)
    {θ : EuclideanSpace ℝ (Fin p)} {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (k : Fin K)
    {u : ℕ → EuclideanSpace ℝ (Fin p)} (hu_bdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ ∫ z, ⟪u n, score k z⟫ ^ 2 *
      (if a n * δ < |⟪u n, score k z⟫| then (1 : ℝ) else 0) ∂(armMeasure M k θ))
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hu_bdd
  let B₀ : ℝ := max B 0
  have hu_le : ∀ n, ‖u n‖ ≤ B₀ := fun n ↦ (hB n).trans (le_max_left B 0)
  obtain ⟨hscore_meas, _, hscore_lp, _, _, _⟩ := (hDQM k)
  let dom : ℝ → ℝ := fun z ↦ B₀ ^ 2 * ‖score k z‖ ^ 2
  have hdom_int : Integrable dom (armMeasure M k θ) :=
    ((memLp_two_iff_integrable_sq_norm hscore_lp.aestronglyMeasurable).mp hscore_lp).const_mul
      (B₀ ^ 2)
  let F : ℕ → ℝ → ℝ := fun n z ↦
    ⟪u n, score k z⟫ ^ 2 * (if a n * δ < |⟪u n, score k z⟫| then (1 : ℝ) else 0)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (armMeasure M k θ) := by
    have hin : Measurable (fun z : ℝ ↦ ⟪u n, score k z⟫) :=
      (continuous_const.inner continuous_id).measurable.comp hscore_meas
    have hind : Measurable (fun z : ℝ ↦ if a n * δ < |⟪u n, score k z⟫| then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_Ioi.preimage (continuous_abs.measurable.comp hin))
        measurable_const measurable_const
    exact ((hin.pow_const 2).mul hind).aestronglyMeasurable
  have hF_bound (n : ℕ) : ∀ᵐ z ∂armMeasure M k θ, ‖F n z‖ ≤ dom z := .of_forall fun z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by
      refine mul_nonneg (sq_nonneg _) ?_
      split_ifs <;> norm_num)]
    have hcs : |⟪u n, score k z⟫| ≤ B₀ * ‖score k z‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hu_le n) (norm_nonneg _))
    have hsq : ⟪u n, score k z⟫ ^ 2 ≤ B₀ ^ 2 * ‖score k z‖ ^ 2 := by
      have : |⟪u n, score k z⟫| ^ 2 ≤ (B₀ * ‖score k z‖) ^ 2 := by gcongr
      simpa [sq_abs, mul_pow] using this
    have hind_le : (if a n * δ < |⟪u n, score k z⟫| then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    calc ⟪u n, score k z⟫ ^ 2 * (if a n * δ < |⟪u n, score k z⟫| then (1 : ℝ) else 0)
        ≤ ⟪u n, score k z⟫ ^ 2 * 1 := mul_le_mul_of_nonneg_left hind_le (sq_nonneg _)
      _ = ⟪u n, score k z⟫ ^ 2 := mul_one _
      _ ≤ dom z := hsq
  have hF_lim : ∀ᵐ z ∂armMeasure M k θ, Tendsto (fun n ↦ F n z) atTop (𝓝 0) := .of_forall fun z ↦ by
    have had : Tendsto (fun n ↦ a n * δ) atTop atTop := ha.atTop_mul_const hδ
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [had.eventually (eventually_ge_atTop (B₀ * ‖score k z‖))] with n hn
    have hcs : |⟪u n, score k z⟫| ≤ B₀ * ‖score k z‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hu_le n) (norm_nonneg _))
    have hnot : ¬ (a n * δ < |⟪u n, score k z⟫|) := not_lt.mpr (hcs.trans hn)
    simp [F, hnot]
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence dom hF_meas hdom_int hF_bound hF_lim

end ConditionalLindebergBound

/-! ### 3. Quadratic Expansion of Arm Log-Likelihood Ratios (Proposition 1) -/

section PropositionOne

private lemma rem_sq_integrable_arm {K p : ℕ} (M : ArmParamModel K p)
    {θ ω : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hθω : θ + ω ∈ M.Θ)
    {score : ℝ → EuclideanSpace ℝ (Fin p)} {r : EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (k : Fin K) (hscore_lp : MemLp score 2 (armMeasure M k θ))
    (hsqrt : ∀ z : ℝ, Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) =
      1 + (1 / 2 : ℝ) * (⟪score z, ω⟫ + r ω z)) :
    Integrable (fun z ↦ (r ω z) ^ 2) (armMeasure M k θ) := by
  have : IsProbabilityMeasure (armMeasure M k θ) := isProbabilityMeasure_armMeasure M k hθ
  have hratio_int : Integrable (fun z ↦ M.f k (θ + ω) z / M.f k θ z) (armMeasure M k θ) := by
    rw [integrable_armMeasure_iff M k hθ]
    have heq : (fun z ↦ M.f k θ z * (M.f k (θ + ω) z / M.f k θ z)) = M.f k (θ + ω) := by
      ext z; exact mul_div_cancel₀ _ (M.pos_f k θ hθ z).ne'
    rw [heq]; exact M.integrable_f k (θ + ω) hθω
  have hSω_lp : MemLp (fun z ↦ ⟪score z, ω⟫) 2 (armMeasure M k θ) :=
    (show (fun z ↦ ⟪score z, ω⟫) = ⇑(innerSL ℝ ω) ∘ score by
      ext z; simp [real_inner_comm]) ▸ (innerSL ℝ ω).comp_memLp' hscore_lp
  have hsr_meas : Measurable (fun z ↦ Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) :=
    ((M.measurable_f k (θ + ω) hθω).sqrt).div ((M.measurable_f k θ hθ).sqrt)
  have hsr_int : Integrable (fun z ↦ Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z))
      (armMeasure M k θ) := by
    refine (hratio_int.add (integrable_const (1 : ℝ))).mono' hsr_meas.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsq' : (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) ^ 2 =
        M.f k (θ + ω) z / M.f k θ z := by
      rw [div_pow, Real.sq_sqrt (M.pos_f k (θ + ω) hθω z).le,
        Real.sq_sqrt (M.pos_f k θ hθ z).le]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) - 1)]
  have hdiff_lp : MemLp (fun z ↦
      2 * (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) - 1) - ⟪score z, ω⟫)
      2 (armMeasure M k θ) := by
    refine MemLp.sub ((memLp_two_iff_integrable_sq
      (((hsr_meas.sub measurable_const).const_mul 2).aestronglyMeasurable)).mpr ?_) hSω_lp
    refine (((hratio_int.const_mul 4).sub (hsr_int.const_mul 8)).add (integrable_const 4)).congr
      (.of_forall fun z ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    have hsq' : (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z)) ^ 2 =
        M.f k (θ + ω) z / M.f k θ z := by
      rw [div_pow, Real.sq_sqrt (M.pos_f k (θ + ω) hθω z).le,
        Real.sq_sqrt (M.pos_f k θ hθ z).le]
    linear_combination -4 * hsq'
  refine (hdiff_lp.integrable_sq).congr (.of_forall fun z ↦ ?_)
  have hsq := hsqrt z
  have hr_eq : r ω z =
      2 * (Real.sqrt (M.f k (θ + ω) z) / Real.sqrt (M.f k θ z) - 1) - ⟪score z, ω⟫ := by
    linarith
  dsimp only; rw [hr_eq]

private lemma sum_indicator_pathArm_eq_pathPullCount {K T : ℕ} (k : Fin K)
    (ω : Fin T → Fin K × ℝ) :
    ∑ j ∈ Finset.range T,
      (if hj : j < T then (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0) =
      (pathPullCount k ω : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range]
  dsimp only [pathPullCount_def]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hk : pathArm t ω = k <;> simp [t.2, hk]

private lemma condExp_ind_sq_sum_tendsto_zero {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) (k : Fin K)
    {N : ℕ → ℕ} (hN_top : Tendsto N atTop atTop) (hN_ge3 : ∀ n, 3 ≤ N n)
    {ℱ : (n : ℕ) → MeasureTheory.Filtration ℕ
      (inferInstance : MeasurableSpace (Fin (N n) → Fin K × ℝ))}
    {Z : (n : ℕ) → ℕ → (Fin (N n) → Fin K × ℝ) → ℝ}
    {c : ℕ → ℝ} (hc_nn : ∀ n, 0 ≤ c n)
    (hc_lim : Tendsto (fun n ↦ (armRate kStar regime k (N n)) ^ 2 * c n) atTop (𝓝 0))
    (hZ_ae : ∀ n, ∀ (j : ℕ) (hj : j < N n),
      ((banditPathMeasure M π hθ (N n))[Z n j | ℱ n j])
        =ᵐ[banditPathMeasure M π hθ (N n)]
        fun ω ↦ (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) * c n)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (banditPathMeasure M π hθ (N n)).real
      {ω | δ ≤ ∑ j ∈ Finset.range (N n),
        ((banditPathMeasure M π hθ (N n))[Z n j | ℱ n j]) ω})
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ζ hζ
  simp only [Real.dist_eq, sub_zero]
  obtain ⟨B, hB_pos, hB_ev⟩ :=
    tight_pathPullCount_div_armRate_sq M π hθ kStar hS k (half_pos hζ)
  have hB_evN : ∀ᶠ n in atTop,
      (banditPathMeasure M π hθ (N n)).real
        {ω | B ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2|} ≤ ζ / 2 :=
    hN_top.eventually hB_ev
  have hc_ev : ∀ᶠ n in atTop, (armRate kStar regime k (N n)) ^ 2 * c n < δ / B :=
    hc_lim.eventually (gt_mem_nhds (div_pos hδ hB_pos))
  filter_upwards [hB_evN, hc_ev] with n hnB hnc
  have : IsProbabilityMeasure (banditPathMeasure M π hθ (N n)) :=
    isProbabilityMeasure_banditPathMeasure M π hθ (N n)
  rw [abs_of_nonneg measureReal_nonneg]
  have ha_ne : (armRate kStar regime k (N n)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (armRate_pos kStar regime k (hN_ge3 n)).ne'
  have hsum_ae : ∀ᵐ ω ∂banditPathMeasure M π hθ (N n),
      ∑ j ∈ Finset.range (N n),
        ((banditPathMeasure M π hθ (N n))[Z n j | ℱ n j]) ω =
        ((pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2) *
          ((armRate kStar regime k (N n)) ^ 2 * c n) := by
    have hall : ∀ j : Fin (N n), ∀ᵐ ω ∂banditPathMeasure M π hθ (N n),
        ((banditPathMeasure M π hθ (N n))[Z n j.1 | ℱ n j.1]) ω =
          (if pathArm j ω = k then (1 : ℝ) else 0) * c n := fun j ↦ hZ_ae n j.1 j.2
    filter_upwards [eventually_all.mpr hall] with ω hω
    calc ∑ j ∈ Finset.range (N n),
            ((banditPathMeasure M π hθ (N n))[Z n j | ℱ n j]) ω
        = ∑ j ∈ Finset.range (N n),
            (if hj : j < N n then
              (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0) * c n := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j < N n := Finset.mem_range.mp hj
          simp only [hj', ↓reduceDIte]
          exact hω ⟨j, hj'⟩
      _ = (∑ j ∈ Finset.range (N n),
            (if hj : j < N n then
              (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0)) * c n := by
          rw [Finset.sum_mul]
      _ = (pathPullCount k ω : ℝ) * c n := by
          rw [sum_indicator_pathArm_eq_pathPullCount]
      _ = ((pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2) *
            ((armRate kStar regime k (N n)) ^ 2 * c n) := by
          rw [← mul_assoc, div_mul_cancel₀ _ ha_ne]
  have hmono : (banditPathMeasure M π hθ (N n)).real
      {ω | δ ≤ ∑ j ∈ Finset.range (N n),
        ((banditPathMeasure M π hθ (N n))[Z n j | ℱ n j]) ω} ≤
      (banditPathMeasure M π hθ (N n)).real
        {ω | B ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2|} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsum_ae] with ω hω hle
    change δ ≤ ∑ j ∈ Finset.range (N n),
      ((banditPathMeasure M π hθ (N n))[Z n j | ℱ n j]) ω at hle
    by_contra hlt
    push Not at hlt
    have hq_nn : 0 ≤ (pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2 := by positivity
    rw [abs_of_nonneg hq_nn] at hlt
    have hprod_lt : ((pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2) *
        ((armRate kStar regime k (N n)) ^ 2 * c n) < δ := by
      calc ((pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2) *
              ((armRate kStar regime k (N n)) ^ 2 * c n)
          ≤ B * ((armRate kStar regime k (N n)) ^ 2 * c n) :=
            mul_le_mul_of_nonneg_right hlt.le (mul_nonneg (sq_nonneg _) (hc_nn n))
        _ < B * (δ / B) := mul_lt_mul_of_pos_left hnc hB_pos
        _ = δ := mul_div_cancel₀ δ hB_pos.ne'
    linarith
  linarith

/-- **Proposition 1 (`\label{prop:likelihood_expansion}`, Equation (2),
`\label{eqn:loglikelihoodratio_sequence}`)**:
under Assumptions 1–2 (`IsDifferentiableInQuadraticMean` and `IsValidSamplingScheme`), for every
arm $k \in \mathrm{Fin}\,K$ and every bounded sequence $(u_T)_{T \ge 1}$ in $\mathbb{R}^p$,
$$\Lambda^{(T)}_{\theta, k}(u_T) = u_T^\top \boldsymbol{\Delta}_{k,T} -
\frac{1}{2} u_T^\top \boldsymbol{\mathcal{Q}}_{k,T} u_T + o_{\mathrm{P}}(1)$$
under $\mathrm{P}^{(T)}_{\theta, 0}$. -/
theorem tendsto_measureReal_armLogLikRatio_sub_quad {K p : ℕ} (M : ArmParamModel K p)
    (π : BanditPolicy K) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ)
    {score : Fin K → ℝ → EuclideanSpace ℝ (Fin p)}
    {r : Fin K → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    (hDQM : IsDifferentiableInQuadraticMean M θ score r) (kStar : Fin K)
    {regime : SamplingRegime} {C : Fin K → ℝ}
    (hS : IsValidSamplingScheme M π hθ kStar regime C) (k : Fin K)
    {u : ℕ → EuclideanSpace ℝ (Fin p)} (hu_bdd : ∃ B : ℝ, ∀ T, ‖u T‖ ≤ B)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun T : ℕ ↦ (banditPathMeasure M π hθ T).real {ω | η ≤
      |armLogLikRatio M θ kStar regime T k (u T) ω -
        (⟪u T, armCentralSeq M θ score kStar regime T k ω⟫ -
          (1 / 2 : ℝ) *
            ⟪u T, (armQuadVar M θ score kStar regime T k ω).toEuclideanLin (u T)⟫)|})
      atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hu_bdd
  let B₀ : ℝ := max B 0
  have hu_le : ∀ T, ‖u T‖ ≤ B₀ := fun T ↦ (hB T).trans (le_max_left B 0)
  have ha_top := tendsto_armRate_atTop kStar regime k
  have hstep_zero : Tendsto (fun T : ℕ ↦ (armRate kStar regime k T)⁻¹ • u T) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ ?_)
      (by simpa only [zero_mul] using ((tendsto_inv_atTop_zero.comp ha_top).mul_const B₀))
    have ha_nn : 0 ≤ (armRate kStar regime k T)⁻¹ :=
      inv_nonneg.mpr (by dsimp [armRate_def]; split_ifs <;> positivity)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha_nn]
    exact mul_le_mul_of_nonneg_left (hu_le T) ha_nn
  have hev_mem : ∀ᶠ T in atTop, θ + (armRate kStar regime k T)⁻¹ • u T ∈ M.Θ := by
    have hnhds : {ω : EuclideanSpace ℝ (Fin p) | θ + ω ∈ M.Θ} ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin p)) :=
      (M.isOpen_Θ.preimage (continuous_const.add continuous_id)).mem_nhds (by simpa using hθ)
    exact hstep_zero.eventually hnhds
  rw [Filter.eventually_atTop] at hev_mem
  obtain ⟨T₀, hT₀⟩ := hev_mem
  let shift : ℕ := max 3 T₀
  suffices hshift : Tendsto (fun n : ℕ ↦ (banditPathMeasure M π hθ (n + shift)).real {ω | η ≤
      |armLogLikRatio M θ kStar regime (n + shift) k (u (n + shift)) ω -
        (⟪u (n + shift), armCentralSeq M θ score kStar regime (n + shift) k ω⟫ -
          (1 / 2 : ℝ) * ⟪u (n + shift),
            (armQuadVar M θ score kStar regime (n + shift) k ω).toEuclideanLin
              (u (n + shift))⟫)|})
      atTop (𝓝 0) by
    exact (tendsto_add_atTop_iff_nat shift).mp hshift
  let N : ℕ → ℕ := fun n ↦ n + shift
  have hN_top : Tendsto N atTop atTop := tendsto_add_atTop_nat shift
  have hN_ge3 (n : ℕ) : 3 ≤ N n := le_trans (le_max_left 3 T₀) (Nat.le_add_left shift n)
  have hN_geT₀ (n : ℕ) : T₀ ≤ N n := le_trans (le_max_right 3 T₀) (Nat.le_add_left shift n)
  have ha_pos (n : ℕ) : 0 < armRate kStar regime k (N n) := armRate_pos kStar regime k (hN_ge3 n)
  let ϑ : ℕ → EuclideanSpace ℝ (Fin p) := fun n ↦ θ + (armRate kStar regime k (N n))⁻¹ • u (N n)
  have hϑ_mem (n : ℕ) : ϑ n ∈ M.Θ := hT₀ (N n) (hN_geT₀ n)
  let Ω : ℕ → Type _ := fun n ↦ Fin (N n) → Fin K × ℝ
  let P : (n : ℕ) → Measure (Ω n) := fun n ↦ banditPathMeasure M π hθ (N n)
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) :=
    fun n ↦ isProbabilityMeasure_banditPathMeasure M π hθ (N n)
  let ℱ : (n : ℕ) → MeasureTheory.Filtration ℕ
      (inferInstance : MeasurableSpace (Ω n)) := fun n ↦
    { seq := fun j ↦ if hj : j < N n then pathPreFiltration K (N n) ⟨j, hj⟩ else inferInstance
      mono' := fun i j hij ↦ by
        change (if hi : i < N n then pathPreFiltration K (N n) ⟨i, hi⟩ else inferInstance) ≤
          if hj : j < N n then pathPreFiltration K (N n) ⟨j, hj⟩ else inferInstance
        split_ifs with hi hj hj
        · exact pathPreFiltration_mono (Fin.mk_le_mk.mpr hij)
        · exact pathPreFiltration_le ⟨i, hi⟩
        · omega
        · exact le_rfl
      le' := fun j ↦ by
        change (if hj : j < N n then pathPreFiltration K (N n) ⟨j, hj⟩ else inferInstance) ≤
          (inferInstance : MeasurableSpace (Ω n))
        split_ifs with hj
        · exact pathPreFiltration_le ⟨j, hj⟩
        · exact le_rfl }
  let ind : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if hj : j < N n then (if pathArm ⟨j, hj⟩ ω = k then 1 else 0) else 0
  let L : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if hj : j < N n then
      1 + ind n j ω * (M.f k (ϑ n) (pathReward ⟨j, hj⟩ ω) / M.f k θ (pathReward ⟨j, hj⟩ ω) - 1)
    else 1
  let S : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin p) := fun n j ω ↦
    if hj : j < N n then
      ((armRate kStar regime k (N n))⁻¹ * ind n j ω) • score k (pathReward ⟨j, hj⟩ ω)
    else 0
  let R : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if hj : j < N n then
      ind n j ω * r k ((armRate kStar regime k (N n))⁻¹ • u (N n)) (pathReward ⟨j, hj⟩ ω)
    else 0
  have : IsProbabilityMeasure (armMeasure M k θ) := isProbabilityMeasure_armMeasure M k hθ
  obtain ⟨hscore_meas, hr_meas, hscore_lp, _, hsqrt_dqm, hr_o⟩ := (hDQM k)
  have hscore_coord_meas (a : Fin p) : Measurable (fun z ↦ score k z a) := by
    have heq : (fun z ↦ score k z a) =
        ⇑(innerSL ℝ (EuclideanSpace.single a 1)) ∘ score k := by
      ext z; simp [EuclideanSpace.inner_single_left]
    rw [heq]
    exact (innerSL ℝ (EuclideanSpace.single a 1)).measurable.comp hscore_meas
  have hscore_coord_lp (a : Fin p) : MemLp (fun z ↦ score k z a) 2 (armMeasure M k θ) := by
    have hcomp : (fun z ↦ score k z a) = ⇑(innerSL ℝ (EuclideanSpace.single a 1)) ∘ score k := by
      ext z; simp [EuclideanSpace.inner_single_left]
    rw [hcomp]
    exact (innerSL ℝ (EuclideanSpace.single a 1)).comp_memLp' hscore_lp
  have hscore_coord_int (a : Fin p) : Integrable (fun z ↦ score k z a) (armMeasure M k θ) :=
    (hscore_coord_lp a).integrable one_le_two
  have hscore_prod_int (a b : Fin p) :
      Integrable (fun z ↦ score k z a * score k z b) (armMeasure M k θ) :=
    (hscore_coord_lp a).integrable_mul (hscore_coord_lp b)
  -- Verify hypotheses of Hallin-van den Akker-Werker multivariate martingale LLR expansion
  have hL_nn : ∀ n, ∀ j < N n, 0 ≤ᵐ[P n] L n j := fun n j hj ↦ .of_forall fun ω ↦ by
    dsimp only [L, ind]
    simp only [hj, ↓reduceDIte]
    by_cases hk : pathArm ⟨j, hj⟩ ω = k
    · simp only [hk, ↓reduceIte, one_mul, add_sub_cancel]
      exact div_nonneg (M.pos_f k (ϑ n) (hϑ_mem n) _).le (M.pos_f k θ hθ _).le
    · simp [hk]
  have hR_sm : ∀ n, ∀ j < N n, StronglyMeasurable[ℱ n (j + 1)] (R n j) := fun n j hj ↦ by
    dsimp only [R, ind]
    simp only [hj, ↓reduceDIte]
    have hFj : pathFiltration K (N n) (j + 1) ≤ (ℱ n) (j + 1) := by
      dsimp only [ℱ]
      split_ifs with hj1
      · exact pathFiltration_le_pathPreFiltration ⟨j + 1, hj1⟩
      · exact (pathFiltration K (N n)).le (j + 1)
    refine StronglyMeasurable.mono ?_ hFj
    let g_step : Fin K × ℝ → ℝ := fun p ↦
      (if p.1 = k then (1 : ℝ) else 0) * r k ((armRate kStar regime k (N n))⁻¹ • u (N n)) p.2
    have hg_step : Measurable g_step :=
      (Measurable.ite ((MeasurableSet.singleton k).preimage measurable_fst)
        measurable_const measurable_const).mul
        ((hr_meas _).comp measurable_snd)
    have hcoord_meas : Measurable[pathFiltration K (N n) (j + 1)]
        ((fun x : {s : Fin (N n) // s.1 < j + 1} → Fin K × ℝ ↦
          x ⟨⟨j, hj⟩, Nat.lt_succ_self j⟩) ∘ pathPrefix (N n) (j + 1)) :=
      (measurable_pi_apply (⟨⟨j, hj⟩, Nat.lt_succ_self j⟩ :
        {s : Fin (N n) // s.1 < j + 1})).comp
        (comap_measurable (pathPrefix (K := K) (N n) (j + 1)))
    exact hg_step.stronglyMeasurable.comp_measurable hcoord_meas
  have hR_mem : ∀ n, ∀ j < N n, MemLp (R n j) 2 (P n) := fun n j hj ↦ by
    let ω_step := (armRate kStar regime k (N n))⁻¹ • u (N n)
    have hrem_sq_arm : Integrable (fun z ↦ (r k ω_step z) ^ 2) (armMeasure M k θ) :=
      rem_sq_integrable_arm M hθ (hϑ_mem n) k hscore_lp (hsqrt_dqm ω_step (hϑ_mem n))
    have hR_sq_int : Integrable (fun ω : Ω n ↦ R n j ω ^ 2) (P n) := by
      have heq : (fun ω : Ω n ↦ R n j ω ^ 2) = fun ω ↦
          (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) *
            (r k ω_step (pathReward ⟨j, hj⟩ ω)) ^ 2 := by
        ext ω
        dsimp only [R, ind, ω_step]
        simp only [hj, ↓reduceDIte]
        by_cases hk : pathArm ⟨j, hj⟩ ω = k <;> simp [hk]
      rw [heq]
      exact integrable_indicator_pathArm_mul_pathReward M π hθ ⟨j, hj⟩ k
        ((hr_meas ω_step).pow_const 2) hrem_sq_arm
    exact (memLp_two_iff_integrable_sq
      ((hR_sm n j hj).mono ((ℱ n).le (j + 1))).aestronglyMeasurable).mpr hR_sq_int
  have hS_mda : IsMartingaleDiffArray S ℱ N P :=
    isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
      have hS_sm : StronglyMeasurable[ℱ n (j + 1)] (S n j) := by
        dsimp only [S, ind]
        simp only [hj, ↓reduceDIte]
        have hFj : pathFiltration K (N n) (j + 1) ≤ (ℱ n) (j + 1) := by
          dsimp only [ℱ]
          split_ifs with hj1
          · exact pathFiltration_le_pathPreFiltration ⟨j + 1, hj1⟩
          · exact (pathFiltration K (N n)).le (j + 1)
        refine StronglyMeasurable.mono ?_ hFj
        let g_step : Fin K × ℝ → EuclideanSpace ℝ (Fin p) := fun p ↦
          ((armRate kStar regime k (N n))⁻¹ * (if p.1 = k then (1 : ℝ) else 0)) • score k p.2
        have hg_step : Measurable g_step := by
          have h1 : Measurable (fun p : Fin K × ℝ ↦
              (armRate kStar regime k (N n))⁻¹ * (if p.1 = k then (1 : ℝ) else 0)) :=
            measurable_const.mul
              (Measurable.ite ((MeasurableSet.singleton k).preimage measurable_fst)
                measurable_const measurable_const)
          exact h1.smul (hscore_meas.comp measurable_snd)
        have hcoord_meas : Measurable[pathFiltration K (N n) (j + 1)]
            ((fun x : {s : Fin (N n) // s.1 < j + 1} → Fin K × ℝ ↦
              x ⟨⟨j, hj⟩, Nat.lt_succ_self j⟩) ∘ pathPrefix (N n) (j + 1)) :=
          (measurable_pi_apply (⟨⟨j, hj⟩, Nat.lt_succ_self j⟩ :
            {s : Fin (N n) // s.1 < j + 1})).comp
            (comap_measurable (pathPrefix (K := K) (N n) (j + 1)))
        exact hg_step.stronglyMeasurable.comp_measurable hcoord_meas
      have hS_sq_int : Integrable (fun ω : Ω n ↦ ‖S n j ω‖ ^ 2) (P n) := by
        have heq : (fun ω : Ω n ↦ ‖S n j ω‖ ^ 2) = fun ω ↦
            (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) *
              (((armRate kStar regime k (N n))⁻¹) ^ 2 * ‖score k (pathReward ⟨j, hj⟩ ω)‖ ^ 2) := by
          ext ω
          dsimp only [S, ind]
          simp only [hj, ↓reduceDIte, norm_smul, Real.norm_eq_abs]
          have hind_nn : 0 ≤ (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (ha_pos n).le) hind_nn)]
          by_cases hk : pathArm ⟨j, hj⟩ ω = k <;> simp [hk, mul_pow]
        rw [heq]
        exact integrable_indicator_pathArm_mul_pathReward M π hθ ⟨j, hj⟩ k
          ((hscore_meas.norm.pow_const 2).const_mul _)
          (((memLp_two_iff_integrable_sq_norm hscore_lp.aestronglyMeasurable).mp
            hscore_lp).const_mul _)
      have hS_mem : MemLp (S n j) 2 (P n) :=
        (memLp_two_iff_integrable_sq_norm
          (hS_sm.mono ((ℱ n).le (j + 1))).aestronglyMeasurable).mpr hS_sq_int
      refine ⟨hS_sm, hS_mem, hS_mem.integrable one_le_two, ?_⟩
      have hcoord (a : Fin p) : ∀ᵐ ω ∂P n, ((P n)[S n j | ℱ n j]) ω a = 0 := by
        let φ : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single a 1)
        have hcomm := φ.comp_condExp_comm (m := ℱ n j) (hS_mem.integrable one_le_two)
        have hcomp_eq : (φ ∘ S n j) = fun ω ↦
            (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) *
              ((armRate kStar regime k (N n))⁻¹ * score k (pathReward ⟨j, hj⟩ ω) a) := by
          ext ω
          dsimp only [φ, Function.comp_apply, S, ind]
          simp only [hj, ↓reduceDIte, innerSL_apply_apply]
          rw [inner_smul_right, EuclideanSpace.inner_single_left]
          simp only [map_one, one_mul]
          ring
        have hpull := condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ ⟨j, hj⟩ k
          ((hscore_coord_meas a).const_mul (armRate kStar regime k (N n))⁻¹)
          ((hscore_coord_int a).const_mul (armRate kStar regime k (N n))⁻¹)
        have hℱj : ℱ n j = pathPreFiltration K (N n) ⟨j, hj⟩ := by simp [ℱ, hj]
        filter_upwards [hcomm, hℱj ▸ hpull] with ω hc hp
        have hc' : ((P n)[S n j | ℱ n j]) ω a = ((P n)[φ ∘ S n j | ℱ n j]) ω := by
          simpa [φ, EuclideanSpace.inner_single_left] using hc
        rw [hc', hcomp_eq, hp, integral_const_mul]
        have hscore_zero : ∫ z, score k z a ∂(armMeasure M k θ) = 0 := by
          have hcomm_int := φ.integral_comp_comm (hscore_lp.integrable one_le_two)
          rw [integral_score_eq_zero M hθ hDQM k, map_zero] at hcomm_int
          simpa [φ, EuclideanSpace.inner_single_left] using hcomm_int
        simp [hscore_zero]
      filter_upwards [eventually_all.mpr hcoord] with ω hω
      ext a
      exact hω a
  have hsqrt_all : ∀ n, ∀ j < N n, ∀ᵐ ω ∂P n,
      Real.sqrt (L n j ω) = 1 + (⟪u (N n), S n j ω⟫ + R n j ω) / 2 := fun n j hj ↦
    .of_forall fun ω ↦ by
      dsimp only [L, S, R, ind, ϑ]
      simp only [hj, ↓reduceDIte]
      by_cases hk : pathArm ⟨j, hj⟩ ω = k
      · simp only [hk, ↓reduceIte, one_mul, add_sub_cancel, mul_one]
        have hsq := hsqrt_dqm ((armRate kStar regime k (N n))⁻¹ • u (N n)) (hϑ_mem n)
          (pathReward ⟨j, hj⟩ ω)
        rw [Real.sqrt_div (M.pos_f k _ (hϑ_mem n) _).le, hsq, inner_smul_right,
          inner_smul_right, real_inner_comm (u (N n))]
        ring
      · simp [hk]
  have hcov_ae (n : ℕ) (a b : Fin p) :
      (fun ω ↦ rowPredictableCovMatrix S ℱ N P n ω a b)
        =ᵐ[P n] fun ω ↦ armQuadVar M θ score kStar regime (N n) k ω a b := by
    have hterm (j : Fin (N n)) : ∀ᵐ ω ∂P n,
        ((P n)[fun ω' ↦ S n j.1 ω' a * S n j.1 ω' b | ℱ n j.1]) ω =
          (if pathArm j ω = k then (1 : ℝ) else 0) *
            (((armRate kStar regime k (N n))⁻¹) ^ 2 * fisherInfoMatrix M θ score k a b) := by
      have heq : (fun ω' : Ω n ↦ S n j.1 ω' a * S n j.1 ω' b) = fun ω' ↦
          (if pathArm j ω' = k then (1 : ℝ) else 0) *
            (((armRate kStar regime k (N n))⁻¹) ^ 2 *
              (score k (pathReward j ω') a * score k (pathReward j ω') b)) := by
        ext ω'
        dsimp only [S, ind]
        simp only [j.2, ↓reduceDIte]
        by_cases hk : pathArm j ω' = k <;> simp [hk]; ring
      have hpull := condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ j k
        (((hscore_coord_meas a).mul (hscore_coord_meas b)).const_mul
          (((armRate kStar regime k (N n))⁻¹) ^ 2))
        ((hscore_prod_int a b).const_mul (((armRate kStar regime k (N n))⁻¹) ^ 2))
      have hℱj : ℱ n j.1 = pathPreFiltration K (N n) j := by simp [ℱ, j.2]
      rw [heq, hℱj]
      filter_upwards [hpull] with ω hω
      dsimp only [Pi.mul_apply] at hω
      rw [hω, integral_const_mul, fisherInfoMatrix_apply]
    filter_upwards [eventually_all.mpr hterm] with ω hω
    rw [rowPredictableCovMatrix_apply]
    calc ∑ j ∈ Finset.range (N n),
            ((P n)[fun ω' ↦ S n j ω' a * S n j ω' b | ℱ n j]) ω
        = ∑ j ∈ Finset.range (N n),
            (if hj : j < N n then (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0) *
              (((armRate kStar regime k (N n))⁻¹) ^ 2 * fisherInfoMatrix M θ score k a b) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' : j < N n := Finset.mem_range.mp hj
          simp only [hj', ↓reduceDIte]
          exact hω ⟨j, hj'⟩
      _ = (∑ j ∈ Finset.range (N n),
            (if hj : j < N n then (if pathArm ⟨j, hj⟩ ω = k then (1 : ℝ) else 0) else 0)) *
            (((armRate kStar regime k (N n))⁻¹) ^ 2 * fisherInfoMatrix M θ score k a b) := by
          rw [Finset.sum_mul]
      _ = armQuadVar M θ score kStar regime (N n) k ω a b := by
          rw [sum_indicator_pathArm_eq_pathPullCount, armQuadVar_def]
          simp only [Matrix.smul_apply, smul_eq_mul]
          rw [inv_pow]
          ring
  have hcov_tight : ∀ a b : Fin p, ∀ ζ > 0, ∃ M_b > 0, ∀ᶠ n in atTop,
      (P n).real {ω | M_b ≤ |rowPredictableCovMatrix S ℱ N P n ω a b|} ≤ ζ := by
    intro a b ζ hζ
    let J_ab : ℝ := |fisherInfoMatrix M θ score k a b| + 1
    have hJ_pos : 0 < J_ab := by positivity
    obtain ⟨B_q, hBq_pos, hBq_ev⟩ :=
      tight_pathPullCount_div_armRate_sq M π hθ kStar hS k hζ
    refine ⟨B_q * J_ab, mul_pos hBq_pos hJ_pos, ?_⟩
    filter_upwards [hN_top.eventually hBq_ev] with n hn
    have hsub : {ω : Ω n | B_q * J_ab ≤ |rowPredictableCovMatrix S ℱ N P n ω a b|} ≤ᵐ[P n]
        {ω : Ω n | B_q ≤ |(pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2|} := by
      filter_upwards [hcov_ae n a b] with ω hω hle
      change B_q * J_ab ≤ |rowPredictableCovMatrix S ℱ N P n ω a b| at hle
      rw [hω, armQuadVar_def] at hle
      simp only [Matrix.smul_apply, smul_eq_mul] at hle
      rw [abs_mul] at hle
      by_contra hlt
      push Not at hlt
      have hprod : |(pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2| *
          |fisherInfoMatrix M θ score k a b| < B_q * J_ab := by
        calc |(pathPullCount k ω : ℝ) / (armRate kStar regime k (N n)) ^ 2| *
                |fisherInfoMatrix M θ score k a b|
            ≤ B_q * |fisherInfoMatrix M θ score k a b| :=
              mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
          _ < B_q * J_ab := mul_lt_mul_of_pos_left (lt_add_one _) hBq_pos
      linarith
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans hn
  have hL_cond : IsCondLindebergArray (fun n j ω ↦ ⟪u (N n), S n j ω⟫) ℱ N P :=
    isCondLindebergArray_iff.mpr fun ε hε δ hδ ↦ by
      let g_L : ℕ → ℝ → ℝ := fun n z ↦
        ((armRate kStar regime k (N n))⁻¹) ^ 2 *
          (⟪u (N n), score k z⟫ ^ 2 *
            (if armRate kStar regime k (N n) * ε < |⟪u (N n), score k z⟫| then (1 : ℝ) else 0))
      let c_L : ℕ → ℝ := fun n ↦ ∫ z, g_L n z ∂(armMeasure M k θ)
      have hg_L_meas (n : ℕ) : Measurable (g_L n) := by
        have hin : Measurable (fun z : ℝ ↦ ⟪u (N n), score k z⟫) :=
          (continuous_const.inner continuous_id).measurable.comp hscore_meas
        exact measurable_const.mul ((hin.pow_const 2).mul
          (Measurable.ite (measurableSet_Ioi.preimage (continuous_abs.measurable.comp hin))
            measurable_const measurable_const))
      have hg_L_int (n : ℕ) : Integrable (g_L n) (armMeasure M k θ) := by
        have hS_in_lp : MemLp (fun z ↦ ⟪u (N n), score k z⟫) 2 (armMeasure M k θ) :=
          (show (fun z ↦ ⟪u (N n), score k z⟫) = ⇑(innerSL ℝ (u (N n))) ∘ score k by rfl) ▸
            (innerSL ℝ (u (N n))).comp_memLp' hscore_lp
        refine ((hS_in_lp.integrable_sq).const_mul (((armRate kStar regime k (N n))⁻¹) ^ 2)).mono'
          (hg_L_meas n).aestronglyMeasurable (.of_forall fun z ↦ ?_)
        dsimp only [g_L]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)))]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hind_le : (if armRate kStar regime k (N n) * ε < |⟪u (N n), score k z⟫|
            then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
        nlinarith [sq_nonneg ⟪u (N n), score k z⟫]
      have hc_L_lim : Tendsto (fun n ↦ (armRate kStar regime k (N n)) ^ 2 * c_L n) atTop (𝓝 0) := by
        have heq : (fun n ↦ (armRate kStar regime k (N n)) ^ 2 * c_L n) = fun n ↦
            ∫ z, ⟪u (N n), score k z⟫ ^ 2 *
              (if armRate kStar regime k (N n) * ε < |⟪u (N n), score k z⟫| then (1 : ℝ) else 0)
              ∂(armMeasure M k θ) := by
          ext n
          dsimp only [c_L, g_L]
          rw [integral_const_mul, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (ha_pos n).ne', one_pow, one_mul]
        rw [heq]
        exact tendsto_arm_score_lindeberg_integral M hDQM k ⟨B, fun n ↦ hB (N n)⟩
          (ha_top.comp hN_top) hε
      refine condExp_ind_sq_sum_tendsto_zero M π hθ kStar hS k hN_top hN_ge3
        (fun n ↦ integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)))
        hc_L_lim (fun n j hj ↦ ?_) hδ
      have hterm_eq : (fun ω' : Ω n ↦ ⟪u (N n), S n j ω'⟫ ^ 2 *
          {ω'' | ε < |⟪u (N n), S n j ω''⟫|}.indicator (1 : Ω n → ℝ) ω') = fun ω' ↦
          (if pathArm ⟨j, hj⟩ ω' = k then (1 : ℝ) else 0) * g_L n (pathReward ⟨j, hj⟩ ω') := by
        ext ω'
        dsimp only [S, ind, g_L]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hj, ↓reduceDIte]
        by_cases hk : pathArm ⟨j, hj⟩ ω' = k
        · simp only [hk, ↓reduceIte, mul_one, one_mul, inner_smul_right, mul_pow]
          have hpos_inv : 0 < (armRate kStar regime k (N n))⁻¹ := inv_pos.mpr (ha_pos n)
          have hiff : ε < |(armRate kStar regime k (N n))⁻¹ *
                ⟪u (N n), score k (pathReward ⟨j, hj⟩ ω')⟫| ↔
              armRate kStar regime k (N n) * ε <
                |⟪u (N n), score k (pathReward ⟨j, hj⟩ ω')⟫| := by
            rw [abs_mul, abs_of_pos hpos_inv, inv_mul_eq_div, lt_div_iff₀' (ha_pos n)]
          by_cases hbig : armRate kStar regime k (N n) * ε <
              |⟪u (N n), score k (pathReward ⟨j, hj⟩ ω')⟫|
          · simp only [hiff.mpr hbig, ↓reduceIte, hbig, mul_one]
          · simp only [mt hiff.mp hbig, ↓reduceIte, hbig, mul_zero]
        · simp [hk, not_lt.mpr hε.le]
      rw [hterm_eq]
      have hℱj : ℱ n j = pathPreFiltration K (N n) ⟨j, hj⟩ := by simp [ℱ, hj]
      rw [hℱj]
      exact condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ ⟨j, hj⟩ k
        (hg_L_meas n) (hg_L_int n)
  have hR_cond : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤ ∑ j ∈ Finset.range (N n),
      ((P n)[fun ω' ↦ R n j ω' ^ 2 | ℱ n j]) ω}) atTop (𝓝 0) := by
    intro δ hδ
    let ω_step : ℕ → EuclideanSpace ℝ (Fin p) :=
      fun n ↦ (armRate kStar regime k (N n))⁻¹ • u (N n)
    let c_R : ℕ → ℝ := fun n ↦ ∫ z, (r k (ω_step n) z) ^ 2 ∂(armMeasure M k θ)
    have hrem_int (n : ℕ) : Integrable (fun z ↦ (r k (ω_step n) z) ^ 2) (armMeasure M k θ) :=
      rem_sq_integrable_arm M hθ (hϑ_mem n) k hscore_lp (hsqrt_dqm (ω_step n) (hϑ_mem n))
    have hc_R_lim : Tendsto (fun n ↦ (armRate kStar regime k (N n)) ^ 2 * c_R n) atTop (𝓝 0) := by
      let bound : ℕ → ℝ := fun n ↦ B₀ ^ 2 *
        if u (N n) = 0 then 0
        else (∫ z, (r k (ω_step n) z) ^ 2 ∂(armMeasure M k θ)) / ‖ω_step n‖ ^ 2
      have hbound_lim : Tendsto bound atTop (𝓝 0) := by
        have hquot_lim : Tendsto (fun n ↦
            if u (N n) = 0 then (0 : ℝ)
            else (∫ z, (r k (ω_step n) z) ^ 2 ∂(armMeasure M k θ)) / ‖ω_step n‖ ^ 2)
            atTop (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr_o ε hε
          have hstep_N : Tendsto ω_step atTop (𝓝 0) := hstep_zero.comp hN_top
          filter_upwards [hstep_N.eventually (Metric.ball_mem_nhds 0 hδ₀_pos)] with n hn
          simp only [Real.dist_eq, sub_zero]
          by_cases hu0 : u (N n) = 0
          · simp [hu0, hε]
          · have hω_ne : ω_step n ≠ 0 := smul_ne_zero (inv_ne_zero (ha_pos n).ne') hu0
            simp only [hu0, ↓reduceIte]
            have hdist := hδ₀ hω_ne (by simpa [dist_zero_right] using hn)
            simpa only [Real.dist_eq, sub_zero] using hdist
        simpa [bound] using hquot_lim.const_mul (B₀ ^ 2)
      refine squeeze_zero (fun n ↦ mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)) (fun n ↦ ?_) hbound_lim
      dsimp only [c_R, bound]
      by_cases hu0 : u (N n) = 0
      · have hω0 : ω_step n = 0 := by simp [ω_step, hu0]
        have hr0 : ∀ z, r k 0 z = 0 := fun z ↦ by
          have hsq := hsqrt_dqm 0 (by simpa only [add_zero] using hθ) z
          simp only [add_zero, inner_zero_right, zero_add] at hsq
          rw [div_self (Real.sqrt_pos.mpr (M.pos_f k θ hθ z)).ne'] at hsq
          linarith
        simp [hω0, hr0, hu0]
      · simp only [hu0, ↓reduceIte]
        have hω_ne : ω_step n ≠ 0 := smul_ne_zero (inv_ne_zero (ha_pos n).ne') hu0
        have hnorm_sq : ‖ω_step n‖ ^ 2 ≤ ((armRate kStar regime k (N n))⁻¹) ^ 2 * B₀ ^ 2 := by
          dsimp only [ω_step]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (ha_pos n).le), mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu_le (N n)) 2)
            (sq_nonneg _)
        have hq_nn : 0 ≤ (∫ z, (r k (ω_step n) z) ^ 2 ∂(armMeasure M k θ)) / ‖ω_step n‖ ^ 2 :=
          div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
        calc (armRate kStar regime k (N n)) ^ 2 *
                ∫ z, (r k (ω_step n) z) ^ 2 ∂(armMeasure M k θ)
            = ((armRate kStar regime k (N n)) ^ 2 * ‖ω_step n‖ ^ 2) *
                ((∫ z, (r k (ω_step n) z) ^ 2 ∂(armMeasure M k θ)) / ‖ω_step n‖ ^ 2) := by
              rw [mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hω_ne))]
          _ ≤ ((armRate kStar regime k (N n)) ^ 2 *
                (((armRate kStar regime k (N n))⁻¹) ^ 2 * B₀ ^ 2)) *
                ((∫ z, (r k (ω_step n) z) ^ 2 ∂(armMeasure M k θ)) / ‖ω_step n‖ ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)) hq_nn
          _ = B₀ ^ 2 * ((∫ z, (r k (ω_step n) z) ^ 2 ∂(armMeasure M k θ)) / ‖ω_step n‖ ^ 2) := by
              have h1 : (armRate kStar regime k (N n)) ^ 2 *
                  (((armRate kStar regime k (N n))⁻¹) ^ 2 * B₀ ^ 2) = B₀ ^ 2 := by
                rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ha_pos n).ne', one_pow, one_mul]
              rw [h1]
    refine condExp_ind_sq_sum_tendsto_zero M π hθ kStar hS k hN_top hN_ge3
      (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hc_R_lim (fun n j hj ↦ ?_) hδ
    have heq : (fun ω' : Ω n ↦ R n j ω' ^ 2) = fun ω' ↦
        (if pathArm ⟨j, hj⟩ ω' = k then (1 : ℝ) else 0) *
          (r k (ω_step n) (pathReward ⟨j, hj⟩ ω')) ^ 2 := by
      ext ω'
      dsimp only [R, ind, ω_step]
      simp only [hj, ↓reduceDIte]
      by_cases hk : pathArm ⟨j, hj⟩ ω' = k <;> simp [hk]
    rw [heq]
    have hℱj : ℱ n j = pathPreFiltration K (N n) ⟨j, hj⟩ := by simp [ℱ, hj]
    rw [hℱj]
    exact condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ ⟨j, hj⟩ k
      ((hr_meas (ω_step n)).pow_const 2) (hrem_int n)
  have hbias : ∀ δ > 0, Tendsto (fun n ↦ (P n).real {ω | δ ≤
      |∑ j ∈ Finset.range (N n), (1 - ((P n)[L n j | ℱ n j]) ω)|}) atTop (𝓝 0) := by
    intro δ hδ
    refine tendsto_const_nhds.congr fun n ↦ ?_
    symm
    have hzero_ae : ∀ᵐ ω ∂P n,
        ∑ j ∈ Finset.range (N n), (1 - ((P n)[L n j | ℱ n j]) ω) = 0 := by
      have hall : ∀ j : Fin (N n), ∀ᵐ ω ∂P n, ((P n)[L n j.1 | ℱ n j.1]) ω = 1 := fun j ↦ by
        have : IsProbabilityMeasure (armMeasure M k θ) := isProbabilityMeasure_armMeasure M k hθ
        let g_d : ℝ → ℝ := fun z ↦ M.f k (ϑ n) z / M.f k θ z - 1
        have hg_d_meas : Measurable g_d :=
          ((M.measurable_f k (ϑ n) (hϑ_mem n)).div (M.measurable_f k θ hθ)).sub measurable_const
        have hg_d_int : Integrable g_d (armMeasure M k θ) := by
          have hr_int : Integrable (fun z ↦ M.f k (ϑ n) z / M.f k θ z) (armMeasure M k θ) := by
            rw [integrable_armMeasure_iff M k hθ]
            have heq : (fun z ↦ M.f k θ z * (M.f k (ϑ n) z / M.f k θ z)) = M.f k (ϑ n) := by
              ext z; exact mul_div_cancel₀ _ (M.pos_f k θ hθ z).ne'
            rw [heq]; exact M.integrable_f k (ϑ n) (hϑ_mem n)
          exact hr_int.sub (integrable_const 1)
        have hL_eq : L n j.1 =
            (fun _ : Ω n ↦ (1 : ℝ)) + fun ω' : Ω n ↦
              (if pathArm j ω' = k then (1 : ℝ) else 0) * g_d (pathReward j ω') := by
          ext ω'
          dsimp only [L, ind, g_d]
          simp only [j.2, ↓reduceDIte]
          rfl
        have hℱj : ℱ n j.1 = pathPreFiltration K (N n) j := by simp [ℱ, j.2]
        have hpull := condExp_indicator_pathArm_mul_pathReward_of_arm_ae_eq M π hθ j k
          hg_d_meas hg_d_int
        have h_add := condExp_add (μ := P n) (m := ℱ n j.1)
          (integrable_const (1 : ℝ))
          (integrable_indicator_pathArm_mul_pathReward M π hθ j k hg_d_meas hg_d_int)
        rw [hL_eq]
        filter_upwards [h_add, hℱj ▸ hpull] with ω ha hp
        simp only [Pi.add_apply] at ha
        rw [ha, condExp_const ((ℱ n).le j.1), hp]
        have hint_zero : ∫ z, g_d z ∂(armMeasure M k θ) = 0 := by
          dsimp only [g_d]
          have hr_int : Integrable (fun z ↦ M.f k (ϑ n) z / M.f k θ z) (armMeasure M k θ) := by
            rw [integrable_armMeasure_iff M k hθ]
            have heq : (fun z ↦ M.f k θ z * (M.f k (ϑ n) z / M.f k θ z)) = M.f k (ϑ n) := by
              ext z; exact mul_div_cancel₀ _ (M.pos_f k θ hθ z).ne'
            rw [heq]; exact M.integrable_f k (ϑ n) (hϑ_mem n)
          rw [integral_sub hr_int (integrable_const 1),
            integral_densityRatio_armMeasure_eq_one M k hθ (hϑ_mem n),
            integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
        simp [hint_zero]
      filter_upwards [eventually_all.mpr hall] with ω hω
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hω ⟨j, Finset.mem_range.mp hj⟩, sub_self]
    have hemp : {ω : Ω n | δ ≤ |∑ j ∈ Finset.range (N n), (1 - ((P n)[L n j | ℱ n j]) ω)|}
        =ᵐ[P n] (∅ : Set (Ω n)) := by
      filter_upwards [hzero_ae] with ω hω
      simp [hω, not_le.mpr hδ]
    rw [measureReal_congr hemp, measureReal_empty]
  have hmain := ProbabilityTheory.tendsto_measureReal_sum_log_sub_quad_multivariate
    (Ω := Ω) (ℱ := ℱ) (k := N) (P := P) (u := fun n ↦ u (N n))
    (L := L) (R := R) (S := S)
    ⟨B, fun n ↦ hB (N n)⟩ hL_nn hR_sm hR_mem hS_mda hsqrt_all hcov_tight hL_cond hR_cond hbias
  refine (hmain η hη).congr fun n ↦ measureReal_congr ?_
  have hcov_mat : rowPredictableCovMatrix S ℱ N P n =ᵐ[P n]
      armQuadVar M θ score kStar regime (N n) k := by
    have hall : ∀ p_ab : Fin p × Fin p, ∀ᵐ ω ∂P n,
        rowPredictableCovMatrix S ℱ N P n ω p_ab.1 p_ab.2 =
          armQuadVar M θ score kStar regime (N n) k ω p_ab.1 p_ab.2 :=
      fun p_ab ↦ hcov_ae n p_ab.1 p_ab.2
    filter_upwards [eventually_all.mpr hall] with ω hω
    ext a b
    exact hω (a, b)
  filter_upwards [hcov_mat] with ω hmat
  have hlog_sum : ∑ j ∈ Finset.range (N n), Real.log (L n j ω) =
      armLogLikRatio M θ kStar regime (N n) k (u (N n)) ω := by
    rw [← Fin.sum_univ_eq_sum_range, armLogLikRatio_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [L, ind, ϑ]
    simp only [t.2, ↓reduceDIte]
    by_cases hk : pathArm t ω = k <;> simp [hk]
  have hS_sum : ∑ j ∈ Finset.range (N n), S n j ω =
      armCentralSeq M θ score kStar regime (N n) k ω := by
    rw [← Fin.sum_univ_eq_sum_range, armCentralSeq_def, Finset.smul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [S, ind]
    simp only [t.2, ↓reduceDIte]
    by_cases hk : pathArm t ω = k <;> simp [hk]
  have hmat' : rowPredictableCovMatrix S ℱ N P n ω =
      armQuadVar M θ score kStar regime (N n) k ω := hmat
  change (η ≤ |∑ j ∈ Finset.range (N n), Real.log (L n j ω) -
    (⟪u (N n), ∑ j ∈ Finset.range (N n), S n j ω⟫ -
      (1 / 2 : ℝ) *
        ⟪u (N n), (rowPredictableCovMatrix S ℱ N P n ω).toEuclideanLin (u (N n))⟫)|) ↔
    (η ≤ |armLogLikRatio M θ kStar regime (N n) k (u (N n)) ω -
      (⟪u (N n), armCentralSeq M θ score kStar regime (N n) k ω⟫ -
        (1 / 2 : ℝ) *
          ⟪u (N n), (armQuadVar M θ score kStar regime (N n) k ω).toEuclideanLin (u (N n))⟫)|)
  rw [hlog_sum, hS_sum, hmat']

end PropositionOne

end Papers.arxiv_2512_12192
