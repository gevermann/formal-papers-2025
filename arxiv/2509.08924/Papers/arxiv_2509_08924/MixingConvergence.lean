module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lubashan Pathirana, Jeffrey Schenker,
   "Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics",
   arXiv:2509.08924 (v1), https://arxiv.org/abs/2509.08924. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Papers.arxiv_2509_08924.IncrementMixing
public import Papers.arxiv_2509_08924.QubitDepolarizingFlow
public import Papers.arxiv_2509_08924.RankOneConvergence

/-!
# Convergence in Expectation and High-Probability Deviation Bounds under Mixing

Establishes measurability, Bochner integrability, and contraction-coefficient expectation bounds
for projective state and normalized super-operator errors; derives superpolynomial and exponential
expectation convergence under $\rho$-, $\psi$-, $\varphi$-mixing and independent increments; proves
Markov high-probability bounds; and instantiates `D = 2` qubit flows on `AddCircle (2 : ℝ)`.

## Main declarations

* `DynamicalPropagator.integral_dist_projectiveAction_limitStateZ_le`,
  `DynamicalPropagator.integral_dist_projectiveAction_adjoint_limitStateZDual_le`,
  `DynamicalPropagator.integral_norm_normalizedSuperOp_sub_rankOneLimitOp_le`
  (with `measurable_*` and `integrable_*` counterparts).
* `DynamicalPropagator.exists_integral_convergence_le_div_pow_of_isRhoMixing` (and `_isPsiMixing`,
  `_isPhiMixing`), `DynamicalPropagator.exists_integral_convergence_le_exp_of_iIndepFun`
  (and `_of_intIncrementProcess`).
* `DynamicalPropagator.exists_prob_convergence_le_inv_pow_of_isRhoMixing` (and `_isPsiMixing`,
  `_isPhiMixing`, `_rpow_`), `DynamicalPropagator.exists_prob_convergence_le_exp_of_iIndepFun`
  (and `_of_intIncrementProcess`).
* `homogeneousQubitPropagator_stationary_and_rankOne`,
  `homogeneousQubitPropagator_mixing_convergence`,
  `homogeneousQubitPropagator_iIndep_exp_convergence`,
  `inhomogeneousQubitPropagator_stationary_and_rankOne`.

## Source correspondence

Corresponds to `Sections/1_intro.tex` (`\label{thm:mixing}`, lines
362–376; `\label{thm:large_probability}`, lines 380–409) and
`Sections/4_mixing.tex`, Subsection 4.2, lines 282–331.

-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2509_08924

/-! ### 1. Measurability, integrability, and contraction expectation comparisons -/

section ExpectationComparison

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ} [NeZero D]

/-- Borel measurability of $\omega \mapsto \|\varphi_{s,t}^\omega \cdot \delta - Z_t(\omega)\|_1$
for all $s \le t$ and $\delta \in \mathbb{S}_D$. -/
@[fun_prop]
lemma DynamicalPropagator.measurable_dist_projectiveAction_limitStateZ
    (prop : DynamicalPropagator env D) {s t : ℝ} (hst : s ≤ t) (δ : DensityMatrix D) :
    Measurable (fun ω : Ω ↦ dist (projectiveAction (prop.φ s t ω) δ) (prop.limitStateZ t ω)) := by
  have := UniformSpace.secondCountable_of_separable (DensityMatrix D)
  exact continuous_dist.measurable.comp
    (((measurable_projectiveAction_left δ).comp (prop.measurable_φ hst)).prodMk
      (prop.measurable_limitStateZ t))

/-- Borel measurability of
$\omega \mapsto \|(\varphi_{s,t}^\omega)^\dagger \cdot \delta - Z'_s(\omega)\|_1$ for all
$s \le t$ and $\delta \in \mathbb{S}_D$. -/
@[fun_prop]
lemma DynamicalPropagator.measurable_dist_projectiveAction_adjoint_limitStateZDual
    (prop : DynamicalPropagator env D) {s t : ℝ} (hst : s ≤ t) (δ : DensityMatrix D) :
    Measurable (fun ω : Ω ↦
      dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) δ) (prop.limitStateZDual s ω)) := by
  have := UniformSpace.secondCountable_of_separable (DensityMatrix D)
  exact continuous_dist.measurable.comp (((measurable_projectiveAction_left δ).comp
    ((continuous_superOpAdjoint D).measurable.comp (prop.measurable_φ hst))).prodMk
      (prop.measurable_limitStateZDual s))

/-- Borel measurability of
$\omega \mapsto \|\widetilde{\varphi}_{s,t}^\omega - \Xi_{s,t}^\omega\|_{1 \to 1}$ for $s \le t$. -/
@[fun_prop]
lemma DynamicalPropagator.measurable_norm_normalizedSuperOp_sub_rankOneLimitOp
    (prop : DynamicalPropagator env D) {s t : ℝ} (hst : s ≤ t) :
    Measurable (fun ω : Ω ↦ ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖) :=
  continuous_norm.measurable.comp
    ((prop.measurable_normalizedSuperOp_φ hst).sub (prop.measurable_rankOneLimitOp s t))

/-- Bochner integrability of $\omega \mapsto \|\varphi_{s,t}^\omega \cdot \delta - Z_t(\omega)\|_1$
for all $s \le t$ and $\delta \in \mathbb{S}_D$. -/
lemma DynamicalPropagator.integrable_dist_projectiveAction_limitStateZ
    (prop : DynamicalPropagator env D) {s t : ℝ} (hst : s ≤ t) (δ : DensityMatrix D) :
    Integrable (fun ω : Ω ↦
      dist (projectiveAction (prop.φ s t ω) δ) (prop.limitStateZ t ω)) env.ℙ :=
  Integrable.mono' (integrable_const (2 : ℝ))
    (prop.measurable_dist_projectiveAction_limitStateZ hst δ).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact DensityMatrix.dist_le_two _ _)

/-- Bochner integrability of
$\omega \mapsto \|(\varphi_{s,t}^\omega)^\dagger \cdot \delta - Z'_s(\omega)\|_1$ for all
$s \le t$ and $\delta \in \mathbb{S}_D$. -/
lemma DynamicalPropagator.integrable_dist_projectiveAction_adjoint_limitStateZDual
    (prop : DynamicalPropagator env D) {s t : ℝ} (hst : s ≤ t) (δ : DensityMatrix D) :
    Integrable (fun ω : Ω ↦ dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) δ)
      (prop.limitStateZDual s ω)) env.ℙ :=
  Integrable.mono' (integrable_const (2 : ℝ))
    (prop.measurable_dist_projectiveAction_adjoint_limitStateZDual hst δ).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]; exact DensityMatrix.dist_le_two _ _)

/-- Bochner integrability of
$\omega \mapsto \|\widetilde{\varphi}_{s,t}^\omega - \Xi_{s,t}^\omega\|_{1 \to 1}$ for $s < t$. -/
lemma DynamicalPropagator.integrable_norm_normalizedSuperOp_sub_rankOneLimitOp
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {s t : ℝ} (hst : s < t) :
    Integrable (fun ω : Ω ↦
      ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖) env.ℙ := by
  refine Integrable.mono' (integrable_const (8 : ℝ))
    (prop.measurable_norm_normalizedSuperOp_sub_rankOneLimitOp hst.le).aestronglyMeasurable ?_
  filter_upwards [prop.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le_eight_mul h1 h2] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (hω hst).trans (by nlinarith [contractionCoeff_le_one (prop.φ s t ω)])

/-- Expectation comparison $\mathbb{E}[\|\varphi_{s,t} \cdot \delta - Z_t\|_1] \le 2 \,
\mathbb{E}[c(\varphi_{s,t})]$ for all $s < t$ and $\delta \in \mathbb{S}_D$. -/
theorem DynamicalPropagator.integral_dist_projectiveAction_limitStateZ_le
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {s t : ℝ} (hst : s < t) (δ : DensityMatrix D) :
    ∫ ω, dist (projectiveAction (prop.φ s t ω) δ) (prop.limitStateZ t ω) ∂env.ℙ ≤
      2 * ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ := by
  rw [← integral_const_mul]
  exact integral_mono_ae (prop.integrable_dist_projectiveAction_limitStateZ hst.le δ)
    ((prop.integrable_contractionCoeff h1 hst.le).const_mul 2)
    ((prop.ae_dist_projectiveAction_limitStateZ_le_two_mul_contractionCoeff h1 h2).mono
      fun _ hω ↦ hω hst.le δ)

/-- Adjoint expectation comparison
$\mathbb{E}[\|\varphi_{s,t}^\dagger \cdot \delta - Z'_s\|_1] \le 2 \,
\mathbb{E}[c(\varphi_{s,t})]$ for all $s < t$ and $\delta \in \mathbb{S}_D$. -/
theorem DynamicalPropagator.integral_dist_projectiveAction_adjoint_limitStateZDual_le
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {s t : ℝ} (hst : s < t) (δ : DensityMatrix D) :
    ∫ ω, dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) δ)
        (prop.limitStateZDual s ω) ∂env.ℙ ≤
      2 * ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ := by
  rw [← integral_const_mul]
  exact integral_mono_ae (prop.integrable_dist_projectiveAction_adjoint_limitStateZDual hst.le δ)
    ((prop.integrable_contractionCoeff h1 hst.le).const_mul 2)
    ((prop.ae_dist_projectiveAction_adjoint_limitStateZDual_le_two_mul_contractionCoeff h1 h2).mono
      fun _ hω ↦ hω hst.le δ)

/-- Operator-norm expectation comparison
$\mathbb{E}[\|\widetilde{\varphi}_{s,t} - \Xi_{s,t}\|_{1 \to 1}] \le 8 \,
\mathbb{E}[c(\varphi_{s,t})]$ for all $s < t$. -/
theorem DynamicalPropagator.integral_norm_normalizedSuperOp_sub_rankOneLimitOp_le
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2) {s t : ℝ} (hst : s < t) :
    ∫ ω, ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ∂env.ℙ ≤
      8 * ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ := by
  rw [← integral_const_mul]
  exact integral_mono_ae (prop.integrable_norm_normalizedSuperOp_sub_rankOneLimitOp h1 h2 hst)
    ((prop.integrable_contractionCoeff h1 hst.le).const_mul 8)
    ((prop.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le_eight_mul h1 h2).mono
      fun _ hω ↦ hω hst)

end ExpectationComparison

/-! ### 2. Superpolynomial and exponential convergence in expectation -/

section ExpectationConvergence

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ} [NeZero D]

private lemma expectation_triple_le_of_contraction_le (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (h2 : prop.SatisfiesAssumption2)
    {s t B : ℝ} (hst : s < t) (hc : ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ ≤ B) :
    (∀ δ : DensityMatrix D,
      ∫ ω, dist (projectiveAction (prop.φ s t ω) δ) (prop.limitStateZ t ω) ∂env.ℙ ≤ 8 * B) ∧
    (∀ δ : DensityMatrix D,
      ∫ ω, dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) δ)
        (prop.limitStateZDual s ω) ∂env.ℙ ≤ 8 * B) ∧
    ∫ ω, ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ∂env.ℙ ≤ 8 * B := by
  have hnn : 0 ≤ ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ :=
    integral_nonneg fun _ ↦ contractionCoeff_nonneg _
  exact ⟨fun δ ↦ (prop.integral_dist_projectiveAction_limitStateZ_le h1 h2 hst δ).trans
      (by linarith),
    fun δ ↦ (prop.integral_dist_projectiveAction_adjoint_limitStateZDual_le h1 h2 hst δ).trans
      (by linarith),
    (prop.integral_norm_normalizedSuperOp_sub_rankOneLimitOp_le h1 h2 hst).trans (by linarith)⟩

/-- Superpolynomial convergence in expectation under $\rho$-mixing of
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$: for every $p \in \mathbb{N}$, there exists $C_p > 0$
bounding all three convergence errors by $C_p / (t - s)^p$ whenever $t > s + 1$. -/
theorem DynamicalPropagator.exists_integral_convergence_le_div_pow_of_isRhoMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsRhoMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ δ : DensityMatrix D, ∫ ω, dist (projectiveAction (prop.φ s t ω) δ)
        (prop.limitStateZ t ω) ∂env.ℙ ≤ C_p / (t - s) ^ p) ∧
      (∀ δ : DensityMatrix D, ∫ ω, dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) δ)
        (prop.limitStateZDual s ω) ∂env.ℙ ≤ C_p / (t - s) ^ p) ∧
      ∫ ω, ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ∂env.ℙ ≤
        C_p / (t - s) ^ p := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    prop.exists_integral_contractionCoeff_le_div_rpow_of_isRhoMixing h1 h2 hmix p
  refine ⟨8 * C₀, by positivity, fun s t hst ↦ ?_⟩
  simpa only [mul_div_assoc'] using
    expectation_triple_le_of_contraction_le prop h1 h2 (by linarith) (hC₀ s t hst)

/-- Superpolynomial convergence in expectation under $\psi$-mixing of
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$. -/
theorem DynamicalPropagator.exists_integral_convergence_le_div_pow_of_isPsiMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsPsiMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ δ : DensityMatrix D, ∫ ω, dist (projectiveAction (prop.φ s t ω) δ)
        (prop.limitStateZ t ω) ∂env.ℙ ≤ C_p / (t - s) ^ p) ∧
      (∀ δ : DensityMatrix D, ∫ ω, dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) δ)
        (prop.limitStateZDual s ω) ∂env.ℙ ≤ C_p / (t - s) ^ p) ∧
      ∫ ω, ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ∂env.ℙ ≤
        C_p / (t - s) ^ p :=
  prop.exists_integral_convergence_le_div_pow_of_isRhoMixing h1 h2
    (hmix.isRhoMixing prop.measurable_unitIncrementProcess) p

/-- Superpolynomial convergence in expectation under $\varphi$-mixing of
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$. -/
theorem DynamicalPropagator.exists_integral_convergence_le_div_pow_of_isPhiMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsPhiMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ δ : DensityMatrix D, ∫ ω, dist (projectiveAction (prop.φ s t ω) δ)
        (prop.limitStateZ t ω) ∂env.ℙ ≤ C_p / (t - s) ^ p) ∧
      (∀ δ : DensityMatrix D, ∫ ω, dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) δ)
        (prop.limitStateZDual s ω) ∂env.ℙ ≤ C_p / (t - s) ^ p) ∧
      ∫ ω, ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ∂env.ℙ ≤
        C_p / (t - s) ^ p :=
  prop.exists_integral_convergence_le_div_pow_of_isRhoMixing h1 h2
    (hmix.isRhoMixing prop.measurable_unitIncrementProcess) p

/-- Exponential convergence in expectation under joint independence of
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$: there exist $C, \delta > 0$ bounding all three
convergence errors by $C e^{-\delta (t - s)}$ for all $s < t$. -/
theorem DynamicalPropagator.exists_integral_convergence_le_exp_of_iIndepFun
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hindep : ProbabilityTheory.iIndepFun prop.unitIncrementProcess env.ℙ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ_rate : ℝ, 0 < δ_rate ∧ ∀ s t : ℝ, s < t →
      (∀ ρ : DensityMatrix D, ∫ ω, dist (projectiveAction (prop.φ s t ω) ρ)
        (prop.limitStateZ t ω) ∂env.ℙ ≤ C * Real.exp (-δ_rate * (t - s))) ∧
      (∀ ρ : DensityMatrix D, ∫ ω, dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
        (prop.limitStateZDual s ω) ∂env.ℙ ≤ C * Real.exp (-δ_rate * (t - s))) ∧
      ∫ ω, ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ∂env.ℙ ≤
        C * Real.exp (-δ_rate * (t - s)) := by
  obtain ⟨C₀, hC₀_pos, δ_rate, hδ_pos, hC₀⟩ :=
    prop.exists_integral_contractionCoeff_le_exp_sub h1 h2 hindep
  refine ⟨8 * C₀, by positivity, δ_rate, hδ_pos, fun s t hst ↦ ?_⟩
  simpa only [mul_assoc] using
    expectation_triple_le_of_contraction_le prop h1 h2 hst (hC₀ s t hst)

/-- Exponential convergence in expectation under joint independence of the $\mathbb{Z}$-indexed
unit-step increments $\{\varphi_{m - 1, m}\}_{m \in \mathbb{Z}}$. -/
theorem DynamicalPropagator.exists_integral_convergence_le_exp_of_intIncrementProcess
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hindep : ProbabilityTheory.iIndepFun prop.intIncrementProcess env.ℙ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ_rate : ℝ, 0 < δ_rate ∧ ∀ s t : ℝ, s < t →
      (∀ ρ : DensityMatrix D, ∫ ω, dist (projectiveAction (prop.φ s t ω) ρ)
        (prop.limitStateZ t ω) ∂env.ℙ ≤ C * Real.exp (-δ_rate * (t - s))) ∧
      (∀ ρ : DensityMatrix D, ∫ ω, dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
        (prop.limitStateZDual s ω) ∂env.ℙ ≤ C * Real.exp (-δ_rate * (t - s))) ∧
      ∫ ω, ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ∂env.ℙ ≤
        C * Real.exp (-δ_rate * (t - s)) :=
  prop.exists_integral_convergence_le_exp_of_iIndepFun h1 h2
    (prop.iIndepFun_unitIncrementProcess_of_intIncrementProcess hindep)

end ExpectationConvergence

/-! ### 3. Uniform high-probability deviation bounds via Markov's inequality -/

section HighProbabilityBounds

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {env : StationaryEnvironment Ω} {D : ℕ} [NeZero D]

private lemma markov_complement_prob_real {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hg : Measurable g) (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ) (hfg : g ≤ᵐ[μ] f) {a : ℝ} (ha : 0 < a) :
    1 - (∫ ω, f ω ∂μ) / a ≤ μ.real {ω | g ω ≤ a} := by
  have hcompl : μ.real {ω | g ω ≤ a}ᶜ = 1 - μ.real {ω | g ω ≤ a} :=
    probReal_compl_eq_one_sub (hg measurableSet_Iic)
  have hsub_ae : ({ω | g ω ≤ a}ᶜ : Set α) ≤ᵐ[μ] {ω | a ≤ f ω} :=
    hfg.mono fun _ hω hnot ↦ (lt_of_not_ge (by simpa using hnot)).le.trans hω
  have hmono : μ.real {ω | g ω ≤ a}ᶜ ≤ μ.real {ω | a ≤ f ω} :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
  have hdiv : μ.real {ω | a ≤ f ω} ≤ (∫ ω, f ω ∂μ) / a :=
    (le_div_iff₀' ha).mpr (mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int a)
  linarith

private lemma prob_real_and_ennreal_of_markov {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hg : Measurable g) (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ) (hfg : g ≤ᵐ[μ] f) {a M : ℝ} (ha : 0 < a)
    (hM : (∫ ω, f ω ∂μ) / a ≤ M) :
    1 - M ≤ μ.real {ω | g ω ≤ a} ∧ ENNReal.ofReal (1 - M) ≤ μ {ω | g ω ≤ a} := by
  have hreal : 1 - M ≤ μ.real {ω | g ω ≤ a} :=
    (sub_le_sub_left hM 1).trans (markov_complement_prob_real μ hg hf_nonneg hf_int hfg ha)
  exact ⟨hreal, (ENNReal.ofReal_le_ofReal hreal).trans_eq ofReal_measureReal⟩

private lemma highProb_triple_of_contraction_div_le (prop : DynamicalPropagator env D)
    (h1 : prop.SatisfiesAssumption1) (h2 : prop.SatisfiesAssumption2)
    {s t a M : ℝ} (hst : s < t) (ha : 0 < a)
    (hM : (8 * ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ) / a ≤ M) :
    (∀ ρ : DensityMatrix D,
      1 - M ≤ env.ℙ.real
        {ω | dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤ a} ∧
      ENNReal.ofReal (1 - M) ≤ env.ℙ
        {ω | dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤ a}) ∧
    (∀ ρ : DensityMatrix D,
      1 - M ≤ env.ℙ.real {ω |
        dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω) ≤
          a} ∧
      ENNReal.ofReal (1 - M) ≤ env.ℙ {ω |
        dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ) (prop.limitStateZDual s ω) ≤
          a}) ∧
    (1 - M ≤ env.ℙ.real
      {ω | ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤ a} ∧
     ENNReal.ofReal (1 - M) ≤ env.ℙ
      {ω | ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤ a}) := by
  let f : Ω → ℝ := fun ω ↦ 8 * contractionCoeff (prop.φ s t ω)
  have hf_nn : 0 ≤ᵐ[env.ℙ] f :=
    Eventually.of_forall fun ω ↦ mul_nonneg (by norm_num) (contractionCoeff_nonneg _)
  have hf_int : Integrable f env.ℙ := (prop.integrable_contractionCoeff h1 hst.le).const_mul 8
  have hM' : (∫ ω, f ω ∂env.ℙ) / a ≤ M := by simpa only [f, integral_const_mul] using hM
  refine ⟨fun ρ ↦ prob_real_and_ennreal_of_markov env.ℙ
      (prop.measurable_dist_projectiveAction_limitStateZ hst.le ρ) hf_nn hf_int
      ((prop.ae_dist_projectiveAction_limitStateZ_le_two_mul_contractionCoeff h1 h2).mono
        fun ω hω ↦ (hω hst.le ρ).trans (by
          dsimp [f]; nlinarith [contractionCoeff_nonneg (prop.φ s t ω)])) ha hM',
    fun ρ ↦ prob_real_and_ennreal_of_markov env.ℙ
      (prop.measurable_dist_projectiveAction_adjoint_limitStateZDual hst.le ρ) hf_nn hf_int
      ((prop.ae_dist_projectiveAction_adjoint_limitStateZDual_le_two_mul_contractionCoeff
        h1 h2).mono fun ω hω ↦ (hω hst.le ρ).trans (by
          dsimp [f]; nlinarith [contractionCoeff_nonneg (prop.φ s t ω)])) ha hM',
    prob_real_and_ennreal_of_markov env.ℙ
      (prop.measurable_norm_normalizedSuperOp_sub_rankOneLimitOp hst.le) hf_nn hf_int
      ((prop.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le_eight_mul h1 h2).mono
        fun _ hω ↦ hω hst) ha hM'⟩

/-- Uniform polynomial high-probability deviation bounds under $\rho$-mixing of
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$: for every $p \in \mathbb{N}$, there exists $C'_p > 0$
bounding all three errors by $(t - s)^{-p}$ with probability $\ge 1 - C'_p / (t - s)^p$. -/
theorem DynamicalPropagator.exists_prob_convergence_le_inv_pow_of_isRhoMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsRhoMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C'_p : ℝ, 0 < C'_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ ρ : DensityMatrix D,
        1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤ ((t - s) ^ p)⁻¹} ∧
        ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤ ((t - s) ^ p)⁻¹}) ∧
      (∀ ρ : DensityMatrix D,
        1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ ((t - s) ^ p)⁻¹} ∧
        ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ ((t - s) ^ p)⁻¹}) ∧
      (1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤ ((t - s) ^ p)⁻¹} ∧
       ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤ ((t - s) ^ p)⁻¹}) := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    prop.exists_integral_contractionCoeff_le_div_rpow_of_isRhoMixing h1 h2 hmix (2 * p)
  refine ⟨8 * C₂, by positivity, fun s t hst ↦ ?_⟩
  have hp_pos : 0 < (t - s) ^ p := pow_pos (by linarith) p
  have hM : (8 * ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ) / ((t - s) ^ p)⁻¹ ≤
      (8 * C₂) / (t - s) ^ p := by
    rw [div_inv_eq_mul]
    calc (8 * ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ) * (t - s) ^ p
        ≤ (8 * (C₂ / (t - s) ^ (2 * p))) * (t - s) ^ p := by gcongr; exact hC₂ s t hst
      _ = (8 * C₂) / (t - s) ^ p := by rw [two_mul, pow_add]; field_simp [hp_pos.ne']
  exact highProb_triple_of_contraction_div_le prop h1 h2 (by linarith) (inv_pos.mpr hp_pos) hM

/-- Uniform polynomial high-probability deviation bounds under $\psi$-mixing of
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$. -/
theorem DynamicalPropagator.exists_prob_convergence_le_inv_pow_of_isPsiMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsPsiMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C'_p : ℝ, 0 < C'_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ ρ : DensityMatrix D,
        1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤ ((t - s) ^ p)⁻¹} ∧
        ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤ ((t - s) ^ p)⁻¹}) ∧
      (∀ ρ : DensityMatrix D,
        1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ ((t - s) ^ p)⁻¹} ∧
        ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ ((t - s) ^ p)⁻¹}) ∧
      (1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤ ((t - s) ^ p)⁻¹} ∧
       ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤ ((t - s) ^ p)⁻¹}) :=
  prop.exists_prob_convergence_le_inv_pow_of_isRhoMixing h1 h2
    (hmix.isRhoMixing prop.measurable_unitIncrementProcess) p

/-- Uniform polynomial high-probability deviation bounds under $\varphi$-mixing of
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$. -/
theorem DynamicalPropagator.exists_prob_convergence_le_inv_pow_of_isPhiMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsPhiMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C'_p : ℝ, 0 < C'_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ ρ : DensityMatrix D,
        1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤ ((t - s) ^ p)⁻¹} ∧
        ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤ ((t - s) ^ p)⁻¹}) ∧
      (∀ ρ : DensityMatrix D,
        1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ ((t - s) ^ p)⁻¹} ∧
        ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ ((t - s) ^ p)⁻¹}) ∧
      (1 - C'_p / (t - s) ^ p ≤ env.ℙ.real {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤ ((t - s) ^ p)⁻¹} ∧
       ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ env.ℙ {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤ ((t - s) ^ p)⁻¹}) :=
  prop.exists_prob_convergence_le_inv_pow_of_isRhoMixing h1 h2
    (hmix.isRhoMixing prop.measurable_unitIncrementProcess) p

/-- Negative real-exponent formulation of uniform polynomial high-probability deviation bounds
under $\rho$-mixing of $\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$. -/
theorem DynamicalPropagator.exists_prob_convergence_le_rpow_of_isRhoMixing
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hmix : IsRhoMixing prop.unitIncrementProcess env.ℙ) (p : ℕ) :
    ∃ C'_p : ℝ, 0 < C'_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ ρ : DensityMatrix D,
        1 - C'_p * (t - s) ^ (-(p : ℝ)) ≤ env.ℙ.real {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
            (t - s) ^ (-(p : ℝ))} ∧
        ENNReal.ofReal (1 - C'_p * (t - s) ^ (-(p : ℝ))) ≤ env.ℙ {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
            (t - s) ^ (-(p : ℝ))}) ∧
      (∀ ρ : DensityMatrix D,
        1 - C'_p * (t - s) ^ (-(p : ℝ)) ≤ env.ℙ.real {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ (t - s) ^ (-(p : ℝ))} ∧
        ENNReal.ofReal (1 - C'_p * (t - s) ^ (-(p : ℝ))) ≤ env.ℙ {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ (t - s) ^ (-(p : ℝ))}) ∧
      (1 - C'_p * (t - s) ^ (-(p : ℝ)) ≤ env.ℙ.real {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
          (t - s) ^ (-(p : ℝ))} ∧
       ENNReal.ofReal (1 - C'_p * (t - s) ^ (-(p : ℝ))) ≤ env.ℙ {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
          (t - s) ^ (-(p : ℝ))}) := by
  obtain ⟨C'_p, hC_pos, hC⟩ :=
    prop.exists_prob_convergence_le_inv_pow_of_isRhoMixing h1 h2 hmix p
  refine ⟨C'_p, hC_pos, fun s t hst ↦ ?_⟩
  have hrpow : (t - s) ^ (-(p : ℝ)) = ((t - s) ^ p)⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
  simpa only [hrpow, div_eq_mul_inv] using hC s t hst

/-- Uniform exponential high-probability deviation bounds under joint independence of
$\{\varphi_{n, n+1}\}_{n \in \mathbb{N}}$: there exist $C, \gamma > 0$ bounding all three errors
by $e^{-\gamma (t - s)}$ with probability $\ge 1 - C e^{-\gamma (t - s)}$ for all $s < t$. -/
theorem DynamicalPropagator.exists_prob_convergence_le_exp_of_iIndepFun
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hindep : ProbabilityTheory.iIndepFun prop.unitIncrementProcess env.ℙ) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ s t : ℝ, s < t →
      (∀ ρ : DensityMatrix D,
        1 - C * Real.exp (-γ * (t - s)) ≤ env.ℙ.real {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
            Real.exp (-γ * (t - s))} ∧
        ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ env.ℙ {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
            Real.exp (-γ * (t - s))}) ∧
      (∀ ρ : DensityMatrix D,
        1 - C * Real.exp (-γ * (t - s)) ≤ env.ℙ.real {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ Real.exp (-γ * (t - s))} ∧
        ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ env.ℙ {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ Real.exp (-γ * (t - s))}) ∧
      (1 - C * Real.exp (-γ * (t - s)) ≤ env.ℙ.real {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
          Real.exp (-γ * (t - s))} ∧
       ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ env.ℙ {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
          Real.exp (-γ * (t - s))}) := by
  obtain ⟨C₀, hC₀_pos, δ_rate, hδ_pos, hC₀⟩ :=
    prop.exists_integral_contractionCoeff_le_exp_sub h1 h2 hindep
  refine ⟨8 * C₀, by positivity, δ_rate / 2, half_pos hδ_pos, fun s t hst ↦ ?_⟩
  have hM : (8 * ∫ ω, contractionCoeff (prop.φ s t ω) ∂env.ℙ) /
      Real.exp (-(δ_rate / 2) * (t - s)) ≤ (8 * C₀) * Real.exp (-(δ_rate / 2) * (t - s)) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hC₀ s t hst) (by norm_num)).trans_eq ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 2; ring
  exact highProb_triple_of_contraction_div_le prop h1 h2 hst (Real.exp_pos _) hM

/-- Uniform exponential high-probability deviation bounds under joint independence of the
$\mathbb{Z}$-indexed unit-step increments $\{\varphi_{m - 1, m}\}_{m \in \mathbb{Z}}$. -/
theorem DynamicalPropagator.exists_prob_convergence_le_exp_of_intIncrementProcess
    (prop : DynamicalPropagator env D) (h1 : prop.SatisfiesAssumption1)
    (h2 : prop.SatisfiesAssumption2)
    (hindep : ProbabilityTheory.iIndepFun prop.intIncrementProcess env.ℙ) :
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ s t : ℝ, s < t →
      (∀ ρ : DensityMatrix D,
        1 - C * Real.exp (-γ * (t - s)) ≤ env.ℙ.real {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
            Real.exp (-γ * (t - s))} ∧
        ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ env.ℙ {ω |
          dist (projectiveAction (prop.φ s t ω) ρ) (prop.limitStateZ t ω) ≤
            Real.exp (-γ * (t - s))}) ∧
      (∀ ρ : DensityMatrix D,
        1 - C * Real.exp (-γ * (t - s)) ≤ env.ℙ.real {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ Real.exp (-γ * (t - s))} ∧
        ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ env.ℙ {ω |
          dist (projectiveAction (superOpAdjoint (prop.φ s t ω)) ρ)
            (prop.limitStateZDual s ω) ≤ Real.exp (-γ * (t - s))}) ∧
      (1 - C * Real.exp (-γ * (t - s)) ≤ env.ℙ.real {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
          Real.exp (-γ * (t - s))} ∧
       ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ env.ℙ {ω |
        ‖normalizedSuperOp (prop.φ s t ω) - prop.rankOneLimitOp s t ω‖ ≤
          Real.exp (-γ * (t - s))}) :=
  prop.exists_prob_convergence_le_exp_of_iIndepFun h1 h2
    (prop.iIndepFun_unitIncrementProcess_of_intIncrementProcess hindep)

end HighProbabilityBounds

/-! ### 4. End-to-end instantiation on `D = 2` qubit depolarizing models on `AddCircle 2` -/

section QubitInstantiation

private lemma homogeneousQubitPropagator_unitIncrementProcess_eq :
    (fun n : ℕ ↦ fun ω ↦ homogeneousQubitPropagator.φ (n : ℝ) ((n + 1 : ℕ) : ℝ) ω) =
      homogeneousQubitPropagator.unitIncrementProcess := by ext n ω; simp

private lemma homogeneousQubitPropagator_intIncrementProcess_eq :
    (fun m : ℤ ↦ fun ω ↦ homogeneousQubitPropagator.φ ((m : ℝ) - 1) (m : ℝ) ω) =
      homogeneousQubitPropagator.intIncrementProcess := by ext m ω; simp

/-- End-to-end instantiation of stationary limit-state existence, deterministic ergodic contraction
rate collapse, and normalized rank-one $1 \to 1$ convergence on the nontrivial, ergodic, non-unital
qubit depolarizing flow `(circleEnvironment, homogeneousQubitPropagator)`. -/
theorem homogeneousQubitPropagator_stationary_and_rankOne :
    Nontrivial (AddCircle (2 : ℝ)) ∧ circleEnvironment.IsErgodic ∧
    (∀ ω : AddCircle (2 : ℝ), homogeneousQubitPropagator.φ 0 1 ω 1 ≠ 1) ∧
    (∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ κ₀ < 1 ∧
      homogeneousQubitPropagator.contractionRate =ᵐ[circleEnvironment.ℙ]
        Function.const (AddCircle (2 : ℝ)) κ₀) ∧
    (∃ (Z Z' : ℝ → AddCircle (2 : ℝ) → DensityMatrix 2) (μ : AddCircle (2 : ℝ) → ℝ),
      (∀ t, Measurable (Z t)) ∧ (∀ t, Measurable (Z' t)) ∧
      (∀ t ω, IsInteriorState (Z t ω)) ∧ (∀ t ω, IsInteriorState (Z' t ω)) ∧
      (∀ᵐ ω ∂circleEnvironment.ℙ, ∀ t h : ℝ, Z (t + h) ω = Z t (circleEnvironment.θ h ω) ∧
        Z' (t + h) ω = Z' t (circleEnvironment.θ h ω)) ∧
      Measurable μ ∧ (∀ ω, 0 < μ ω ∧ μ ω < 1) ∧ IsEssentiallyInvariantFun circleEnvironment μ ∧
      (∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ < 1 ∧ μ =ᵐ[circleEnvironment.ℙ] Function.const _ μ₀)) ∧
    (∀ᵐ ω ∂circleEnvironment.ℙ, ∀ r : ℝ, 0 ≤ r →
      (∀ s t : ℝ, |t| ≤ r →
        s < -((thresholdT homogeneousQubitPropagator (1 / 2) r ω : ℝ) + r) →
          ‖normalizedSuperOp (homogeneousQubitPropagator.φ s t ω) -
            homogeneousQubitPropagator.rankOneLimitOp s t ω‖ ≤
            8 * (homogeneousQubitPropagator.asymptoticRateMu ω) ^ (-r - s - 2)) ∧
      (∀ s t : ℝ, |s| ≤ r → (thresholdT homogeneousQubitPropagator (1 / 2) r ω : ℝ) + r < t →
        ‖normalizedSuperOp (homogeneousQubitPropagator.φ s t ω) -
          homogeneousQubitPropagator.rankOneLimitOp s t ω‖ ≤
          8 * (homogeneousQubitPropagator.asymptoticRateMu ω) ^ (t - r - 2))) := by
  have h1 := homogeneousQubitPropagator_satisfiesAssumption1
  have h2 := homogeneousQubitPropagator_satisfiesAssumption2
  obtain ⟨Z, Z', μ, _, hZm, hZ'm, hZi, hZ'i, hsh, hμm, hμb, hμinv, _, _, hμerg⟩ :=
    homogeneousQubitPropagator.existence_of_stationary_limit_states h1 h2
  exact ⟨circleEnvironment_nontrivial, circleEnvironment_isErgodic,
    homogeneousQubitPropagator_one_ne_one zero_ne_one,
    homogeneousQubitPropagator.exists_const_contractionRate_of_isErgodic h1 h2
      circleEnvironment_isErgodic,
    ⟨Z, Z', μ, hZm, hZ'm, hZi, hZ'i, hsh, hμm, hμb, hμinv, hμerg circleEnvironment_isErgodic⟩,
    homogeneousQubitPropagator.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le h1 h2⟩

/-- End-to-end instantiation of superpolynomial expectation and uniform high-probability mixing
convergence under $\varphi$-, $\psi$-, and $\rho$-mixing on
`(circleEnvironment, homogeneousQubitPropagator)`. -/
theorem homogeneousQubitPropagator_mixing_convergence (p : ℕ) :
    (∃ C_p : ℝ, 0 < C_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ δ : DensityMatrix 2, ∫ ω, dist (projectiveAction (homogeneousQubitPropagator.φ s t ω) δ)
        (homogeneousQubitPropagator.limitStateZ t ω) ∂circleEnvironment.ℙ ≤ C_p / (t - s) ^ p) ∧
      (∀ δ : DensityMatrix 2,
        ∫ ω, dist (projectiveAction (superOpAdjoint (homogeneousQubitPropagator.φ s t ω)) δ)
          (homogeneousQubitPropagator.limitStateZDual s ω) ∂circleEnvironment.ℙ ≤
          C_p / (t - s) ^ p) ∧
      ∫ ω, ‖normalizedSuperOp (homogeneousQubitPropagator.φ s t ω) -
        homogeneousQubitPropagator.rankOneLimitOp s t ω‖ ∂circleEnvironment.ℙ ≤
        C_p / (t - s) ^ p) ∧
    (∃ C'_p : ℝ, 0 < C'_p ∧ ∀ s t : ℝ, s + 1 < t →
      (∀ ρ : DensityMatrix 2,
        1 - C'_p / (t - s) ^ p ≤ circleEnvironment.ℙ.real {ω |
          dist (projectiveAction (homogeneousQubitPropagator.φ s t ω) ρ)
            (homogeneousQubitPropagator.limitStateZ t ω) ≤ ((t - s) ^ p)⁻¹} ∧
        ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ circleEnvironment.ℙ {ω |
          dist (projectiveAction (homogeneousQubitPropagator.φ s t ω) ρ)
            (homogeneousQubitPropagator.limitStateZ t ω) ≤ ((t - s) ^ p)⁻¹}) ∧
      (∀ ρ : DensityMatrix 2,
        1 - C'_p / (t - s) ^ p ≤ circleEnvironment.ℙ.real {ω |
          dist (projectiveAction (superOpAdjoint (homogeneousQubitPropagator.φ s t ω)) ρ)
            (homogeneousQubitPropagator.limitStateZDual s ω) ≤ ((t - s) ^ p)⁻¹} ∧
        ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ circleEnvironment.ℙ {ω |
          dist (projectiveAction (superOpAdjoint (homogeneousQubitPropagator.φ s t ω)) ρ)
            (homogeneousQubitPropagator.limitStateZDual s ω) ≤ ((t - s) ^ p)⁻¹}) ∧
      (1 - C'_p / (t - s) ^ p ≤ circleEnvironment.ℙ.real {ω |
        ‖normalizedSuperOp (homogeneousQubitPropagator.φ s t ω) -
          homogeneousQubitPropagator.rankOneLimitOp s t ω‖ ≤ ((t - s) ^ p)⁻¹} ∧
       ENNReal.ofReal (1 - C'_p / (t - s) ^ p) ≤ circleEnvironment.ℙ {ω |
        ‖normalizedSuperOp (homogeneousQubitPropagator.φ s t ω) -
          homogeneousQubitPropagator.rankOneLimitOp s t ω‖ ≤ ((t - s) ^ p)⁻¹})) :=
  ⟨homogeneousQubitPropagator.exists_integral_convergence_le_div_pow_of_isPhiMixing
      homogeneousQubitPropagator_satisfiesAssumption1
      homogeneousQubitPropagator_satisfiesAssumption2
      (homogeneousQubitPropagator_unitIncrementProcess_eq ▸
        homogeneousQubitPropagator_isPhiMixing) p,
   homogeneousQubitPropagator.exists_prob_convergence_le_inv_pow_of_isPsiMixing
      homogeneousQubitPropagator_satisfiesAssumption1
      homogeneousQubitPropagator_satisfiesAssumption2
      (homogeneousQubitPropagator_unitIncrementProcess_eq ▸
        homogeneousQubitPropagator_isPsiMixing) p⟩

/-- End-to-end instantiation of exponential expectation and uniform high-probability convergence
under jointly independent $\mathbb{N}$- and $\mathbb{Z}$-indexed unit-step increments on
`(circleEnvironment, homogeneousQubitPropagator)`. -/
theorem homogeneousQubitPropagator_iIndep_exp_convergence :
    (∃ C : ℝ, 0 < C ∧ ∃ δ_rate : ℝ, 0 < δ_rate ∧ ∀ s t : ℝ, s < t →
      (∀ ρ : DensityMatrix 2, ∫ ω, dist (projectiveAction (homogeneousQubitPropagator.φ s t ω) ρ)
        (homogeneousQubitPropagator.limitStateZ t ω) ∂circleEnvironment.ℙ ≤
          C * Real.exp (-δ_rate * (t - s))) ∧
      (∀ ρ : DensityMatrix 2,
        ∫ ω, dist (projectiveAction (superOpAdjoint (homogeneousQubitPropagator.φ s t ω)) ρ)
          (homogeneousQubitPropagator.limitStateZDual s ω) ∂circleEnvironment.ℙ ≤
          C * Real.exp (-δ_rate * (t - s))) ∧
      ∫ ω, ‖normalizedSuperOp (homogeneousQubitPropagator.φ s t ω) -
        homogeneousQubitPropagator.rankOneLimitOp s t ω‖ ∂circleEnvironment.ℙ ≤
        C * Real.exp (-δ_rate * (t - s))) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ s t : ℝ, s < t →
      (∀ ρ : DensityMatrix 2,
        1 - C * Real.exp (-γ * (t - s)) ≤ circleEnvironment.ℙ.real {ω |
          dist (projectiveAction (homogeneousQubitPropagator.φ s t ω) ρ)
            (homogeneousQubitPropagator.limitStateZ t ω) ≤ Real.exp (-γ * (t - s))} ∧
        ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ circleEnvironment.ℙ {ω |
          dist (projectiveAction (homogeneousQubitPropagator.φ s t ω) ρ)
            (homogeneousQubitPropagator.limitStateZ t ω) ≤ Real.exp (-γ * (t - s))}) ∧
      (∀ ρ : DensityMatrix 2,
        1 - C * Real.exp (-γ * (t - s)) ≤ circleEnvironment.ℙ.real {ω |
          dist (projectiveAction (superOpAdjoint (homogeneousQubitPropagator.φ s t ω)) ρ)
            (homogeneousQubitPropagator.limitStateZDual s ω) ≤ Real.exp (-γ * (t - s))} ∧
        ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ circleEnvironment.ℙ {ω |
          dist (projectiveAction (superOpAdjoint (homogeneousQubitPropagator.φ s t ω)) ρ)
            (homogeneousQubitPropagator.limitStateZDual s ω) ≤ Real.exp (-γ * (t - s))}) ∧
      (1 - C * Real.exp (-γ * (t - s)) ≤ circleEnvironment.ℙ.real {ω |
        ‖normalizedSuperOp (homogeneousQubitPropagator.φ s t ω) -
          homogeneousQubitPropagator.rankOneLimitOp s t ω‖ ≤ Real.exp (-γ * (t - s))} ∧
       ENNReal.ofReal (1 - C * Real.exp (-γ * (t - s))) ≤ circleEnvironment.ℙ {ω |
        ‖normalizedSuperOp (homogeneousQubitPropagator.φ s t ω) -
          homogeneousQubitPropagator.rankOneLimitOp s t ω‖ ≤ Real.exp (-γ * (t - s))})) :=
  ⟨homogeneousQubitPropagator.exists_integral_convergence_le_exp_of_iIndepFun
      homogeneousQubitPropagator_satisfiesAssumption1
      homogeneousQubitPropagator_satisfiesAssumption2
      (homogeneousQubitPropagator_unitIncrementProcess_eq ▸
        homogeneousQubitPropagator_iIndepFun_nat),
   homogeneousQubitPropagator.exists_prob_convergence_le_exp_of_intIncrementProcess
      homogeneousQubitPropagator_satisfiesAssumption1
      homogeneousQubitPropagator_satisfiesAssumption2
      (homogeneousQubitPropagator_intIncrementProcess_eq ▸
        homogeneousQubitPropagator_iIndepFun_int)⟩

/-- End-to-end instantiation of stationary limit-state existence, deterministic ergodic contraction
rate collapse, and normalized rank-one $1 \to 1$ convergence on the genuinely disorder-dependent,
non-unital time-inhomogeneous qubit propagator
`(circleEnvironment, inhomogeneousQubitPropagator)`. -/
theorem inhomogeneousQubitPropagator_stationary_and_rankOne :
    Nontrivial (AddCircle (2 : ℝ)) ∧ circleEnvironment.IsErgodic ∧
    inhomogeneousQubitPropagator.φ 0 1 0 ≠
      inhomogeneousQubitPropagator.φ 0 1 ((1 : ℝ) : AddCircle (2 : ℝ)) ∧
    (∀ ⦃s t : ℝ⦄, s < t → ∀ ω : AddCircle (2 : ℝ), inhomogeneousQubitPropagator.φ s t ω 1 ≠ 1) ∧
    (∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ κ₀ < 1 ∧
      inhomogeneousQubitPropagator.contractionRate =ᵐ[circleEnvironment.ℙ]
        Function.const (AddCircle (2 : ℝ)) κ₀) ∧
    (∃ (Z Z' : ℝ → AddCircle (2 : ℝ) → DensityMatrix 2) (μ : AddCircle (2 : ℝ) → ℝ),
      (∀ t, Measurable (Z t)) ∧ (∀ t, Measurable (Z' t)) ∧
      (∀ t ω, IsInteriorState (Z t ω)) ∧ (∀ t ω, IsInteriorState (Z' t ω)) ∧
      (∀ᵐ ω ∂circleEnvironment.ℙ, ∀ t h : ℝ, Z (t + h) ω = Z t (circleEnvironment.θ h ω) ∧
        Z' (t + h) ω = Z' t (circleEnvironment.θ h ω)) ∧
      Measurable μ ∧ (∀ ω, 0 < μ ω ∧ μ ω < 1) ∧ IsEssentiallyInvariantFun circleEnvironment μ ∧
      (∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ < 1 ∧ μ =ᵐ[circleEnvironment.ℙ] Function.const _ μ₀)) ∧
    (∀ᵐ ω ∂circleEnvironment.ℙ, ∀ r : ℝ, 0 ≤ r →
      (∀ s t : ℝ, |t| ≤ r →
        s < -((thresholdT inhomogeneousQubitPropagator (1 / 2) r ω : ℝ) + r) →
          ‖normalizedSuperOp (inhomogeneousQubitPropagator.φ s t ω) -
            inhomogeneousQubitPropagator.rankOneLimitOp s t ω‖ ≤
            8 * (inhomogeneousQubitPropagator.asymptoticRateMu ω) ^ (-r - s - 2)) ∧
      (∀ s t : ℝ, |s| ≤ r → (thresholdT inhomogeneousQubitPropagator (1 / 2) r ω : ℝ) + r < t →
        ‖normalizedSuperOp (inhomogeneousQubitPropagator.φ s t ω) -
          inhomogeneousQubitPropagator.rankOneLimitOp s t ω‖ ≤
          8 * (inhomogeneousQubitPropagator.asymptoticRateMu ω) ^ (t - r - 2))) := by
  have h1 := inhomogeneousQubitPropagator_satisfiesAssumption1
  have h2 := inhomogeneousQubitPropagator_satisfiesAssumption2
  obtain ⟨Z, Z', μ, _, hZm, hZ'm, hZi, hZ'i, hsh, hμm, hμb, hμinv, _, _, hμerg⟩ :=
    inhomogeneousQubitPropagator.existence_of_stationary_limit_states h1 h2
  exact ⟨circleEnvironment_nontrivial, circleEnvironment_isErgodic,
    inhomogeneousQubitPropagator_nonconstant,
    fun _ _ hst ω ↦ inhomogeneousQubitPropagator_one_ne_one hst ω,
    inhomogeneousQubitPropagator.exists_const_contractionRate_of_isErgodic h1 h2
      circleEnvironment_isErgodic,
    ⟨Z, Z', μ, hZm, hZ'm, hZi, hZ'i, hsh, hμm, hμb, hμinv, hμerg circleEnvironment_isErgodic⟩,
    inhomogeneousQubitPropagator.ae_norm_normalizedSuperOp_sub_rankOneLimitOp_le h1 h2⟩

end QubitInstantiation

end Papers.arxiv_2509_08924
