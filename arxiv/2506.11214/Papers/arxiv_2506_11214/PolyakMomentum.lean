module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuan He, Zhaosong Lu, Defeng Sun, Zhanwang
   Deng, "Complexity of normalized stochastic first-order methods with momentum under
   heavy-tailed noise", arXiv:2506.11214 (v2), https://arxiv.org/abs/2506.11214, DOI:
   https://doi.org/10.1287/moor.2025.1081. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11214.Defs
public import Papers.arxiv_2506_11214.MomentTools

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2506_11214.AnalyticTools

/-!
# Normalized SFOM with Polyak Momentum under Heavy-Tailed Noise

Estimation-error contraction, Lyapunov potential descent, uniform output-index expectation bridge,
intermediate stationarity rate bounds, oracle complexity bounds with known and unknown tail
exponent `α`, and Remark 2(ii) schedule comparisons for Algorithm 1 (`polyakIter`, `polyakDir`) in
`arXiv:2506.11214v2` (`arXiv:2506.11214`, *Complexity of normalized stochastic first-order methods
with momentum under heavy-tailed noise*, Mathematics of Operations Research, DOI
`10.1287/moor.2025.1081`), proved under standard Lean axioms.

## Main declarations

- **Momentum estimation-error recurrence**:
  `Papers.arxiv_2506_11214.condExp_polyakDir_sub_grad_rpow_le`,
  `Papers.arxiv_2506_11214.integral_polyakDir_sub_grad_rpow_le`.
- **Lyapunov potential descent**:
  `Papers.arxiv_2506_11214.condExp_potentialSeq_polyak_succ_le`,
  `Papers.arxiv_2506_11214.integral_potentialSeq_polyak_succ_le`.
- **Potential weight schedules & uniform output bridge**:
  `Papers.arxiv_2506_11214.pmKnownPotWeight`,
  `Papers.arxiv_2506_11214.pmUnknownPotWeight`,
  `Papers.arxiv_2506_11214.integral_norm_grad_polyakIter_uniformOutput`.
- **Stationarity rates & oracle complexity**:
  `Papers.arxiv_2506_11214.polyak_known_rate_bound`,
  `Papers.arxiv_2506_11214.polyak_unknown_rate_bound`,
  `Papers.arxiv_2506_11214.polyak_known_complexity`,
  `Papers.arxiv_2506_11214.polyak_unknown_complexity`.
- **Parameter-schedule comparison (Remark 2(ii))**:
  `Papers.arxiv_2506_11214.pmKnownEta_two_eq_pmUnknownEta`,
  `Papers.arxiv_2506_11214.pmKnownTheta_two_eq_pmUnknownTheta`,
  `Papers.arxiv_2506_11214.pmKnownEta_le_pmUnknownEta`,
  `Papers.arxiv_2506_11214.pmKnownEta_lt_pmUnknownEta`,
  `Papers.arxiv_2506_11214.pmKnownTheta_le_pmUnknownTheta`,
  `Papers.arxiv_2506_11214.pmKnownTheta_lt_pmUnknownTheta`,
  `Papers.arxiv_2506_11214.not_pmUnknownEta_le_pmKnownEta`,
  `Papers.arxiv_2506_11214.not_pmUnknownTheta_le_pmKnownTheta`.

## References

Read against `main.tex` (`arXiv:2506.11214v2`):
- Section 3.1, Theorem 1 (`\label{thm:s-rate-pm}`, lines 281–295): `polyak_known_complexity`.
- Section 3.1, Theorem 2 (`\label{thm:un-s-rate-pm}`, lines 299–313): `polyak_unknown_complexity`.
- Section 3.1, Remark 2(ii) (line 320):
  `pmKnownEta_two_eq_pmUnknownEta`, `pmKnownTheta_two_eq_pmUnknownTheta`,
  `pmKnownEta_le_pmUnknownEta`, `pmKnownEta_lt_pmUnknownEta`,
  `pmKnownTheta_le_pmUnknownTheta`, `pmKnownTheta_lt_pmUnknownTheta`,
  `not_pmUnknownEta_le_pmKnownEta`, `not_pmUnknownTheta_le_pmKnownTheta`.
- Section 5.1, Lemma 6 (`\label{lem:rec-pm}`, lines 860–897):
  `condExp_polyakDir_sub_grad_rpow_le`, `integral_polyakDir_sub_grad_rpow_le`.
- Section 5.1, Lemma 7 (`\label{lem:rate-pm}`, lines 901–934):
  `condExp_potentialSeq_polyak_succ_le`, `integral_potentialSeq_polyak_succ_le`.
- Section 5.1, Proofs of Theorems 1–2 (`\label{def:pk-pm}`, lines 938–1019):
  `pmKnownPotWeight`, `pmUnknownPotWeight`, `integral_norm_grad_polyakIter_uniformOutput`,
  `polyak_known_rate_bound`, `polyak_unknown_rate_bound`.

## Formalization notes

Remark 2(ii) (`main.tex`, line 320) states that when `α ∈ (1, 2)`
is unknown, the unknown-`α` schedules (`pmUnknownEta`, `pmUnknownTheta`, coinciding with the
`α = 2` known-`α` schedules) decay faster than the known-`α` schedules (`pmKnownEta α`,
`pmKnownTheta α`). In fact, `(2α - 1)/(3α - 2) > 3/4` and `α/(3α - 2) > 1/2` for all
`α ∈ (1, 2)`, so the known-`α` schedules are strictly smaller (decay faster) for all `k ≥ 1`, as
proved in `pmKnownEta_lt_pmUnknownEta` and `pmKnownTheta_lt_pmUnknownTheta` and refuted in
`not_pmUnknownEta_le_pmKnownEta` and `not_pmUnknownTheta_le_pmKnownTheta`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_11214

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Gradient InnerProductSpace Topology

section PolyakAnalysis

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ} {ξ : ℕ → Ω → Ξ}

/-! ### Momentum estimation-error recurrence (Lemma 6) -/

/-- Conditional `α`-th moment contraction for the Polyak-momentum gradient estimator `polyakDir`:
conditioning on `sampleFiltration ξ k`, the one-step estimation error satisfies
`𝔼[‖m^{k+1} - ∇ f(x^{k+1})‖^α | ℱ_k] ≤ (1 - θ_k) ‖m^k - ∇ f(x^k)‖^α + 3 L₁^α η_k^α θ_k^{1-α}
+ 2 σ^α θ_k^α`. -/
theorem condExp_polyakDir_sub_grad_rpow_le (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η θ : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1) (k : ℕ) :
    P[fun ω ↦ ‖polyakDir G x₀ η θ ξ (k + 1) ω - ∇ f (polyakIter G x₀ η θ ξ (k + 1) ω)‖ ^ α |
        sampleFiltration ξ k] ≤ᵐ[P]
      fun ω ↦ (1 - θ k) * ‖polyakDir G x₀ η θ ξ k ω - ∇ f (polyakIter G x₀ η θ ξ k ω)‖ ^ α +
        3 * L₁ ^ α * (η k) ^ α * (θ k) ^ (1 - α) + 2 * σ ^ α * (θ k) ^ α := by
  let Y : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    fun ω ↦ (polyakIter G x₀ η θ ξ (k + 1) ω, polyakDir G x₀ η θ ξ k ω)
  let Φ : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Ξ → ℝ :=
    fun p z ↦ ‖((1 - θ k) • p.2 + θ k • G p.1 z) - ∇ f p.1‖ ^ α
  have hY : Measurable[sampleFiltration ξ k] Y :=
    (measurable_sampleFiltration_polyakIter_succ hB.measurable_G x₀ η θ ξ k).prodMk
      (measurable_sampleFiltration_polyakDir hB.measurable_G x₀ η θ ξ k)
  have hΦ : Measurable (Function.uncurry Φ) :=
    ((((measurable_fst.snd.const_smul (1 - θ k)).add
      ((hB.measurable_G.comp (measurable_fst.fst.prodMk measurable_snd)).const_smul (θ k))).sub
      (hB.continuous_grad.measurable.comp measurable_fst.fst)).norm).pow_const α
  have hfun_eq : (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) =
      fun ω ↦ ‖polyakDir G x₀ η θ ξ (k + 1) ω - ∇ f (polyakIter G x₀ η θ ξ (k + 1) ω)‖ ^ α := by
    ext ω; simp [Y, Φ]
  have hInt : Integrable (fun ω ↦ Φ (Y ω) (ξ (k + 1) ω)) P := by
    rw [hfun_eq]; exact integrable_polyakDir_sub_grad_rpow hB hξ x₀ η θ (k + 1)
  have hcond := condExp_sampleFiltration_eq_integral hξ hY hΦ hInt
  rw [hfun_eq] at hcond
  filter_upwards [hcond] with ω hω
  rw [hω]
  set x := polyakIter G x₀ η θ ξ k ω
  set x' := polyakIter G x₀ η θ ξ (k + 1) ω
  set m := polyakDir G x₀ η θ ξ k ω
  set u := (1 - θ k) • (m - ∇ f x) + (1 - θ k) • (∇ f x - ∇ f x')
  have hint_eq : (∫ z, Φ (Y ω) z ∂μ) = ∫ z, ‖u + θ k • (G x' z - ∇ f x')‖ ^ α ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Y, Φ, u]
    congr 2
    simp only [smul_sub, sub_smul, one_smul]; abel
  rw [hint_eq]
  have hnoise := integral_open_alpha_noise_le hB u x' (θ k)
  rw [abs_of_pos (hθ k).1] at hnoise
  have hcontr := norm_one_sub_smul_add_rpow_le hB.one_lt_α hB.α_le_two (hθ k).1 (hθ k).2
    (m - ∇ f x) ((1 - θ k) • (∇ f x - ∇ f x'))
  have hx_diff : ‖x - x'‖ ≤ η k := by
    have hsub : x - x' = η k • normalizedDir m := by
      dsimp only [x, x', m]; rw [polyakIter_succ]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (hη k).le]
    exact mul_le_of_le_one_right (hη k).le (norm_normalizedDir_le_one m)
  have hgrad_step : ‖(1 - θ k) • (∇ f x - ∇ f x')‖ ≤ L₁ * η k := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hθ k).2)]
    calc
      (1 - θ k) * ‖∇ f x - ∇ f x'‖ ≤ 1 * ‖∇ f x - ∇ f x'‖ :=
        mul_le_mul_of_nonneg_right (by linarith [(hθ k).1]) (norm_nonneg _)
      _ ≤ L₁ * ‖x - x'‖ := by rw [one_mul]; exact hB.grad_lipschitz x x'
      _ ≤ L₁ * η k := mul_le_mul_of_nonneg_left hx_diff hB.L₁_pos.le
  have hrpow_step : ‖(1 - θ k) • (∇ f x - ∇ f x')‖ ^ α ≤ L₁ ^ α * (η k) ^ α :=
    (Real.rpow_le_rpow (norm_nonneg _) hgrad_step (by linarith [hB.one_lt_α])).trans_eq
      (Real.mul_rpow hB.L₁_pos.le (hη k).le)
  have hdrift : 3 * (θ k) ^ (1 - α) * ‖(1 - θ k) • (∇ f x - ∇ f x')‖ ^ α ≤
      3 * L₁ ^ α * (η k) ^ α * (θ k) ^ (1 - α) := by
    have h3θ : 0 ≤ 3 * (θ k) ^ (1 - α) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (hθ k).1.le _)
    linarith [mul_le_mul_of_nonneg_left hrpow_step h3θ]
  linarith

/-- Unconditional expectation contraction for the Polyak-momentum gradient estimator `polyakDir`:
`𝔼[‖m^{k+1} - ∇ f(x^{k+1})‖^α] ≤ (1 - θ_k) 𝔼[‖m^k - ∇ f(x^k)‖^α] + 3 L₁^α η_k^α θ_k^{1-α}
+ 2 σ^α θ_k^α`. -/
theorem integral_polyakDir_sub_grad_rpow_le (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η θ : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1) (k : ℕ) :
    (∫ ω, ‖polyakDir G x₀ η θ ξ (k + 1) ω - ∇ f (polyakIter G x₀ η θ ξ (k + 1) ω)‖ ^ α ∂P) ≤
      (1 - θ k) * (∫ ω, ‖polyakDir G x₀ η θ ξ k ω - ∇ f (polyakIter G x₀ η θ ξ k ω)‖ ^ α ∂P) +
        3 * L₁ ^ α * (η k) ^ α * (θ k) ^ (1 - α) + 2 * σ ^ α * (θ k) ^ α := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  set E_k : Ω → ℝ :=
    fun ω ↦ ‖polyakDir G x₀ η θ ξ k ω - ∇ f (polyakIter G x₀ η θ ξ k ω)‖ ^ α
  set C_k : ℝ := 3 * L₁ ^ α * (η k) ^ α * (θ k) ^ (1 - α) + 2 * σ ^ α * (θ k) ^ α
  have hE_int : Integrable (fun ω ↦ (1 - θ k) * E_k ω) P :=
    (integrable_polyakDir_sub_grad_rpow hB hξ x₀ η θ k).const_mul (1 - θ k)
  have hC_int : Integrable (fun _ : Ω ↦ C_k) P := integrable_const C_k
  have hrhs_int : Integrable (fun ω ↦ (1 - θ k) * E_k ω + C_k) P := hE_int.add hC_int
  have hcond :
      P[fun ω ↦ ‖polyakDir G x₀ η θ ξ (k + 1) ω -
          ∇ f (polyakIter G x₀ η θ ξ (k + 1) ω)‖ ^ α | sampleFiltration ξ k] ≤ᵐ[P]
        fun ω ↦ (1 - θ k) * E_k ω + C_k := by
    filter_upwards [condExp_polyakDir_sub_grad_rpow_le hB hξ x₀ hη hθ k] with ω hω
    dsimp only [E_k, C_k]; linarith
  have hmono := integral_le_of_condExp_sampleFiltration_le hξ hrhs_int hcond
  rw [integral_add hE_int hC_int, integral_const_mul, integral_const, probReal_univ,
    one_smul] at hmono
  dsimp only [E_k, C_k] at hmono; linarith

/-! ### Lyapunov potential descent (Lemma 7) -/

/-- One-step conditional expectation descent for the Polyak-momentum Lyapunov potential
`potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ)` along any positive
antitone weight sequence `pSeq`. -/
theorem condExp_potentialSeq_polyak_succ_le (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η θ pSeq : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1) (hp_pos : ∀ k, 0 < pSeq k)
    (hp_anti : Antitone pSeq) (k : ℕ) :
    P[potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) (k + 1) |
        sampleFiltration ξ k] ≤ᵐ[P]
      fun ω ↦ potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) k ω -
        η k * ‖∇ f (polyakIter G x₀ η θ ξ k ω)‖ + L₁ / 2 * (η k) ^ 2 +
        (α - 1) * (2 * η k / α) ^ (α / (α - 1)) / (θ k * pSeq k) ^ (1 / (α - 1)) +
        3 * L₁ ^ α * (θ k) ^ (1 - α) * (η k) ^ α * pSeq k +
        2 * σ ^ α * (θ k) ^ α * pSeq k := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  have hm : sampleFiltration ξ k ≤ (inferInstance : MeasurableSpace Ω) := sampleFiltration_le hξ k
  have : IsFiniteMeasure (P.trim hm) := isFiniteMeasure_trim hm
  let F₁ : Ω → ℝ := fun ω ↦ f (polyakIter G x₀ η θ ξ (k + 1) ω)
  let E₁ : Ω → ℝ :=
    fun ω ↦ ‖polyakDir G x₀ η θ ξ (k + 1) ω - ∇ f (polyakIter G x₀ η θ ξ (k + 1) ω)‖ ^ α
  have hF₁_int : Integrable F₁ P := integrable_f_polyakIter hB hξ x₀ η θ (k + 1)
  have hE₁_int : Integrable E₁ P := integrable_polyakDir_sub_grad_rpow hB hξ x₀ η θ (k + 1)
  have hF₁_meas : StronglyMeasurable[sampleFiltration ξ k] F₁ :=
    hB.continuous_f.stronglyMeasurable.comp_measurable
      (measurable_sampleFiltration_polyakIter_succ hB.measurable_G x₀ η θ ξ k)
  have hpot_eq : potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) (k + 1) =
      F₁ + pSeq (k + 1) • E₁ := by ext ω; simp [F₁, E₁]
  have hadd := condExp_add hF₁_int (hE₁_int.smul (pSeq (k + 1))) (sampleFiltration ξ k)
  have hF₁_ce : P[F₁ | sampleFiltration ξ k] = F₁ :=
    condExp_of_stronglyMeasurable hm hF₁_meas hF₁_int
  have hsmul : P[pSeq (k + 1) • E₁ | sampleFiltration ξ k] =ᵐ[P]
      pSeq (k + 1) • P[E₁ | sampleFiltration ξ k] :=
    condExp_smul (pSeq (k + 1)) E₁ (sampleFiltration ξ k)
  rw [hpot_eq]
  filter_upwards [hadd, hsmul, condExp_polyakDir_sub_grad_rpow_le hB hξ x₀ hη hθ k] with
    ω hadd_ω hsmul_ω hvr_ω
  have hce : P[F₁ + pSeq (k + 1) • E₁ | sampleFiltration ξ k] ω =
      F₁ ω + pSeq (k + 1) * P[E₁ | sampleFiltration ξ k] ω := by
    rw [Pi.add_apply] at hadd_ω; rw [hadd_ω, hF₁_ce, hsmul_ω]; rfl
  rw [hce]
  set x := polyakIter G x₀ η θ ξ k ω
  set m := polyakDir G x₀ η θ ξ k ω
  set e := ‖m - ∇ f x‖
  have hdesc : F₁ ω ≤ f x - η k * ‖∇ f x‖ + 2 * η k * e + L₁ / 2 * (η k) ^ 2 := by
    dsimp only [F₁, e]
    rw [polyakIter_succ, show ‖m - ∇ f x‖ = ‖∇ f x - m‖ from norm_sub_rev m (∇ f x)]
    exact hB.apply_sub_normalizedDir_le x m (hη k)
  have hvr_nn : 0 ≤ (1 - θ k) * e ^ α +
      3 * L₁ ^ α * (η k) ^ α * (θ k) ^ (1 - α) + 2 * σ ^ α * (θ k) ^ α :=
    add_nonneg (add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hθ k).2) (Real.rpow_nonneg (norm_nonneg _) α))
      (by positivity [hB.L₁_pos, hη k, (hθ k).1])) (by positivity [hB.σ_pos, (hθ k).1])
  have hp_step : pSeq (k + 1) * P[E₁ | sampleFiltration ξ k] ω ≤
      pSeq k * ((1 - θ k) * e ^ α +
        3 * L₁ ^ α * (η k) ^ α * (θ k) ^ (1 - α) + 2 * σ ^ α * (θ k) ^ α) :=
    (mul_le_mul_of_nonneg_left hvr_ω (hp_pos (k + 1)).le).trans
      (mul_le_mul_of_nonneg_right (hp_anti (Nat.le_succ k)) hvr_nn)
  have hyoung := two_mul_mul_le_young hB.one_lt_α (hη k).le
    (mul_pos (hθ k).1 (hp_pos k)) (norm_nonneg (m - ∇ f x))
  have hα_pos : 0 < α := by linarith [hB.one_lt_α]
  have hyoung_eq :
      (α - 1) * (2 * η k) ^ (α / (α - 1)) /
          (α ^ (α / (α - 1)) * (θ k * pSeq k) ^ (1 / (α - 1))) =
        (α - 1) * (2 * η k / α) ^ (α / (α - 1)) / (θ k * pSeq k) ^ (1 / (α - 1)) := by
    rw [Real.div_rpow (by positivity [hη k]) hα_pos.le (α / (α - 1)), ← div_div, mul_div_assoc]
  rw [hyoung_eq] at hyoung
  rw [potentialSeq_apply]
  change F₁ ω + pSeq (k + 1) * P[E₁ | sampleFiltration ξ k] ω ≤
    (f x + pSeq k * e ^ α) - η k * ‖∇ f x‖ + L₁ / 2 * (η k) ^ 2 +
      (α - 1) * (2 * η k / α) ^ (α / (α - 1)) / (θ k * pSeq k) ^ (1 / (α - 1)) +
      3 * L₁ ^ α * (θ k) ^ (1 - α) * (η k) ^ α * pSeq k +
      2 * σ ^ α * (θ k) ^ α * pSeq k
  linarith

/-- One-step total expectation descent for the Polyak-momentum Lyapunov potential
`potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ)`. -/
theorem integral_potentialSeq_polyak_succ_le (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η θ pSeq : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1) (hp_pos : ∀ k, 0 < pSeq k)
    (hp_anti : Antitone pSeq) (k : ℕ) :
    (∫ ω, potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) (k + 1) ω ∂P) ≤
      (∫ ω, potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) k ω ∂P) -
        η k * (∫ ω, ‖∇ f (polyakIter G x₀ η θ ξ k ω)‖ ∂P) + L₁ / 2 * (η k) ^ 2 +
        (α - 1) * (2 * η k / α) ^ (α / (α - 1)) / (θ k * pSeq k) ^ (1 / (α - 1)) +
        3 * L₁ ^ α * (θ k) ^ (1 - α) * (η k) ^ α * pSeq k +
        2 * σ ^ α * (θ k) ^ α * pSeq k := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  set Pk : Ω → ℝ := potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) k
  set Gk : Ω → ℝ := fun ω ↦ ‖∇ f (polyakIter G x₀ η θ ξ k ω)‖
  set Dk : ℝ := L₁ / 2 * (η k) ^ 2 +
    (α - 1) * (2 * η k / α) ^ (α / (α - 1)) / (θ k * pSeq k) ^ (1 / (α - 1)) +
    3 * L₁ ^ α * (θ k) ^ (1 - α) * (η k) ^ α * pSeq k + 2 * σ ^ α * (θ k) ^ α * pSeq k
  have hPk_int : Integrable Pk P := integrable_potentialSeq_polyak hB hξ x₀ η θ pSeq k
  have hGk_int : Integrable (fun ω ↦ η k * Gk ω) P :=
    (integrable_norm_grad_polyakIter hB hξ x₀ η θ k).const_mul (η k)
  have hsub_int : Integrable (fun ω ↦ Pk ω - η k * Gk ω) P := hPk_int.sub hGk_int
  have hDk_int : Integrable (fun _ : Ω ↦ Dk) P := integrable_const Dk
  have hrhs_int : Integrable (fun ω ↦ (Pk ω - η k * Gk ω) + Dk) P := hsub_int.add hDk_int
  have hcond :
      P[potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) (k + 1) |
          sampleFiltration ξ k] ≤ᵐ[P]
        fun ω ↦ (Pk ω - η k * Gk ω) + Dk := by
    filter_upwards [condExp_potentialSeq_polyak_succ_le hB hξ x₀ hη hθ hp_pos hp_anti k] with
      ω hω
    dsimp only [Pk, Gk, Dk]; linarith
  have hmono := integral_le_of_condExp_sampleFiltration_le hξ hrhs_int hcond
  rw [integral_add hsub_int hDk_int, integral_sub hPk_int hGk_int, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  dsimp only [Pk, Gk, Dk] at hmono; linarith

end PolyakAnalysis

/-! ### Potential weight schedules, uniform output bridge, and telescoping helper -/

/-- Potential weight schedule `p_k = (k + 1)^{(α² - 3α + 2) / (3α - 2)}` for Polyak momentum with
known tail exponent `α`. -/
def pmKnownPotWeight (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ ((α ^ 2 - 3 * α + 2) / (3 * α - 2))

/-- Definitional unfolding of `pmKnownPotWeight`. -/
theorem pmKnownPotWeight_def (α : ℝ) (k : ℕ) :
    pmKnownPotWeight α k = ((k : ℝ) + 1) ^ ((α ^ 2 - 3 * α + 2) / (3 * α - 2)) := by rfl

@[simp, grind =]
theorem pmKnownPotWeight_apply (α : ℝ) (k : ℕ) :
    pmKnownPotWeight α k = ((k : ℝ) + 1) ^ ((α ^ 2 - 3 * α + 2) / (3 * α - 2)) := by rfl

/-- Potential weight schedule `p_k = (k + 1)^{(2α² - 5α + 2) / (4α)}` for Polyak momentum with
unknown tail exponent `α`. -/
def pmUnknownPotWeight (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) ^ ((2 * α ^ 2 - 5 * α + 2) / (4 * α))

/-- Definitional unfolding of `pmUnknownPotWeight`. -/
theorem pmUnknownPotWeight_def (α : ℝ) (k : ℕ) :
    pmUnknownPotWeight α k = ((k : ℝ) + 1) ^ ((2 * α ^ 2 - 5 * α + 2) / (4 * α)) := by rfl

@[simp, grind =]
theorem pmUnknownPotWeight_apply (α : ℝ) (k : ℕ) :
    pmUnknownPotWeight α k = ((k : ℝ) + 1) ^ ((2 * α ^ 2 - 5 * α + 2) / (4 * α)) := by rfl

private lemma polyakIter_and_Dir_comp_stream {n : ℕ} {Ω Ξ : Type*}
    (G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    polyakIter G x₀ η θ (fun j (s : ℕ → Ξ) ↦ s j) k (fun j ↦ ξ j ω) =
        polyakIter G x₀ η θ ξ k ω ∧
      polyakDir G x₀ η θ (fun j (s : ℕ → Ξ) ↦ s j) k (fun j ↦ ξ j ω) =
        polyakDir G x₀ η θ ξ k ω := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih.1, ih.2]

section PolyakRatesAndComplexity

variable {n : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {G : EuclideanSpace ℝ (Fin n) → Ξ → EuclideanSpace ℝ (Fin n)}
  {μ : Measure Ξ} {P : Measure Ω} {fLow L₁ σ α : ℝ} {ξ : ℕ → Ω → Ξ}

/-- Uniform output-index expectation identity for Algorithm 1: when `ι_K` is drawn uniformly from
`{0, …, K - 1}` independently of the sample stream `ξ`,
`𝔼[‖∇ f(x^{ι_K})‖] = K⁻¹ ∑_{k=0}^{K-1} 𝔼[‖∇ f(x^k)‖]`. -/
theorem integral_norm_grad_polyakIter_uniformOutput (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) (η θ : ℕ → ℝ)
    {K : ℕ} {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (polyakIter G x₀ η θ ξ (ι_K ω) ω)‖ ∂P) =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ∫ ω, ‖∇ f (polyakIter G x₀ η θ ξ k ω)‖ ∂P := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  let ξCoord : ℕ → (ℕ → Ξ) → Ξ := fun j s ↦ s j
  let ψ : ℕ → (ℕ → Ξ) → ℝ := fun k s ↦ ‖∇ f (polyakIter G x₀ η θ ξCoord k s)‖
  have hψ_eval : ∀ k ω, ψ k (fun j ↦ ξ j ω) = ‖∇ f (polyakIter G x₀ η θ ξ k ω)‖ := fun k ω ↦ by
    dsimp only [ψ, ξCoord]; rw [(polyakIter_and_Dir_comp_stream G x₀ η θ ξ k ω).1]
  have hψ_meas : ∀ k < K, Measurable (ψ k) := by
    intro k _
    have hle : sampleFiltration ξCoord k ≤ (inferInstance : MeasurableSpace (ℕ → Ξ)) := by
      rw [sampleFiltration_def]
      exact TauCeti.Probability.blockSigma_le (Set.Iic k) (fun i _ ↦ measurable_pi_apply i)
    exact (hB.continuous_grad.measurable.comp
      ((measurable_sampleFiltration_polyakIter hB.measurable_G x₀ η θ ξCoord k).mono
        hle le_rfl)).norm
  have hψ_int : ∀ k < K, Integrable (fun ω ↦ ψ k (fun j ↦ ξ j ω)) P := fun k _ ↦ by
    simp_rw [hψ_eval k]; exact integrable_norm_grad_polyakIter hB hξ x₀ η θ k
  simpa only [hψ_eval] using integral_comp_isUniformOutputIndex hξ.measurable hι hψ_meas hψ_int

/-- Telescoped stationarity average bound for Algorithm 1 along a positive antitone step-size
schedule `η` and positive antitone potential weight schedule `pSeq` with `pSeq 0 = 1`. -/
private theorem average_grad_polyak_le (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {η θ pSeq : ℕ → ℝ}
    (hη : ∀ k, 0 < η k) (hη_anti : Antitone η) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hp_pos : ∀ k, 0 < pSeq k) (hp_anti : Antitone pSeq) (hp₀ : pSeq 0 = 1)
    {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (∫ ω, ‖∇ f (polyakIter G x₀ η θ ξ k ω)‖ ∂P) ≤
      (f x₀ - fLow + σ ^ α +
        ∑ k ∈ Finset.range K,
          (L₁ / 2 * (η k) ^ 2 +
            (α - 1) * (2 * η k / α) ^ (α / (α - 1)) / (θ k * pSeq k) ^ (1 / (α - 1)) +
            3 * L₁ ^ α * (θ k) ^ (1 - α) * (η k) ^ α * pSeq k +
            2 * σ ^ α * (θ k) ^ α * pSeq k)) /
        ((K : ℝ) * η (K - 1)) := by
  have : IsProbabilityMeasure P := hξ.isProbabilityMeasure_left
  let EP : ℕ → ℝ := fun k ↦
    ∫ ω, potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) k ω ∂P
  let EG : ℕ → ℝ := fun k ↦ ∫ ω, ‖∇ f (polyakIter G x₀ η θ ξ k ω)‖ ∂P
  let D : ℕ → ℝ := fun k ↦
    L₁ / 2 * (η k) ^ 2 +
      (α - 1) * (2 * η k / α) ^ (α / (α - 1)) / (θ k * pSeq k) ^ (1 / (α - 1)) +
      3 * L₁ ^ α * (θ k) ^ (1 - α) * (η k) ^ α * pSeq k +
      2 * σ ^ α * (θ k) ^ α * pSeq k
  have htel : ∀ N : ℕ,
      EP N + ∑ k ∈ Finset.range N, η k * EG k ≤ EP 0 + ∑ k ∈ Finset.range N, D k := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      have hstep := integral_potentialSeq_polyak_succ_le hB hξ x₀ hη hθ hp_pos hp_anti m
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      dsimp only [EP, EG, D] at ih ⊢
      linarith
  have hEP0 : EP 0 ≤ f x₀ + σ ^ α := by
    have h0_eq : potentialSeq f α pSeq (polyakIter G x₀ η θ ξ) (polyakDir G x₀ η θ ξ) 0 =
        fun ω ↦ f x₀ + ‖G x₀ (ξ 0 ω) - ∇ f x₀‖ ^ α := by ext ω; simp [hp₀]
    dsimp only [EP]
    rw [h0_eq, integral_add (integrable_const (f x₀)) ?_, integral_const, probReal_univ, one_smul]
    · linarith [integral_init_central_moment_le hB hξ x₀]
    · simpa only [polyakDir_zero, polyakIter_zero] using
        integrable_polyakDir_sub_grad_rpow hB hξ x₀ η θ 0
  have hEPK : fLow ≤ EP K := by
    have hmono := integral_mono (integrable_const fLow)
      (integrable_potentialSeq_polyak hB hξ x₀ η θ pSeq K) fun ω ↦ by
        rw [potentialSeq_apply]
        linarith [hB.lower_bound (polyakIter G x₀ η θ ξ K ω),
          mul_nonneg (hp_pos K).le
            (Real.rpow_nonneg (norm_nonneg
              (polyakDir G x₀ η θ ξ K ω - ∇ f (polyakIter G x₀ η θ ξ K ω))) α)]
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  have hsum_eta : η (K - 1) * ∑ k ∈ Finset.range K, EG k ≤ ∑ k ∈ Finset.range K, η k * EG k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
      (hη_anti (by have := Finset.mem_range.mp hk; omega)) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hden_pos : 0 < (K : ℝ) * η (K - 1) := mul_pos hK_pos (hη (K - 1))
  rw [inv_mul_eq_div, div_le_div_iff₀ hK_pos hden_pos]
  nlinarith [htel K]

private lemma one_lt_log_of_three_le {K : ℕ} (hK : 3 ≤ K) : 1 < Real.log (K : ℝ) := by
  have hK_real : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log (K : ℝ) :=
      Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hK_real)

/-! ### Known-`α` stationarity rate bound and Theorem 1 -/

private lemma sum_range_known_eta_sq_le_four {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2)
    {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.range K, (pmKnownEta α k) ^ 2 ≤ 4 := by
  have hd_pos : 0 < 3 * α - 2 := by linarith
  have hα_pos : 0 < α := by linarith
  have hd_ne : 3 * α - 2 ≠ 0 := hd_pos.ne'
  have hα_ne : α ≠ 0 := hα_pos.ne'
  set β : ℝ := 2 * (2 * α - 1) / (3 * α - 2)
  have hβ_gt_one : 1 < β := by dsimp only [β]; rw [one_lt_div hd_pos]; linarith
  have hterm : ∀ k : ℕ, (pmKnownEta α k) ^ 2 = 1 / ((k : ℝ) + 1) ^ β := by
    intro k
    have ht_pos : 0 < (k : ℝ) + 1 := by positivity
    rw [pmKnownEta_apply, div_pow, one_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ _) 2,
      ← Real.rpow_mul ht_pos.le]
    congr 2; dsimp only [β]; ring
  simp_rw [hterm]
  have hbij : ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) ^ β =
      ∑ r ∈ Finset.Icc 1 K, (1 : ℝ) / (r : ℝ) ^ β := by
    refine Finset.sum_nbij (fun k : ℕ ↦ k + 1)
      (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun r hr ↦ by
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Icc, Finset.mem_range] at hr ⊢
        exact ⟨r - 1, by omega, by omega⟩)
      (fun _ _ ↦ by push_cast; rfl)
  rw [hbij]
  have hser : ∑ r ∈ Finset.Icc 1 K, (1 : ℝ) / (r : ℝ) ^ β ≤
      (1 / (1 - β)) * (((K : ℝ) + 1 / 2) ^ (1 - β) - ((1 : ℝ) - 1 / 2) ^ (1 - β)) := by
    simpa using sum_Icc_inv_rpow_ne_one_le (a := 1) (b := K) le_rfl hK (Or.inr hβ_gt_one)
  have h1β : 1 - β = -(α / (3 * α - 2)) := by dsimp only [β]; grind
  have hdiv_eq : 1 / (1 - β) = -((3 * α - 2) / α) := by rw [h1β]; grind
  have hK_rpow_pos : 0 < ((K : ℝ) + 1 / 2) ^ (1 - β) :=
    Real.rpow_pos_of_pos (by positivity) (1 - β)
  have hhalf_rpow : ((1 : ℝ) - 1 / 2) ^ (1 - β) = (2 : ℝ) ^ (α / (3 * α - 2)) := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, h1β,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      inv_inv]
  have hprod_bound : ((3 * α - 2) / α) * (2 : ℝ) ^ (α / (3 * α - 2)) ≤ 4 := by
    have hfac1 : (3 * α - 2) / α ≤ 2 := (div_le_iff₀ hα_pos).mpr (by linarith)
    have hfac2 : (2 : ℝ) ^ (α / (3 * α - 2)) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1 : ℝ) ≤ 2) ((div_le_one hd_pos).mpr (by linarith))
    linarith [mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)]
  have hser2 : (1 / (1 - β)) * (((K : ℝ) + 1 / 2) ^ (1 - β) - ((1 : ℝ) - 1 / 2) ^ (1 - β)) ≤
      ((3 * α - 2) / α) * (2 : ℝ) ^ (α / (3 * α - 2)) := by
    rw [hdiv_eq, hhalf_rpow]
    nlinarith [div_pos hd_pos hα_pos]
  exact hser.trans (hser2.trans hprod_bound)

/-- Intermediate stationarity rate bound for Algorithm 1 with known tail exponent `α`: for all
`K ≥ 3`, `𝔼[‖∇ f(x^{ι_K})‖] ≤ M_{1,α} ln K / K^{(α - 1) / (3α - 2)}`. -/
theorem polyak_known_rate_bound (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 3 ≤ K)
    {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (polyakIter G x₀ (pmKnownEta α) (pmKnownTheta α) ξ (ι_K ω) ω)‖ ∂P) ≤
      M1Alpha f x₀ fLow L₁ σ α * Real.log (K : ℝ) /
        (K : ℝ) ^ ((α - 1) / (3 * α - 2)) := by
  have hα₁ := hB.one_lt_α; have hα₂ := hB.α_le_two
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hd_pos : 0 < 3 * α - 2 := by linarith
  have hα1_ne : α - 1 ≠ 0 := hα1_pos.ne'
  have hd_ne : 3 * α - 2 ≠ 0 := hd_pos.ne'
  have hη_pos : ∀ k, 0 < pmKnownEta α k := fun k ↦ by
    rw [pmKnownEta_apply]; exact one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hη_anti : Antitone (pmKnownEta α) := fun i j hij ↦ by
    rw [pmKnownEta_apply, pmKnownEta_apply]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        (div_nonneg (by linarith) hd_pos.le))
  have hθ_bd : ∀ k, 0 < pmKnownTheta α k ∧ pmKnownTheta α k ≤ 1 := fun k ↦ by
    rw [pmKnownTheta_apply]
    have hrpow_ge : 1 ≤ ((k : ℝ) + 1) ^ (α / (3 * α - 2)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (div_nonneg hα_pos.le hd_pos.le)
    exact ⟨one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hrpow_ge),
      (div_le_one (lt_of_lt_of_le zero_lt_one hrpow_ge)).mpr hrpow_ge⟩
  have hp_pos : ∀ k, 0 < pmKnownPotWeight α k := fun k ↦ by
    rw [pmKnownPotWeight_apply]; exact Real.rpow_pos_of_pos (by positivity) _
  have hp_anti : Antitone (pmKnownPotWeight α) := fun i j hij ↦ by
    rw [pmKnownPotWeight_apply, pmKnownPotWeight_apply]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd_pos.le)
  rw [integral_norm_grad_polyakIter_uniformOutput hB hξ x₀ (pmKnownEta α) (pmKnownTheta α) hι]
  have havg := average_grad_polyak_le hB hξ x₀ hη_pos hη_anti hθ_bd hp_pos hp_anti (by simp)
    (by omega : 1 ≤ K)
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hden_eq : (K : ℝ) * pmKnownEta α (K - 1) = (K : ℝ) ^ ((α - 1) / (3 * α - 2)) := by
    have hK_sub : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ K)
    rw [pmKnownEta_apply, hK_sub, mul_one_div]
    nth_rw 1 [← Real.rpow_one (K : ℝ)]
    rw [← Real.rpow_sub hK_pos]; congr 1; grind
  let Rk : ℕ → ℝ := fun k ↦
    (α - 1) * (2 * pmKnownEta α k / α) ^ (α / (α - 1)) /
        (pmKnownTheta α k * pmKnownPotWeight α k) ^ (1 / (α - 1)) +
      3 * L₁ ^ α * (pmKnownTheta α k) ^ (1 - α) * (pmKnownEta α k) ^ α * pmKnownPotWeight α k +
      2 * σ ^ α * (pmKnownTheta α k) ^ α * pmKnownPotWeight α k
  set C_tail : ℝ := (α - 1) * (2 / α) ^ (α / (α - 1)) + 3 * L₁ ^ α + 2 * σ ^ α
  have hterm_eq : ∀ k : ℕ, Rk k = C_tail * (1 / ((k : ℝ) + 1)) := by
    intro k
    set t : ℝ := (k : ℝ) + 1
    have ht_pos : 0 < t := by positivity
    have hη_t : pmKnownEta α k = t ^ (-((2 * α - 1) / (3 * α - 2))) := by
      rw [pmKnownEta_apply, one_div, ← Real.rpow_neg ht_pos.le]
    have hθ_t : pmKnownTheta α k = t ^ (-(α / (3 * α - 2))) := by
      rw [pmKnownTheta_apply, one_div, ← Real.rpow_neg ht_pos.le]
    have hp_t : pmKnownPotWeight α k = t ^ ((α ^ 2 - 3 * α + 2) / (3 * α - 2)) := by
      rw [pmKnownPotWeight_apply]
    have ht_inv : t ^ (-1 : ℝ) = 1 / t := by rw [Real.rpow_neg_one, one_div]
    have hy : (α - 1) * (2 * pmKnownEta α k / α) ^ (α / (α - 1)) /
        (pmKnownTheta α k * pmKnownPotWeight α k) ^ (1 / (α - 1)) =
        (α - 1) * (2 / α) ^ (α / (α - 1)) * (1 / t) := by
      rw [show 2 * pmKnownEta α k / α = (2 / α) * pmKnownEta α k by ring,
        Real.mul_rpow (by positivity) (hη_pos k).le, ← mul_assoc, hη_t, hθ_t, hp_t,
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos, ← Real.rpow_mul ht_pos.le,
        mul_div_assoc ((α - 1) * (2 / α) ^ (α / (α - 1))), ← Real.rpow_sub ht_pos, ← ht_inv]
      congr 2; grind
    have hdr : 3 * L₁ ^ α * (pmKnownTheta α k) ^ (1 - α) * (pmKnownEta α k) ^ α *
        pmKnownPotWeight α k = 3 * L₁ ^ α * (1 / t) := by
      rw [hθ_t, hη_t, hp_t, ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le,
        mul_assoc (3 * L₁ ^ α), mul_assoc (3 * L₁ ^ α), ← Real.rpow_add ht_pos,
        ← Real.rpow_add ht_pos, ← ht_inv]
      congr 2; grind
    have hns : 2 * σ ^ α * (pmKnownTheta α k) ^ α * pmKnownPotWeight α k =
        2 * σ ^ α * (1 / t) := by
      rw [hθ_t, hp_t, ← Real.rpow_mul ht_pos.le, mul_assoc (2 * σ ^ α),
        ← Real.rpow_add ht_pos, ← ht_inv]
      congr 2; grind
    dsimp only [Rk, C_tail]; rw [hy, hdr, hns]; ring
  have hlog_gt : 1 < Real.log (K : ℝ) := one_lt_log_of_three_le hK
  have hharm := sum_range_inv_add_one_le_two_log hK
  have hsq := sum_range_known_eta_sq_le_four hα₁ hα₂ (by omega : 1 ≤ K)
  have hsplit : ∀ k : ℕ,
      L₁ / 2 * (pmKnownEta α k) ^ 2 +
        (α - 1) * (2 * pmKnownEta α k / α) ^ (α / (α - 1)) /
          (pmKnownTheta α k * pmKnownPotWeight α k) ^ (1 / (α - 1)) +
        3 * L₁ ^ α * (pmKnownTheta α k) ^ (1 - α) * (pmKnownEta α k) ^ α *
          pmKnownPotWeight α k +
        2 * σ ^ α * (pmKnownTheta α k) ^ α * pmKnownPotWeight α k =
      L₁ / 2 * (pmKnownEta α k) ^ 2 + C_tail * (1 / ((k : ℝ) + 1)) := fun k ↦ by
    have := hterm_eq k; dsimp only [Rk] at this; linarith
  have hsum_bd : f x₀ - fLow + σ ^ α +
      ∑ k ∈ Finset.range K, (L₁ / 2 * (pmKnownEta α k) ^ 2 + C_tail * (1 / ((k : ℝ) + 1))) ≤
      M1Alpha f x₀ fLow L₁ σ α * Real.log (K : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, M1Alpha_def]
    have hinit_nn : 0 ≤ f x₀ - fLow + σ ^ α := by
      linarith [hB.lower_bound x₀, Real.rpow_pos_of_pos hB.σ_pos α]
    have hC_nn : 0 ≤ C_tail := by
      dsimp only [C_tail]; positivity [hα1_pos, hα_pos, hB.L₁_pos, hB.σ_pos]
    have htail_le := mul_le_mul_of_nonneg_left hharm hC_nn
    dsimp only [C_tail] at htail_le
    nlinarith [hB.L₁_pos]
  simp_rw [hsplit] at havg
  rw [hden_eq] at havg
  exact havg.trans (div_le_div_of_nonneg_right hsum_bd (Real.rpow_pos_of_pos hK_pos _).le)

/-- Oracle complexity of Algorithm 1 with known tail exponent `α`: under `BasicAssumption`, for
every `ε ∈ (0, 1)` and horizon `K` above the `Õ(ε^{-(3α - 2) / (α - 1)})` threshold, the uniformly
sampled iterate `x^{ι_K}` satisfies `𝔼[‖∇ f(x^{ι_K})‖] ≤ ε`. -/
theorem polyak_known_complexity (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {K : ℕ} {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K)
    (hK : max (((2 * (3 * α - 2) * M1Alpha f x₀ fLow L₁ σ α / ((α - 1) * ε)) *
        Real.log (2 * (3 * α - 2) * M1Alpha f x₀ fLow L₁ σ α / ((α - 1) * ε))) ^
        ((3 * α - 2) / (α - 1))) 3 ≤ (K : ℝ)) :
    (∫ ω, ‖∇ f (polyakIter G x₀ (pmKnownEta α) (pmKnownTheta α) ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hK3 : 3 ≤ K := by exact_mod_cast le_of_max_le_right hK
  have hrate := polyak_known_rate_bound hB hξ x₀ hK3 hι
  have hα₁ := hB.one_lt_α; have hα₂ := hB.α_le_two
  have hα1_pos : 0 < α - 1 := by linarith
  have hd_pos : 0 < 3 * α - 2 := by linarith
  have hα1_ne : α - 1 ≠ 0 := hα1_pos.ne'
  have hd_ne : 3 * α - 2 ≠ 0 := hd_pos.ne'
  have hε_ne : ε ≠ 0 := hε₀.ne'
  set M : ℝ := M1Alpha f x₀ fLow L₁ σ α
  have hM_gt_two : 2 < M := by
    dsimp only [M]; rw [M1Alpha_def]
    linarith [one_le_young_alpha_const hα₁ hα₂, sub_nonneg.mpr (hB.lower_bound x₀),
      Real.rpow_pos_of_pos hB.σ_pos α, Real.rpow_pos_of_pos hB.L₁_pos α, hB.L₁_pos]
  have hM_pos : 0 < M := by linarith
  have hM_ne : M ≠ 0 := hM_pos.ne'
  set β : ℝ := (α - 1) / (3 * α - 2)
  have hβ₀ : 0 < β := div_pos hα1_pos hd_pos
  have hβ₁ : β < 1 := (div_lt_one hd_pos).mpr (by linarith)
  set u : ℝ := (α - 1) * ε / (2 * (3 * α - 2) * M)
  have hu₀ : 0 < u := div_pos (mul_pos hα1_pos hε₀) (by positivity)
  have hu₁ : u < Real.exp (-1) := by
    have hu_lt_q : u < 1 / 4 := by dsimp only [u]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hq_lt : (1 / 4 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    exact hu_lt_q.trans hq_lt
  have hu_inv : 1 / u = 2 * (3 * α - 2) * M / ((α - 1) * ε) := by dsimp only [u]; grind
  have hβ_inv : 1 / β = (3 * α - 2) / (α - 1) := by dsimp only [β]; grind
  have hv : (u⁻¹ * Real.log (1 / u)) ^ (1 / β) ≤ (K : ℝ) := by
    rw [← one_div u, hu_inv, hβ_inv]; exact le_of_max_le_left hK
  have hinv_bd := rpow_neg_mul_log_le hβ₀ hβ₁ hu₀ hu₁ hv
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hrhs_eq : 2 * u / β = ε / M := by dsimp only [u, β]; grind
  rw [hrhs_eq] at hinv_bd
  refine hrate.trans ?_
  rw [show M * Real.log (K : ℝ) / (K : ℝ) ^ β = M * ((K : ℝ) ^ (-β) * Real.log (K : ℝ)) by
    rw [Real.rpow_neg hK_pos.le, mul_div_assoc, div_eq_mul_inv, mul_comm (Real.log (K : ℝ))]]
  exact (mul_le_mul_of_nonneg_left hinv_bd hM_pos.le).trans_eq (mul_div_cancel₀ ε hM_ne)

/-! ### Unknown-`α` stationarity rate bound and Theorem 2 -/

/-- Intermediate stationarity rate bound for Algorithm 1 with unknown tail exponent `α`: for all
`K ≥ 3`, `𝔼[‖∇ f(x^{ι_K})‖] ≤ M̃_{1,α} ln K / K^{1/4} + M̂_{1,α} ln K / K^{(α - 1) / (2α)}`. -/
theorem polyak_unknown_rate_bound (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {K : ℕ} (hK : 3 ≤ K)
    {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K) :
    (∫ ω, ‖∇ f (polyakIter G x₀ pmUnknownEta pmUnknownTheta ξ (ι_K ω) ω)‖ ∂P) ≤
      M1AlphaTilde f x₀ fLow L₁ σ α * Real.log (K : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 4) +
        M1AlphaHat σ α * Real.log (K : ℝ) / (K : ℝ) ^ ((α - 1) / (2 * α)) := by
  have hα₁ := hB.one_lt_α; have hα₂ := hB.α_le_two
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα1_ne : α - 1 ≠ 0 := hα1_pos.ne'
  have hη_pos : ∀ k, 0 < pmUnknownEta k := fun k ↦ by
    rw [pmUnknownEta_apply]; exact one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hη_anti : Antitone pmUnknownEta := fun i j hij ↦ by
    rw [pmUnknownEta_apply, pmUnknownEta_apply]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        (by norm_num))
  have hθ_bd : ∀ k, 0 < pmUnknownTheta k ∧ pmUnknownTheta k ≤ 1 := fun k ↦ by
    rw [pmUnknownTheta_apply]
    have hrpow_ge : 1 ≤ ((k : ℝ) + 1) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    exact ⟨one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hrpow_ge),
      (div_le_one (lt_of_lt_of_le zero_lt_one hrpow_ge)).mpr hrpow_ge⟩
  have hp_pos : ∀ k, 0 < pmUnknownPotWeight α k := fun k ↦ by
    rw [pmUnknownPotWeight_apply]; exact Real.rpow_pos_of_pos (by positivity) _
  have hp_anti : Antitone (pmUnknownPotWeight α) := fun i j hij ↦ by
    rw [pmUnknownPotWeight_apply, pmUnknownPotWeight_apply]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hij 1)
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
  rw [integral_norm_grad_polyakIter_uniformOutput hB hξ x₀ pmUnknownEta pmUnknownTheta hι]
  have havg := average_grad_polyak_le hB hξ x₀ hη_pos hη_anti hθ_bd hp_pos hp_anti (by simp)
    (by omega : 1 ≤ K)
  have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hden_eq : (K : ℝ) * pmUnknownEta (K - 1) = (K : ℝ) ^ ((1 : ℝ) / 4) := by
    have hK_sub : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ K)
    rw [pmUnknownEta_apply, hK_sub, mul_one_div]
    nth_rw 1 [← Real.rpow_one (K : ℝ)]
    rw [← Real.rpow_sub hK_pos]; congr 1; norm_num
  set C_hat : ℝ := (α - 1) * (2 / α) ^ (α / (α - 1)) + 2 * σ ^ α
  set C_all : ℝ := L₁ / 2 + 3 * L₁ ^ α + C_hat * (K : ℝ) ^ ((2 - α) / (4 * α))
  have hterm_le : ∀ k ∈ Finset.range K,
      L₁ / 2 * (pmUnknownEta k) ^ 2 +
        (α - 1) * (2 * pmUnknownEta k / α) ^ (α / (α - 1)) /
          (pmUnknownTheta k * pmUnknownPotWeight α k) ^ (1 / (α - 1)) +
        3 * L₁ ^ α * (pmUnknownTheta k) ^ (1 - α) * (pmUnknownEta k) ^ α *
          pmUnknownPotWeight α k +
        2 * σ ^ α * (pmUnknownTheta k) ^ α * pmUnknownPotWeight α k ≤
        C_all * (1 / ((k : ℝ) + 1)) := by
    intro k hk
    set t : ℝ := (k : ℝ) + 1
    have ht_ge_one : 1 ≤ t := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge_one
    have ht_le_K : t ≤ (K : ℝ) := by
      dsimp only [t]; exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hη_t : pmUnknownEta k = t ^ (-((3 : ℝ) / 4)) := by
      rw [pmUnknownEta_apply, one_div, ← Real.rpow_neg ht_pos.le]
    have hθ_t : pmUnknownTheta k = t ^ (-((1 : ℝ) / 2)) := by
      rw [pmUnknownTheta_apply, one_div, ← Real.rpow_neg ht_pos.le]
    have hp_t : pmUnknownPotWeight α k = t ^ ((2 * α ^ 2 - 5 * α + 2) / (4 * α)) := by
      rw [pmUnknownPotWeight_apply]
    have ht_inv : t ^ (-1 : ℝ) = 1 / t := by rw [Real.rpow_neg_one, one_div]
    have hsq_le : L₁ / 2 * (pmUnknownEta k) ^ 2 ≤ (L₁ / 2) * (1 / t) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity [hB.L₁_pos])
      rw [hη_t, ← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht_pos.le,
        show (-((3 : ℝ) / 4)) * ((2 : ℕ) : ℝ) = -(3 / 2 : ℝ) by norm_num, ← ht_inv]
      exact Real.rpow_le_rpow_of_exponent_le ht_ge_one (by norm_num)
    have ht_noise_le : t ^ (-(5 * α - 2) / (4 * α)) ≤
        (K : ℝ) ^ ((2 - α) / (4 * α)) * (1 / t) := by
      rw [show -(5 * α - 2) / (4 * α) = (2 - α) / (4 * α) + (-1) by field_simp; ring,
        Real.rpow_add ht_pos, ht_inv]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht_pos.le ht_le_K (div_nonneg (by linarith) (by positivity)))
        (by positivity)
    have hy_le : (α - 1) * (2 * pmUnknownEta k / α) ^ (α / (α - 1)) /
        (pmUnknownTheta k * pmUnknownPotWeight α k) ^ (1 / (α - 1)) ≤
        (α - 1) * (2 / α) ^ (α / (α - 1)) * ((K : ℝ) ^ ((2 - α) / (4 * α)) * (1 / t)) := by
      have heq : (α - 1) * (2 * pmUnknownEta k / α) ^ (α / (α - 1)) /
          (pmUnknownTheta k * pmUnknownPotWeight α k) ^ (1 / (α - 1)) =
          (α - 1) * (2 / α) ^ (α / (α - 1)) * t ^ (-(5 * α - 2) / (4 * α)) := by
        rw [show 2 * pmUnknownEta k / α = (2 / α) * pmUnknownEta k by ring,
          Real.mul_rpow (by positivity) (hη_pos k).le, ← mul_assoc, hη_t, hθ_t, hp_t,
          ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos, ← Real.rpow_mul ht_pos.le,
          mul_div_assoc ((α - 1) * (2 / α) ^ (α / (α - 1))), ← Real.rpow_sub ht_pos]
        congr 2; field_simp; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left ht_noise_le (by positivity)
    have hdr_le : 3 * L₁ ^ α * (pmUnknownTheta k) ^ (1 - α) * (pmUnknownEta k) ^ α *
        pmUnknownPotWeight α k ≤ 3 * L₁ ^ α * (1 / t) := by
      have heq : 3 * L₁ ^ α * (pmUnknownTheta k) ^ (1 - α) * (pmUnknownEta k) ^ α *
          pmUnknownPotWeight α k = 3 * L₁ ^ α * t ^ ((α ^ 2 - 7 * α + 2) / (4 * α)) := by
        rw [hθ_t, hη_t, hp_t, ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le,
          mul_assoc (3 * L₁ ^ α), mul_assoc (3 * L₁ ^ α), ← Real.rpow_add ht_pos,
          ← Real.rpow_add ht_pos]
        congr 2; field_simp; ring
      rw [heq, ← ht_inv]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht_ge_one
        ((div_le_iff₀ (by positivity)).mpr (by nlinarith))) (by positivity [hB.L₁_pos])
    have hns_le : 2 * σ ^ α * (pmUnknownTheta k) ^ α * pmUnknownPotWeight α k ≤
        2 * σ ^ α * ((K : ℝ) ^ ((2 - α) / (4 * α)) * (1 / t)) := by
      have heq : 2 * σ ^ α * (pmUnknownTheta k) ^ α * pmUnknownPotWeight α k =
          2 * σ ^ α * t ^ (-(5 * α - 2) / (4 * α)) := by
        rw [hθ_t, hp_t, ← Real.rpow_mul ht_pos.le, mul_assoc (2 * σ ^ α),
          ← Real.rpow_add ht_pos]
        congr 2; field_simp; ring
      rw [heq]; exact mul_le_mul_of_nonneg_left ht_noise_le (by positivity [hB.σ_pos])
    dsimp only [C_all, C_hat]; linarith
  have hlog_gt : 1 < Real.log (K : ℝ) := one_lt_log_of_three_le hK
  have hharm := sum_range_inv_add_one_le_two_log hK
  have hC_hat_nn : 0 ≤ C_hat := by dsimp only [C_hat]; positivity [hα1_pos, hα_pos, hB.σ_pos]
  have hC_all_nn : 0 ≤ C_all := by dsimp only [C_all]; positivity [hB.L₁_pos, hC_hat_nn, hK_pos]
  have hsum1 := (Finset.sum_le_sum hterm_le).trans
    ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hharm hC_all_nn))
  have hinit_nn : 0 ≤ f x₀ - fLow + σ ^ α := by
    linarith [hB.lower_bound x₀, Real.rpow_pos_of_pos hB.σ_pos α]
  have hsum_bd : f x₀ - fLow + σ ^ α +
      ∑ k ∈ Finset.range K,
        (L₁ / 2 * (pmUnknownEta k) ^ 2 +
          (α - 1) * (2 * pmUnknownEta k / α) ^ (α / (α - 1)) /
            (pmUnknownTheta k * pmUnknownPotWeight α k) ^ (1 / (α - 1)) +
          3 * L₁ ^ α * (pmUnknownTheta k) ^ (1 - α) * (pmUnknownEta k) ^ α *
            pmUnknownPotWeight α k +
          2 * σ ^ α * (pmUnknownTheta k) ^ α * pmUnknownPotWeight α k) ≤
      M1AlphaTilde f x₀ fLow L₁ σ α * Real.log (K : ℝ) +
        M1AlphaHat σ α * (K : ℝ) ^ ((2 - α) / (4 * α)) * Real.log (K : ℝ) := by
    rw [M1AlphaTilde_def, M1AlphaHat_def]; dsimp only [C_all, C_hat] at hsum1; nlinarith
  rw [hden_eq] at havg
  have hdiv := havg.trans
    (div_le_div_of_nonneg_right hsum_bd (Real.rpow_pos_of_pos hK_pos _).le)
  rw [add_div] at hdiv
  have hpow : (K : ℝ) ^ ((2 - α) / (4 * α)) / (K : ℝ) ^ ((1 : ℝ) / 4) =
      1 / (K : ℝ) ^ ((α - 1) / (2 * α)) := by
    rw [← Real.rpow_sub hK_pos, one_div ((K : ℝ) ^ _), ← Real.rpow_neg hK_pos.le]
    congr 1; field_simp; ring
  have hsecond : M1AlphaHat σ α * (K : ℝ) ^ ((2 - α) / (4 * α)) * Real.log (K : ℝ) /
      (K : ℝ) ^ ((1 : ℝ) / 4) =
      M1AlphaHat σ α * Real.log (K : ℝ) / (K : ℝ) ^ ((α - 1) / (2 * α)) := by
    rw [show M1AlphaHat σ α * (K : ℝ) ^ ((2 - α) / (4 * α)) * Real.log (K : ℝ) /
          (K : ℝ) ^ ((1 : ℝ) / 4) =
        M1AlphaHat σ α * Real.log (K : ℝ) *
          ((K : ℝ) ^ ((2 - α) / (4 * α)) / (K : ℝ) ^ ((1 : ℝ) / 4)) by ring,
      hpow, mul_one_div]
  rwa [hsecond] at hdiv

/-- Oracle complexity of Algorithm 1 with unknown tail exponent `α`: under `BasicAssumption`, for
every `ε ∈ (0, 1)` and horizon `K` above the `Õ(ε^{-4} + ε^{-2α / (α - 1)})` threshold, the
uniformly sampled iterate `x^{ι_K}` satisfies `𝔼[‖∇ f(x^{ι_K})‖] ≤ ε`. -/
theorem polyak_unknown_complexity (hB : BasicAssumption f G μ fLow L₁ σ α)
    (hξ : IsIIDSample ξ μ P) (x₀ : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) {K : ℕ} {ι_K : Ω → ℕ} (hι : IsUniformOutputIndex P ξ K ι_K)
    (hK : max (max (((16 * M1AlphaTilde f x₀ fLow L₁ σ α / ε) *
          Real.log (16 * M1AlphaTilde f x₀ fLow L₁ σ α / ε)) ^ 4)
        (((8 * α * M1AlphaHat σ α / ((α - 1) * ε)) *
          Real.log (8 * α * M1AlphaHat σ α / ((α - 1) * ε))) ^ (2 * α / (α - 1)))) 3 ≤ (K : ℝ)) :
    (∫ ω, ‖∇ f (polyakIter G x₀ pmUnknownEta pmUnknownTheta ξ (ι_K ω) ω)‖ ∂P) ≤ ε := by
  have hK3_real : 3 ≤ (K : ℝ) := le_of_max_le_right hK
  have hK3 : 3 ≤ K := by exact_mod_cast hK3_real
  have hK_pos : 0 < (K : ℝ) := by linarith
  have hrate := polyak_unknown_rate_bound hB hξ x₀ hK3 hι
  have hα₁ := hB.one_lt_α; have hα₂ := hB.α_le_two
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hα1_ne : α - 1 ≠ 0 := hα1_pos.ne'
  have hε_ne : ε ≠ 0 := hε₀.ne'
  set M_tilde : ℝ := M1AlphaTilde f x₀ fLow L₁ σ α
  set M_hat : ℝ := M1AlphaHat σ α
  have hMt_pos : 0 < M_tilde := by
    dsimp only [M_tilde]; rw [M1AlphaTilde_def]
    linarith [sub_nonneg.mpr (hB.lower_bound x₀), Real.rpow_pos_of_pos hB.σ_pos α,
      Real.rpow_pos_of_pos hB.L₁_pos α, hB.L₁_pos]
  have hMt_ne : M_tilde ≠ 0 := hMt_pos.ne'
  have hMh_gt_two : 2 < M_hat := by
    dsimp only [M_hat]; rw [M1AlphaHat_def]
    linarith [one_le_young_alpha_const hα₁ hα₂, Real.rpow_pos_of_pos hB.σ_pos α]
  have hMh_pos : 0 < M_hat := by linarith
  have hMh_ne : M_hat ≠ 0 := hMh_pos.ne'
  -- First branch: `M̃_{1,α} ln K / K^{1/4} ≤ ε / 2`
  set u₁ : ℝ := ε / (16 * M_tilde)
  have hu₁₀ : 0 < u₁ := div_pos hε₀ (by positivity)
  have hinv₁ : (K : ℝ) ^ (-((1 : ℝ) / 4)) * Real.log (K : ℝ) ≤ 2 * u₁ / ((1 : ℝ) / 4) := by
    refine rpow_neg_mul_log_le_of_one_le (by norm_num) (by norm_num) hu₁₀ (by linarith)
      fun hu₁_lt ↦ ?_
    have hu₁_inv : 1 / u₁ = 16 * M_tilde / ε := by dsimp only [u₁]; field_simp
    have hpow_eq : (u₁⁻¹ * Real.log (1 / u₁)) ^ (1 / ((1 : ℝ) / 4)) =
        ((16 * M_tilde / ε) * Real.log (16 * M_tilde / ε)) ^ 4 := by
      rw [show (1 : ℝ) / ((1 : ℝ) / 4) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← one_div u₁, hu₁_inv]
    rw [hpow_eq]; exact le_of_max_le_left (le_of_max_le_left hK)
  have hpart1 : M_tilde * Real.log (K : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 4) ≤ ε / 2 := by
    rw [show M_tilde * Real.log (K : ℝ) / (K : ℝ) ^ ((1 : ℝ) / 4) =
        M_tilde * ((K : ℝ) ^ (-((1 : ℝ) / 4)) * Real.log (K : ℝ)) by
      rw [Real.rpow_neg hK_pos.le, mul_div_assoc, div_eq_mul_inv, mul_comm (Real.log (K : ℝ))]]
    rw [show 2 * u₁ / ((1 : ℝ) / 4) = ε / (2 * M_tilde) by dsimp only [u₁]; field_simp; ring]
      at hinv₁
    exact (mul_le_mul_of_nonneg_left hinv₁ hMt_pos.le).trans_eq (by field_simp)
  -- Second branch: `M̂_{1,α} ln K / K^{(α - 1) / (2α)} ≤ ε / 2`
  set β₂ : ℝ := (α - 1) / (2 * α)
  have hβ₂₀ : 0 < β₂ := div_pos hα1_pos (by positivity)
  have hβ₂₁ : β₂ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  set u₂ : ℝ := (α - 1) * ε / (8 * α * M_hat)
  have hu₂₀ : 0 < u₂ := div_pos (mul_pos hα1_pos hε₀) (by positivity)
  have hu₂₁ : u₂ < Real.exp (-1) := by
    have hu₂_lt : u₂ < 1 / 4 := by dsimp only [u₂]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hq_lt : (1 / 4 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
      linarith [Real.exp_one_lt_d9]
    exact hu₂_lt.trans hq_lt
  have hv₂ : (u₂⁻¹ * Real.log (1 / u₂)) ^ (1 / β₂) ≤ (K : ℝ) := by
    have hu₂_inv : 1 / u₂ = 8 * α * M_hat / ((α - 1) * ε) := by dsimp only [u₂]; field_simp
    have hβ₂_inv : 1 / β₂ = 2 * α / (α - 1) := by dsimp only [β₂]; field_simp
    rw [← one_div u₂, hu₂_inv, hβ₂_inv]
    exact le_of_max_le_right (le_of_max_le_left hK)
  have hinv₂ := rpow_neg_mul_log_le hβ₂₀ hβ₂₁ hu₂₀ hu₂₁ hv₂
  have hpart2 : M_hat * Real.log (K : ℝ) / (K : ℝ) ^ β₂ ≤ ε / 2 := by
    rw [show M_hat * Real.log (K : ℝ) / (K : ℝ) ^ β₂ =
        M_hat * ((K : ℝ) ^ (-β₂) * Real.log (K : ℝ)) by
      rw [Real.rpow_neg hK_pos.le, mul_div_assoc, div_eq_mul_inv, mul_comm (Real.log (K : ℝ))]]
    rw [show 2 * u₂ / β₂ = ε / (2 * M_hat) by dsimp only [u₂, β₂]; field_simp; ring] at hinv₂
    exact (mul_le_mul_of_nonneg_left hinv₂ hMh_pos.le).trans_eq (by field_simp)
  linarith

end PolyakRatesAndComplexity

/-! ### Parameter-schedule comparison (Remark 2(ii)) -/

/-- At `α = 2`, the known-`α` step-size schedule `pmKnownEta 2` coincides with the unknown-`α`
step-size schedule `pmUnknownEta`. -/
theorem pmKnownEta_two_eq_pmUnknownEta (k : ℕ) : pmKnownEta 2 k = pmUnknownEta k := by
  rw [pmKnownEta_apply, pmUnknownEta_apply]
  norm_num

/-- At `α = 2`, the known-`α` momentum schedule `pmKnownTheta 2` coincides with the unknown-`α`
momentum schedule `pmUnknownTheta`. -/
theorem pmKnownTheta_two_eq_pmUnknownTheta (k : ℕ) : pmKnownTheta 2 k = pmUnknownTheta k := by
  rw [pmKnownTheta_apply, pmUnknownTheta_apply]
  norm_num

/-- For `α ∈ (1, 2]`, the known-`α` step-size schedule `pmKnownEta α k` is at most the
unknown-`α` step-size schedule `pmUnknownEta k` at every iteration `k` (with equality at `k = 0` or
`α = 2`). -/
theorem pmKnownEta_le_pmUnknownEta {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (k : ℕ) :
    pmKnownEta α k ≤ pmUnknownEta k := by
  rw [pmKnownEta_apply, pmUnknownEta_apply]
  have hd_pos : 0 < 3 * α - 2 := by linarith
  have hexp : (3 : ℝ) / 4 ≤ (2 * α - 1) / (3 * α - 2) := by
    rw [div_le_div_iff₀ (by norm_num) hd_pos]
    linarith
  have ht_pos : 0 < (k : ℝ) + 1 := by positivity
  have ht_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht_pos _)
    (Real.rpow_le_rpow_of_exponent_le ht_ge hexp)

/-- For `α ∈ (1, 2)` and every `k ≥ 1`, the known-`α` step-size schedule `pmKnownEta α k` is
strictly smaller than (decays faster than) the unknown-`α` schedule `pmUnknownEta k`. -/
theorem pmKnownEta_lt_pmUnknownEta {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {k : ℕ} (hk : 1 ≤ k) :
    pmKnownEta α k < pmUnknownEta k := by
  rw [pmKnownEta_apply, pmUnknownEta_apply]
  have hd_pos : 0 < 3 * α - 2 := by linarith
  have hexp : (3 : ℝ) / 4 < (2 * α - 1) / (3 * α - 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hd_pos]
    linarith
  have ht_pos : 0 < (k : ℝ) + 1 := by positivity
  have ht_gt : (1 : ℝ) < (k : ℝ) + 1 := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos ht_pos _)
    (Real.rpow_lt_rpow_of_exponent_lt ht_gt hexp)

/-- For `α ∈ (1, 2]`, the known-`α` momentum schedule `pmKnownTheta α k` is at most the
unknown-`α` momentum schedule `pmUnknownTheta k` at every iteration `k` (with equality at `k = 0`
or `α = 2`). -/
theorem pmKnownTheta_le_pmUnknownTheta {α : ℝ} (hα₁ : 1 < α) (hα₂ : α ≤ 2) (k : ℕ) :
    pmKnownTheta α k ≤ pmUnknownTheta k := by
  rw [pmKnownTheta_apply, pmUnknownTheta_apply]
  have hd_pos : 0 < 3 * α - 2 := by linarith
  have hexp : (1 : ℝ) / 2 ≤ α / (3 * α - 2) := by
    rw [div_le_div_iff₀ (by norm_num) hd_pos]
    linarith
  have ht_pos : 0 < (k : ℝ) + 1 := by positivity
  have ht_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos ht_pos _)
    (Real.rpow_le_rpow_of_exponent_le ht_ge hexp)

/-- For `α ∈ (1, 2)` and every `k ≥ 1`, the known-`α` momentum schedule `pmKnownTheta α k` is
strictly smaller than (decays faster than) the unknown-`α` schedule `pmUnknownTheta k`. -/
theorem pmKnownTheta_lt_pmUnknownTheta {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {k : ℕ} (hk : 1 ≤ k) :
    pmKnownTheta α k < pmUnknownTheta k := by
  rw [pmKnownTheta_apply, pmUnknownTheta_apply]
  have hd_pos : 0 < 3 * α - 2 := by linarith
  have hexp : (1 : ℝ) / 2 < α / (3 * α - 2) := by
    rw [div_lt_div_iff₀ (by norm_num) hd_pos]
    linarith
  have ht_pos : 0 < (k : ℝ) + 1 := by positivity
  have ht_gt : (1 : ℝ) < (k : ℝ) + 1 := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos ht_pos _)
    (Real.rpow_lt_rpow_of_exponent_lt ht_gt hexp)

/-- Refutation of the reversed Remark 2(ii) comparison for step sizes: for every `α ∈ (1, 2)` and
every `k ≥ 1`, `pmUnknownEta k ≤ pmKnownEta α k` fails. -/
theorem not_pmUnknownEta_le_pmKnownEta {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {k : ℕ} (hk : 1 ≤ k) :
    ¬ pmUnknownEta k ≤ pmKnownEta α k :=
  not_le_of_gt (pmKnownEta_lt_pmUnknownEta hα₁ hα₂ hk)

/-- Refutation of the reversed Remark 2(ii) comparison for momentum weights: for every `α ∈ (1, 2)`
and every `k ≥ 1`, `pmUnknownTheta k ≤ pmKnownTheta α k` fails. -/
theorem not_pmUnknownTheta_le_pmKnownTheta {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) {k : ℕ}
    (hk : 1 ≤ k) : ¬ pmUnknownTheta k ≤ pmKnownTheta α k :=
  not_le_of_gt (pmKnownTheta_lt_pmUnknownTheta hα₁ hα₂ hk)

end Papers.arxiv_2506_11214
