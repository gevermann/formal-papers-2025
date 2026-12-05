module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nada Cvetković, Han Cheng Lie, "Upper and
   lower bounds for local Lipschitz stability of Bayesian posteriors", arXiv:2505.23541,
   https://arxiv.org/abs/2505.23541. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23541.AppendixA
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Section 2: Noninjectivity of Misfit and Prior Maps (`arXiv:2505.23541`)

Noninjectivity of the misfit-to-evidence map, translation equivariance and log-density equivalence
for Gibbs posteriors, failure of uniform $L^\infty$ and $L^p$ ($1 \le p < \infty$) invertibility of
$\Phi \mapsto \log \ell_{\Phi, \mu}$, noninjectivity of the prior-to-evidence map on $D(\nu)$,
injectivity of the prior-to-posterior map under a.e.-positive weights, and concrete uniform
Lebesgue counterexamples on $\mathbb{R}$.

## Main declarations

* Misfit-to-evidence noninjectivity and translation/log-density characterizations:
  `exists_memLp_ne_ae_gibbsPartition_eq`, `not_injective_gibbsPartition_lp`,
  `gibbsPartition_add_const`, `log_gibbsDensity_eq_log_gibbsDensity_ae_iff`.
* Failure of local invertibility of the log-likelihood map:
  `lpNorm_top_sub_const_pos_and_log_gibbsDensity_eq_zero`,
  `not_exists_lip_bound_log_gibbsDensity`,
  `example_misfit_to_log_likelihood_not_locally_invertible`.
* Dominated prior family and prior-map injectivity/noninjectivity:
  `domMeasures`, `domMeasures_def`, `mem_domMeasures`, `gibbsPartition_pos_of_memLp_top`,
  `exists_ne_mem_domMeasures_gibbsPartition_eq`,
  `weightedGibbsPosterior_eq_weightedGibbsPosterior_iff`, `gibbsPosterior_eq_gibbsPosterior_iff`.
* Uniform-measure counterexamples on `ℝ`:
  `example_uniform_domMeasures`, `example_prior_to_evidence_noninjective`,
  `example_prior_to_posterior_noninjective`.

## Source correspondence

* `main.tex` (`arXiv:2505.23541`): Section 2 (`L297–427`) and
  Appendix B (`L1336–1394`), including `\Cref{lemma_noninjectivity_of_dataMisfit_maps}`, equation
  `(2.1)`, `\Cref{example_misfit_to_log_likelihood_map_not_locally_invertible}`,
  `\Cref{lemma_noninjectivity_of_prior_maps}`, `\Cref{example_prior_to_evidence}`, and
  `\Cref{example_prior_to_posterior_noninjective}`.

## Formalization notes

In `L343–350`, the `p = ∞` limit of Example 2.2 fails in general (formalized in `Errata.lean`);
here Example 2.2 establishes the `L^p` limit for `1 ≤ p < ∞`.
-/

public section

namespace Papers.arxiv_2505_23541

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Noninjectivity of misfit-based maps -/

section MisfitNoninjectivity

private lemma gibbsPartition_indicator_const {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {U : Set Θ} (hU : MeasurableSet U) (a : ℝ) :
    gibbsPartition μ (U.indicator fun _ ↦ a) =
      Real.exp (-a) * μ.real U + (1 - μ.real U) := by
  have heq : (fun θ ↦ Real.exp (-(U.indicator (fun _ ↦ a) θ))) =
      fun θ ↦ (Real.exp (-a) - 1) * U.indicator (fun _ ↦ (1 : ℝ)) θ + 1 := by
    ext θ; by_cases hθ : θ ∈ U <;> simp [hθ]
  have hint : Integrable (fun θ ↦ (Real.exp (-a) - 1) * U.indicator (fun _ ↦ (1 : ℝ)) θ) μ :=
    ((integrable_const (1 : ℝ)).indicator hU).const_mul _
  rw [gibbsPartition_eq_integral, heq, integral_add hint (integrable_const 1),
    integral_const_mul, integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one,
    integral_const, probReal_univ, smul_eq_mul, mul_one]
  ring

/-- On any Hausdorff topological probability space whose support is uncountable or has at least two
points, the misfit-to-evidence map `Φ ↦ gibbsPartition μ Φ` is noninjective on `L^p(μ)` (in
the `MemLp` sense) for every `p : ℝ≥0∞`. -/
theorem exists_memLp_ne_ae_gibbsPartition_eq {Θ : Type*} [TopologicalSpace Θ] [T2Space Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) (hsupp : ¬ μ.support.Countable ∨ 2 ≤ ENat.card μ.support) :
    ∃ Φ₁ Φ₂ : Θ → ℝ, MemLp Φ₁ p μ ∧ MemLp Φ₂ p μ ∧ ¬ (Φ₁ =ᵐ[μ] Φ₂) ∧
      gibbsPartition μ Φ₁ = gibbsPartition μ Φ₂ := by
  have h2 : 2 ≤ ENat.card μ.support := hsupp.elim (fun hnc ↦ by
    have : Infinite μ.support := Set.Infinite.to_subtype fun hfin ↦ hnc hfin.countable
    rw [ENat.card_eq_top_of_infinite]; exact le_top) id
  have : Nontrivial μ.support :=
    (ENat.one_lt_card_iff_nontrivial μ.support).mp (lt_of_lt_of_le (by norm_num) h2)
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne⟩ := exists_pair_ne μ.support
  obtain ⟨U₁, U₂, hU₁_open, hU₂_open, hx₁U₁, hx₂U₂, hdisj⟩ :=
    t2_separation (fun h ↦ hne (Subtype.ext h) : x₁ ≠ x₂)
  have hU₁_meas := hU₁_open.measurableSet; have hU₂_meas := hU₂_open.measurableSet
  have hμ₁_pos : 0 < μ U₁ := (Measure.mem_support_iff_forall x₁).mp hx₁ U₁ (hU₁_open.mem_nhds hx₁U₁)
  have hμ₂_pos : 0 < μ U₂ := (Measure.mem_support_iff_forall x₂).mp hx₂ U₂ (hU₂_open.mem_nhds hx₂U₂)
  have hr₁_pos : 0 < μ.real U₁ := ENNReal.toReal_pos hμ₁_pos.ne' (measure_ne_top μ U₁)
  have hr₂_pos : 0 < μ.real U₂ := ENNReal.toReal_pos hμ₂_pos.ne' (measure_ne_top μ U₂)
  set m : ℝ := (1 / 2 : ℝ) * min (μ.real U₁) (μ.real U₂)
  have hm_pos : 0 < m := by positivity
  have hm_lt₁ : m < μ.real U₁ :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_lt (by linarith)
  have hm_lt₂ : m < μ.real U₂ :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt (by linarith)
  set a : ℝ := -Real.log (1 - m / μ.real U₁); set b : ℝ := -Real.log (1 - m / μ.real U₂)
  have ha_pos : 0 < a := neg_pos.mpr
    (Real.log_neg (by rw [sub_pos, div_lt_one hr₁_pos]; exact hm_lt₁)
      (by linarith [div_pos hm_pos hr₁_pos]))
  have ha_exp : Real.exp (-a) = 1 - m / μ.real U₁ := by
    rw [neg_neg, Real.exp_log (by rw [sub_pos, div_lt_one hr₁_pos]; exact hm_lt₁)]
  have hb_exp : Real.exp (-b) = 1 - m / μ.real U₂ := by
    rw [neg_neg, Real.exp_log (by rw [sub_pos, div_lt_one hr₂_pos]; exact hm_lt₂)]
  refine ⟨U₁.indicator (fun _ ↦ a), U₂.indicator (fun _ ↦ b),
    memLp_indicator_const p hU₁_meas.nullMeasurableSet a (Or.inr (measure_ne_top μ U₁)),
    memLp_indicator_const p hU₂_meas.nullMeasurableSet b (Or.inr (measure_ne_top μ U₂)), ?_, ?_⟩
  · intro hae
    exact hμ₁_pos.ne' (measure_mono_null (fun θ hθ ↦ by
      simp [hθ, hdisj.notMem_of_mem_left hθ, ha_pos.ne']) (ae_iff.mp hae))
  · rw [gibbsPartition_indicator_const hU₁_meas, gibbsPartition_indicator_const hU₂_meas,
      ha_exp, hb_exp]
    field_simp [hr₁_pos.ne', hr₂_pos.ne']; ring

/-- On any Hausdorff topological probability space whose support is uncountable or has at least two
points, `f ↦ gibbsPartition μ f` is not injective on `Lp ℝ p μ` for every `p : ℝ≥0∞`. -/
theorem not_injective_gibbsPartition_lp {Θ : Type*} [TopologicalSpace Θ] [T2Space Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ]
    (p : ℝ≥0∞) (hsupp : ¬ μ.support.Countable ∨ 2 ≤ ENat.card μ.support) :
    ¬ Function.Injective (fun f : Lp ℝ p μ ↦ gibbsPartition μ f) := by
  intro hinj
  obtain ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, hne, hZ⟩ := exists_memLp_ne_ae_gibbsPartition_eq μ p hsupp
  have hf : ∀ {Φ : Θ → ℝ} (hΦ : MemLp Φ p μ), gibbsPartition μ (hΦ.toLp Φ) = gibbsPartition μ Φ :=
    fun hΦ ↦ by
      rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
      exact integral_congr_ae (hΦ.coeFn_toLp.mono fun θ hθ ↦ by simp [hθ])
  have heq_lp : hΦ₁.toLp Φ₁ = hΦ₂.toLp Φ₂ := hinj ((hf hΦ₁).trans (hZ.trans (hf hΦ₂).symm))
  exact hne (hΦ₁.coeFn_toLp.symm.trans (EventuallyEq.trans (by rw [heq_lp]) hΦ₂.coeFn_toLp))

/-- Translation of the misfit by an additive constant `c : ℝ` scales the Gibbs partition function
by `Real.exp (-c)`. -/
theorem gibbsPartition_add_const {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ) (Φ : Θ → ℝ)
    (c : ℝ) :
    gibbsPartition μ (fun θ ↦ Φ θ + c) = Real.exp (-c) * gibbsPartition μ Φ := by
  rw [gibbsPartition_def, weightedGibbsPartition_add_const, ← gibbsPartition_def]

/-- Two misfits with positive partition functions induce `μ`-a.e. equal log-densities if and
only if their difference is `μ`-a.e. constant, which in turn holds if and only if their difference
equals `Real.log (gibbsPartition μ Φ₂) - Real.log (gibbsPartition μ Φ₁)` `μ`-almost everywhere. -/
theorem log_gibbsDensity_eq_log_gibbsDensity_ae_iff {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {Φ₁ Φ₂ : Θ → ℝ} (hZ₁ : 0 < gibbsPartition μ Φ₁)
    (hZ₂ : 0 < gibbsPartition μ Φ₂) :
    ((fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ)) =ᵐ[μ]
        (fun θ ↦ Real.log (gibbsDensity μ Φ₂ θ)) ↔
      ∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c) ∧
    ((∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c) ↔
      (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ]
        fun _ ↦ Real.log (gibbsPartition μ Φ₂) - Real.log (gibbsPartition μ Φ₁)) := by
  have hlog_iff :
      (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ)) =ᵐ[μ]
          (fun θ ↦ Real.log (gibbsDensity μ Φ₂ θ)) ↔
        (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ]
          fun _ ↦ Real.log (gibbsPartition μ Φ₂) - Real.log (gibbsPartition μ Φ₁) := by
    constructor <;> intro h <;> filter_upwards [h] with θ hθ
    · have h1 := log_gibbsDensity_eq hZ₁ θ; have h2 := log_gibbsDensity_eq hZ₂ θ
      change Real.log (gibbsDensity μ Φ₁ θ) = Real.log (gibbsDensity μ Φ₂ θ) at hθ
      change Φ₁ θ - Φ₂ θ = _; linarith
    · have h1 := log_gibbsDensity_eq hZ₁ θ; have h2 := log_gibbsDensity_eq hZ₂ θ
      change Φ₁ θ - Φ₂ θ = Real.log (gibbsPartition μ Φ₂) - Real.log (gibbsPartition μ Φ₁) at hθ
      change Real.log (gibbsDensity μ Φ₁ θ) = Real.log (gibbsDensity μ Φ₂ θ); linarith
  have hconst_iff :
      (∃ c : ℝ, (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ] fun _ ↦ c) ↔
        (fun θ ↦ Φ₁ θ - Φ₂ θ) =ᵐ[μ]
          fun _ ↦ Real.log (gibbsPartition μ Φ₂) - Real.log (gibbsPartition μ Φ₁) := by
    refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
    rintro ⟨c, hc⟩
    have hZ_eq : gibbsPartition μ Φ₁ = Real.exp (-c) * gibbsPartition μ Φ₂ := by
      rw [gibbsPartition_eq_integral,
        integral_congr_ae ((hc.mono fun θ hθ ↦ by linarith : Φ₁ =ᵐ[μ] fun θ ↦ Φ₂ θ + c).mono
          fun θ hθ ↦ by rw [show Φ₁ θ = Φ₂ θ + c from hθ]),
        ← gibbsPartition_eq_integral, gibbsPartition_add_const]
    have hlogZ : Real.log (gibbsPartition μ Φ₁) = -c + Real.log (gibbsPartition μ Φ₂) := by
      rw [hZ_eq, Real.log_mul (Real.exp_ne_zero _) hZ₂.ne', Real.log_exp]
    exact (show c = Real.log (gibbsPartition μ Φ₂) - Real.log (gibbsPartition μ Φ₁) by
      linarith) ▸ hc
  exact ⟨hlog_iff.trans hconst_iff.symm, hconst_iff⟩

/-- Constant shifts `Φ₂ = Φ₁ + c` (`c ≠ 0`) yield strictly positive `L^∞(μ)` difference
between misfits while leaving `log ∘ gibbsDensity` identical. -/
theorem lpNorm_top_sub_const_pos_and_log_gibbsDensity_eq_zero {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {Φ₁ : Θ → ℝ} (hZ₁ : 0 < gibbsPartition μ Φ₁)
    {c : ℝ} (hc : c ≠ 0) :
    0 < lpNorm (fun θ ↦ Φ₁ θ - (Φ₁ θ + c)) ∞ μ ∧
      lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (fun θ ↦ Φ₁ θ + c) θ)) ∞ μ = 0 := by
  have hZ₂ : 0 < gibbsPartition μ (fun θ ↦ Φ₁ θ + c) := by
    rw [gibbsPartition_add_const]; exact mul_pos (Real.exp_pos _) hZ₁
  have hlhs : lpNorm (fun θ ↦ Φ₁ θ - (Φ₁ θ + c)) ∞ μ = |c| := by
    rw [show (fun θ ↦ Φ₁ θ - (Φ₁ θ + c)) = fun _ ↦ -c from funext fun _ ↦ by ring,
      lpNorm_const ENNReal.top_ne_zero (NeZero.ne μ)]
    simp [Real.norm_eq_abs]
  have hrhs_ae : (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
      Real.log (gibbsDensity μ (fun θ ↦ Φ₁ θ + c) θ)) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
    ae_of_all _ fun θ ↦ by
      change Real.log (gibbsDensity μ Φ₁ θ) - Real.log (gibbsDensity μ (fun θ ↦ Φ₁ θ + c) θ) = 0
      rw [log_gibbsDensity_eq hZ₁, log_gibbsDensity_eq hZ₂, gibbsPartition_add_const,
        Real.log_mul (Real.exp_ne_zero _) hZ₁.ne', Real.log_exp]; ring
  have hrhs : lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
      Real.log (gibbsDensity μ (fun θ ↦ Φ₁ θ + c) θ)) ∞ μ = 0 := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hrhs_ae, show (fun _ : Θ ↦ (0 : ℝ)) = 0 from rfl,
      eLpNorm_zero, ENNReal.toReal_zero]
  exact ⟨hlhs ▸ abs_pos.mpr hc, hrhs⟩

/-- No uniform `L^∞(μ)` Lipschitz invertibility constant `C > 0` holds for
`Φ ↦ log ∘ gibbsDensity μ Φ` on the `L^∞(μ)` ball of radius `M > 0`. -/
theorem not_exists_lip_bound_log_gibbsDensity {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] {M : ℝ} (hM : 0 < M) :
    ¬ ∃ C > 0, ∀ Φ₁ Φ₂ : Θ → ℝ, MemLp Φ₁ ∞ μ → MemLp Φ₂ ∞ μ →
      lpNorm Φ₁ ∞ μ ≤ M → lpNorm Φ₂ ∞ μ ≤ M →
      0 < gibbsPartition μ Φ₁ → 0 < gibbsPartition μ Φ₂ →
      lpNorm (fun θ ↦ Φ₁ θ - Φ₂ θ) ∞ μ ≤
        C * lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
          Real.log (gibbsDensity μ Φ₂ θ)) ∞ μ := by
  rintro ⟨C, _, hC⟩
  have h1_norm : lpNorm (fun _ : Θ ↦ (0 : ℝ)) ∞ μ ≤ M := by rw [lpNorm_fun_zero]; exact hM.le
  have h2_norm : lpNorm (fun _ : Θ ↦ M) ∞ μ ≤ M := by
    rw [lpNorm_const ENNReal.top_ne_zero (NeZero.ne μ)]
    simp [Real.norm_eq_abs, abs_of_pos hM]
  have hZ₁ : 0 < gibbsPartition μ (fun _ ↦ 0) := by rw [gibbsPartition_eq_integral]; simp
  have hZ₂ : 0 < gibbsPartition μ (fun _ ↦ M) := by
    rw [gibbsPartition_eq_integral]; simp [Real.exp_pos]
  have hbound := hC (fun _ ↦ 0) (fun _ ↦ M) (memLp_const 0) (memLp_const M)
    h1_norm h2_norm hZ₁ hZ₂
  have h1 : lpNorm (fun _ : Θ ↦ (0 : ℝ) - M) ∞ μ = M := by
    rw [show (fun _ : Θ ↦ (0 : ℝ) - M) = fun _ ↦ -M from funext fun _ ↦ zero_sub M,
      lpNorm_const ENNReal.top_ne_zero (NeZero.ne μ)]
    simp [Real.norm_eq_abs, abs_of_pos hM]
  have h2 : lpNorm (fun θ : Θ ↦ Real.log (gibbsDensity μ (fun _ ↦ 0) θ) -
      Real.log (gibbsDensity μ (fun _ ↦ M) θ)) ∞ μ = 0 := by
    simpa [zero_add] using
      (lpNorm_top_sub_const_pos_and_log_gibbsDensity_eq_zero hZ₁ hM.ne').2
  rw [h1, h2, mul_zero] at hbound
  linarith

/-- For an increasing exhaustion `(S n)` of positive `μ`-measure sets, `Φ n = Φ₁ + M * 1_{S n}`
has `‖Φ n - Φ₁‖_{L^∞(μ)} = M` and `‖Φ n - Φ₁‖_{L^p(μ)} = M * μ(S n)^{1/p} ≥ M * μ(S 0)^{1/p}`,
while `gibbsPartition μ (Φ n) → exp(-M) * gibbsPartition μ Φ₁`,
`-log (gibbsPartition μ Φ₁) + log (gibbsPartition μ (Φ n)) → -M`, and for every `1 ≤ p < ∞`,
`‖log (gibbsDensity μ Φ₁) - log (gibbsDensity μ (Φ n))‖_{L^p(μ)} → 0`, so no finite constant
`C > 0` bounds `‖Φ n - Φ₁‖_{L^p(μ)}` by `C * ‖log ℓ₁ - log ℓₙ‖_{L^p(μ)}`. -/
theorem example_misfit_to_log_likelihood_not_locally_invertible {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {Φ₁ : Θ → ℝ} (hΦ₁_nn : 0 ≤ᵐ[μ] Φ₁)
    (hΦ₁_prob : IsProbabilityMeasure (gibbsPosterior μ Φ₁)) {M : ℝ} (hM : 0 < M)
    {S : ℕ → Set Θ} (hS_meas : ∀ n, MeasurableSet (S n)) (hS_mono : Monotone S)
    (hS_pos : ∀ n, 0 < μ (S n)) (hS_union : ⋃ n, S n = univ) :
    let Φ : ℕ → Θ → ℝ := fun n θ ↦ Φ₁ θ + M * (S n).indicator (fun _ ↦ (1 : ℝ)) θ
    (∀ n, 0 ≤ᵐ[μ] Φ n) ∧
      (∀ n, IsProbabilityMeasure (gibbsPosterior μ (Φ n))) ∧
      (∀ n, lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) ∞ μ = M) ∧
      (∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ n,
        lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) p μ = M * μ.real (S n) ^ (1 / p.toReal) ∧
          M * μ.real (S 0) ^ (1 / p.toReal) ≤ lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) p μ) ∧
      Tendsto (fun n ↦ gibbsPartition μ (Φ n)) atTop
        (𝓝 (Real.exp (-M) * gibbsPartition μ Φ₁)) ∧
      Tendsto (fun n ↦ -Real.log (gibbsPartition μ Φ₁) + Real.log (gibbsPartition μ (Φ n)))
        atTop (𝓝 (-M)) ∧
      (∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
        Tendsto (fun n ↦ lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
          Real.log (gibbsDensity μ (Φ n) θ)) p μ) atTop (𝓝 0)) ∧
      (∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ C > 0, ∃ n,
        C * lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
          Real.log (gibbsDensity μ (Φ n) θ)) p μ < lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) p μ) := by
  intro Φ
  have hΦ₁_meas := aemeasurable_of_isProbabilityMeasure_gibbsPosterior hΦ₁_prob
  have hL₁ := integrable_exp_neg_of_isProbabilityMeasure hΦ₁_prob
  have hZ₁ := gibbsPartition_pos_of_isProbabilityMeasure hΦ₁_prob
  have hdiff_eq : ∀ n, (fun θ ↦ Φ n θ - Φ₁ θ) = (S n).indicator (fun _ ↦ M) := fun n ↦ by
    ext θ; by_cases hθ : θ ∈ S n <;> simp [Φ, hθ]
  have hnn : ∀ n, 0 ≤ᵐ[μ] Φ n := fun n ↦ hΦ₁_nn.mono fun θ hθ ↦ by
    have hθ0 : 0 ≤ Φ₁ θ := hθ
    have hi : 0 ≤ (S n).indicator (fun _ ↦ (1 : ℝ)) θ :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ
    change 0 ≤ Φ₁ θ + M * (S n).indicator (fun _ ↦ (1 : ℝ)) θ
    linarith [mul_nonneg hM.le hi]
  have hdom : ∀ n θ, ‖Real.exp (-Φ n θ)‖ ≤ Real.exp (-Φ₁ θ) := fun n θ ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hi : 0 ≤ M * (S n).indicator (fun _ ↦ (1 : ℝ)) θ :=
      mul_nonneg hM.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) θ)
    exact Real.exp_le_exp.mpr
      (by change -(Φ₁ θ + M * (S n).indicator (fun _ ↦ (1 : ℝ)) θ) ≤ _; linarith)
  have hL_int : ∀ n, Integrable (fun θ ↦ Real.exp (-Φ n θ)) μ := fun n ↦
    hL₁.mono' (Real.measurable_exp.comp_aemeasurable ((hΦ₁_meas.add
      (measurable_const.mul (measurable_const.indicator (hS_meas n))).aemeasurable).neg)
      ).aestronglyMeasurable (ae_of_all _ (hdom n))
  have hprob : ∀ n, IsProbabilityMeasure (gibbsPosterior μ (Φ n)) :=
    fun n ↦ isProbabilityMeasure_gibbsPosterior (hL_int n)
  have hnorm_top : ∀ n, lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) ∞ μ = M := fun n ↦ by
    rw [hdiff_eq n, ← toReal_eLpNorm,
      eLpNorm_indicator_const' (hS_meas n).nullMeasurableSet (hS_pos n).ne' ENNReal.top_ne_zero,
      ENNReal.toReal_top, _root_.div_zero, ENNReal.rpow_zero, mul_one, toReal_eNorm,
      Real.norm_of_nonneg hM.le]
  have hnorm_p : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ n,
      lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) p μ = M * μ.real (S n) ^ (1 / p.toReal) ∧
        M * μ.real (S 0) ^ (1 / p.toReal) ≤ lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) p μ := by
    intro p hp1 hp_top n
    have hval : lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) p μ = M * μ.real (S n) ^ (1 / p.toReal) := by
      rw [hdiff_eq n, ← toReal_eLpNorm, eLpNorm_indicator_const (hS_meas n).nullMeasurableSet
          (zero_lt_one.trans_le hp1).ne' hp_top, ENNReal.toReal_mul, toReal_eNorm,
        Real.norm_of_nonneg hM.le, ← ENNReal.toReal_rpow, measureReal_def]
    exact ⟨hval, hval ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg
      (measureReal_mono (hS_mono (Nat.zero_le n))) (by positivity)) hM.le⟩
  have hZ_tend : Tendsto (fun n ↦ gibbsPartition μ (Φ n)) atTop
      (𝓝 (Real.exp (-M) * gibbsPartition μ Φ₁)) := by
    rw [show Real.exp (-M) * gibbsPartition μ Φ₁ = ∫ θ, Real.exp (-M) * Real.exp (-Φ₁ θ) ∂μ by
      rw [gibbsPartition_eq_integral, integral_const_mul]]
    simp_rw [gibbsPartition_eq_integral]
    refine tendsto_integral_of_dominated_convergence (fun θ ↦ Real.exp (-Φ₁ θ))
      (fun n ↦ (hL_int n).aestronglyMeasurable) hL₁
      (fun n ↦ ae_of_all _ (hdom n)) (ae_of_all _ fun θ ↦ ?_)
    obtain ⟨N, hN⟩ := mem_iUnion.mp (by rw [hS_union]; trivial : θ ∈ ⋃ n, S n)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    change Real.exp (-(Φ₁ θ + M * (S n).indicator (fun _ ↦ (1 : ℝ)) θ)) = _
    rw [Set.indicator_of_mem (hS_mono hn hN), mul_one, neg_add, Real.exp_add, mul_comm]
  have hlogZ_tend : Tendsto
      (fun n ↦ -Real.log (gibbsPartition μ Φ₁) + Real.log (gibbsPartition μ (Φ n)))
      atTop (𝓝 (-M)) := by
    have h1 := ((Real.continuousAt_log
      (mul_ne_zero (Real.exp_ne_zero _) hZ₁.ne')).tendsto.comp hZ_tend).const_add
        (-Real.log (gibbsPartition μ Φ₁))
    rw [Real.log_mul (Real.exp_ne_zero _) hZ₁.ne', Real.log_exp] at h1
    simpa [Function.comp_def, neg_add_cancel_comm] using h1
  have hlog_lp_tend : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
      Tendsto (fun n ↦ lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) p μ) atTop (𝓝 0) := by
    intro p hp1 hp_top
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let g : ℕ → Θ → ℝ := fun n ↦ (S n)ᶜ.indicator (fun _ ↦ -M)
    let c : ℕ → ℝ :=
      fun n ↦ M + (-Real.log (gibbsPartition μ Φ₁) + Real.log (gibbsPartition μ (Φ n)))
    have hdecomp : ∀ n, (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) = fun θ ↦ g n θ + c n := fun n ↦ by
      ext θ
      have hZn := gibbsPartition_pos_of_isProbabilityMeasure (hprob n)
      rw [log_gibbsDensity_eq hZ₁, log_gibbsDensity_eq hZn]
      by_cases hθ : θ ∈ S n <;> simp [Φ, g, c, hθ] <;> ring
    have hμc_tend : Tendsto (fun n ↦ μ (S n)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (fun n ↦ (hS_meas n).compl.nullMeasurableSet)
        (fun _ _ h ↦ Set.compl_subset_compl.mpr (hS_mono h)) ⟨0, measure_ne_top μ _⟩
      rwa [← Set.compl_iUnion, hS_union, Set.compl_univ, measure_empty] at h
    have hr_tend : Tendsto (fun n ↦ μ.real (S n)ᶜ) atTop (𝓝 0) := by
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hμc_tend
    have hg_tend : Tendsto (fun n ↦ lpNorm (g n) p μ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ (μ.real (S n)ᶜ) ^ (1 / p.toReal)) atTop
          (𝓝 ((0 : ℝ) ^ (1 / p.toReal))) := Tendsto.rpow_const hr_tend (Or.inr (by positivity))
      rw [Real.zero_rpow (by positivity)] at h1
      have h2 : Tendsto (fun n ↦ M * (μ.real (S n)ᶜ) ^ (1 / p.toReal)) atTop (𝓝 0) := by
        simpa using h1.const_mul M
      refine h2.congr fun n ↦ ?_
      rw [← toReal_eLpNorm, eLpNorm_indicator_const (hS_meas n).compl.nullMeasurableSet hp0 hp_top,
        ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonpos (by linarith), neg_neg,
        ← ENNReal.toReal_rpow, measureReal_def]
    have hc_tend : Tendsto (fun n ↦ lpNorm (fun _ : Θ ↦ c n) p μ) atTop (𝓝 0) := by
      have hc0 : Tendsto (fun n ↦ |c n|) atTop (𝓝 0) := by
        simpa [c] using (hlogZ_tend.const_add M).abs
      refine hc0.congr fun n ↦ ?_
      rw [lpNorm_const hp0 (NeZero.ne μ) (c n), probReal_univ, Real.one_rpow, mul_one,
        Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ lpNorm_nonneg)
      (Eventually.of_forall fun n ↦ ?_) (by simpa using hg_tend.add hc_tend)
    rw [hdecomp n]
    exact lpNorm_add_le (memLp_indicator_const p (hS_meas n).compl.nullMeasurableSet (-M)
      (Or.inr (measure_ne_top μ _))) hp1
  have hno_lip : ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ C > 0, ∃ n,
      C * lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) p μ < lpNorm (fun θ ↦ Φ n θ - Φ₁ θ) p μ := by
    intro p hp1 hp_top C hC
    have hL_pos : 0 < M * μ.real (S 0) ^ (1 / p.toReal) := mul_pos hM
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos (hS_pos 0).ne' (measure_ne_top μ (S 0))) _)
    have hC_tend : Tendsto (fun n ↦ C * lpNorm (fun θ ↦ Real.log (gibbsDensity μ Φ₁ θ) -
        Real.log (gibbsDensity μ (Φ n) θ)) p μ) atTop (𝓝 0) := by
      simpa using (hlog_lp_tend hp1 hp_top).const_mul C
    obtain ⟨n, hn⟩ := (hC_tend.eventually (gt_mem_nhds hL_pos)).exists
    exact ⟨n, hn.trans_le (hnorm_p hp1 hp_top n).2⟩
  exact ⟨hnn, hprob, hnorm_top, hnorm_p, hZ_tend, hlogZ_tend, hlog_lp_tend, hno_lip⟩

end MisfitNoninjectivity

/-! ### Noninjectivity of prior-based maps on dominated families -/

section PriorNoninjectivity

/-- The set `domMeasures ν` of probability measures on `Θ` absolutely continuous with respect to
`ν`. -/
def domMeasures {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) : Set (Measure Θ) :=
  {μ | IsProbabilityMeasure μ ∧ μ ≪ ν}

/-- Unfolding equation for `domMeasures`. -/
theorem domMeasures_def {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) :
    domMeasures ν = {μ | IsProbabilityMeasure μ ∧ μ ≪ ν} := by rfl

/-- Membership characterization for `domMeasures`. -/
@[simp, grind =]
theorem mem_domMeasures {Θ : Type*} [MeasurableSpace Θ] {ν μ : Measure Θ} :
    μ ∈ domMeasures ν ↔ IsProbabilityMeasure μ ∧ μ ≪ ν := by exact Iff.rfl

/-- If `Φ ∈ L^∞(ν)`, then `0 < gibbsPartition μ Φ` for every `μ ∈ domMeasures ν`, establishing
non-vacuity of the positive-evidence assumption across `domMeasures ν`. -/
theorem gibbsPartition_pos_of_memLp_top {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {Φ : Θ → ℝ} (hΦ : MemLp Φ ∞ ν) {μ : Measure Θ} (hμ : μ ∈ domMeasures ν) :
    0 < gibbsPartition μ Φ := by
  obtain ⟨_, hμν⟩ := mem_domMeasures.mp hμ
  have hbdd_μ : ∀ᵐ θ ∂μ, |Φ θ| ≤ lpNorm Φ ∞ ν := hμν.ae_le
    ((ae_le_lpNorm_exponent_top hΦ).mono fun θ hθ ↦ by simpa [Real.norm_eq_abs] using hθ)
  have hΦ_μ : MemLp Φ ∞ μ := memLp_top_of_bound (hΦ.aestronglyMeasurable.mono_ac hμν)
    (lpNorm Φ ∞ ν) (hbdd_μ.mono fun θ hθ ↦ by simpa [Real.norm_eq_abs] using hθ)
  refine gibbsPartition_pos ((integrable_const (Real.exp (lpNorm Φ ∞ ν))).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable hΦ_μ.aestronglyMeasurable.neg) ?_)
  filter_upwards [hbdd_μ] with θ hθ
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hθ).1])

private lemma exists_three_disjoint_finite_pos_sets {Θ : Type*} [TopologicalSpace Θ] [T2Space Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (ν : Measure Θ) [SigmaFinite ν]
    (hsupp : ¬ ν.support.Countable ∨ 3 ≤ ENat.card ν.support) :
    ∃ E₁ E₂ E₃ : Set Θ, MeasurableSet E₁ ∧ MeasurableSet E₂ ∧ MeasurableSet E₃ ∧
      Disjoint E₁ E₂ ∧ Disjoint E₁ E₃ ∧ Disjoint E₂ E₃ ∧
      0 < ν E₁ ∧ ν E₁ < ⊤ ∧ 0 < ν E₂ ∧ ν E₂ < ⊤ ∧ 0 < ν E₃ ∧ ν E₃ < ⊤ := by
  have h3 : 3 ≤ ENat.card ν.support := hsupp.elim
    (fun hnc ↦ by
      have : Infinite ν.support := Set.Infinite.to_subtype fun hfin ↦ hnc hfin.countable
      rw [ENat.card_eq_top_of_infinite]; exact le_top) id
  have : Nontrivial ν.support :=
    (ENat.one_lt_card_iff_nontrivial ν.support).mp (lt_of_lt_of_le (by norm_num) h3)
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, h12⟩ := exists_pair_ne ν.support
  obtain ⟨⟨x₃, hx₃⟩, h31, h32⟩ := ENat.exists_ne_ne_of_three_le h3 ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  obtain ⟨U₁₂, U₂₁, o₁₂, o₂₁, m₁₂, m₂₁, d₁₂⟩ :=
    t2_separation (fun h ↦ h12 (Subtype.ext h) : x₁ ≠ x₂)
  obtain ⟨U₁₃, U₃₁, o₁₃, o₃₁, m₁₃, m₃₁, d₁₃⟩ :=
    t2_separation (fun h ↦ h31 (Subtype.ext h.symm) : x₁ ≠ x₃)
  obtain ⟨U₂₃, U₃₂, o₂₃, o₃₂, m₂₃, m₃₂, d₂₃⟩ :=
    t2_separation (fun h ↦ h32 (Subtype.ext h.symm) : x₂ ≠ x₃)
  have find_fin (x : Θ) (hx : x ∈ ν.support) (U : Set Θ) (hUo : IsOpen U) (hxU : x ∈ U) :
      ∃ E ⊆ U, MeasurableSet E ∧ 0 < ν E ∧ ν E < ⊤ := by
    have hUp : 0 < ν U := (Measure.mem_support_iff_forall x).mp hx U (hUo.mem_nhds hxU)
    have hnot : ¬ ∀ n, ν (U ∩ spanningSets ν n) = 0 := fun hall ↦ hUp.ne' <| by
      rw [show U = ⋃ n, U ∩ spanningSets ν n by
        rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]]
      exact measure_iUnion_null hall
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    exact ⟨U ∩ spanningSets ν n, Set.inter_subset_left,
      hUo.measurableSet.inter (measurableSet_spanningSets ν n), pos_iff_ne_zero.mpr hn,
      (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)⟩
  obtain ⟨E₁, hE₁U, hE₁m, hE₁p, hE₁t⟩ := find_fin x₁ hx₁ _ (o₁₂.inter o₁₃) ⟨m₁₂, m₁₃⟩
  obtain ⟨E₂, hE₂U, hE₂m, hE₂p, hE₂t⟩ := find_fin x₂ hx₂ _ (o₂₁.inter o₂₃) ⟨m₂₁, m₂₃⟩
  obtain ⟨E₃, hE₃U, hE₃m, hE₃p, hE₃t⟩ := find_fin x₃ hx₃ _ (o₃₁.inter o₃₂) ⟨m₃₁, m₃₂⟩
  exact ⟨E₁, E₂, E₃, hE₁m, hE₂m, hE₃m,
    d₁₂.mono (hE₁U.trans Set.inter_subset_left) (hE₂U.trans Set.inter_subset_left),
    d₁₃.mono (hE₁U.trans Set.inter_subset_right) (hE₃U.trans Set.inter_subset_left),
    d₂₃.mono (hE₂U.trans Set.inter_subset_right) (hE₃U.trans Set.inter_subset_right),
    hE₁p, hE₁t, hE₂p, hE₂t, hE₃p, hE₃t⟩

private lemma exists_ne_convex_comb_gibbsPartition_eq {Θ : Type*} [MeasurableSpace Θ]
    {ν ρ₁ ρ₂ ρ₃ : Measure Θ} {Φ : Θ → ℝ} {E₁ : Set Θ}
    (hρ₁ : ρ₁ ∈ domMeasures ν) (hρ₂ : ρ₂ ∈ domMeasures ν) (hρ₃ : ρ₃ ∈ domMeasures ν)
    (hρ₁_E₁ : ρ₁ E₁ = 1) (hρ₂_E₁ : ρ₂ E₁ = 0) (hρ₃_E₁ : ρ₃ E₁ = 0)
    (hL₂ : Integrable (fun θ ↦ Real.exp (-Φ θ)) ρ₂)
    (hL₃ : Integrable (fun θ ↦ Real.exp (-Φ θ)) ρ₃)
    (hlo : gibbsPartition ρ₂ Φ ≤ gibbsPartition ρ₁ Φ)
    (hhi : gibbsPartition ρ₁ Φ ≤ gibbsPartition ρ₃ Φ) :
    ∃ μ₁ ∈ domMeasures ν, ∃ μ₂ ∈ domMeasures ν, μ₁ ≠ μ₂ ∧
      gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ := by
  by_cases heq : gibbsPartition ρ₂ Φ = gibbsPartition ρ₃ Φ
  · exact ⟨ρ₁, hρ₁, ρ₂, hρ₂, fun h ↦ one_ne_zero (by rw [← hρ₁_E₁, h, hρ₂_E₁]), by linarith⟩
  · have hden_pos : 0 < gibbsPartition ρ₃ Φ - gibbsPartition ρ₂ Φ :=
      sub_pos.mpr (lt_of_le_of_ne (hlo.trans hhi) heq)
    set t : ℝ := (gibbsPartition ρ₃ Φ - gibbsPartition ρ₁ Φ) /
      (gibbsPartition ρ₃ Φ - gibbsPartition ρ₂ Φ)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hhi) hden_pos.le
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
    let μ₂ : Measure Θ := ENNReal.ofReal t • ρ₂ + ENNReal.ofReal (1 - t) • ρ₃
    have hμ₂_prob : IsProbabilityMeasure μ₂ := ⟨by
      have := hρ₂.1; have := hρ₃.1
      simp only [μ₂, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add ht0 (sub_nonneg.mpr ht1), add_sub_cancel, ENNReal.ofReal_one]⟩
    refine ⟨ρ₁, hρ₁, μ₂, mem_domMeasures.mpr ⟨hμ₂_prob, (hρ₂.2.smul_left _).add_left
      (hρ₃.2.smul_left _)⟩, ?_, ?_⟩
    · exact fun h ↦ one_ne_zero (by rw [← hρ₁_E₁, h]; simp [μ₂, hρ₂_E₁, hρ₃_E₁])
    · symm
      rw [gibbsPartition_eq_integral, integral_add_measure (hL₂.smul_measure ENNReal.ofReal_ne_top)
          (hL₃.smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht0,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), smul_eq_mul, smul_eq_mul,
        ← gibbsPartition_eq_integral, ← gibbsPartition_eq_integral]
      dsimp [t]; field_simp [hden_pos.ne']; ring

/-- On any `σ`-finite Hausdorff topological measure space whose support is uncountable or has at
least three points, the prior-to-evidence map `μ ↦ gibbsPartition μ Φ` is not injective on
`domMeasures ν`. -/
theorem exists_ne_mem_domMeasures_gibbsPartition_eq {Θ : Type*} [TopologicalSpace Θ] [T2Space Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] (ν : Measure Θ) [SigmaFinite ν] (Φ : Θ → ℝ)
    (hZ : ∀ μ ∈ domMeasures ν, 0 < gibbsPartition μ Φ)
    (hsupp : ¬ ν.support.Countable ∨ 3 ≤ ENat.card ν.support) :
    ∃ μ₁ ∈ domMeasures ν, ∃ μ₂ ∈ domMeasures ν, μ₁ ≠ μ₂ ∧
      gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ := by
  obtain ⟨E₁, E₂, E₃, m₁, m₂, m₃, d₁₂, d₁₃, d₂₃, p₁, t₁, p₂, t₂, p₃, t₃⟩ :=
    exists_three_disjoint_finite_pos_sets ν hsupp
  let mkP (E : Set Θ) : Measure Θ := (ν E)⁻¹ • ν.restrict E
  have mk_mem : ∀ E, MeasurableSet E → 0 < ν E → ν E < ⊤ → mkP E ∈ domMeasures ν :=
    fun E _ hEp hEt ↦ mem_domMeasures.mpr ⟨⟨by
      simp only [mkP, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter]
      exact ENNReal.inv_mul_cancel hEp.ne' hEt.ne⟩,
      ((Measure.AbsolutelyContinuous.rfl (μ := ν.restrict E)).smul_left _).trans
        Measure.restrict_le_self.absolutelyContinuous⟩
  have mk_self : ∀ E, MeasurableSet E → 0 < ν E → ν E < ⊤ → mkP E E = 1 := fun E hEm hEp hEt ↦ by
    simp only [mkP, smul_apply, smul_eq_mul, Measure.restrict_apply hEm, Set.inter_self]
    exact ENNReal.inv_mul_cancel hEp.ne' hEt.ne
  have mk_disj : ∀ E F, MeasurableSet F → Disjoint E F → mkP E F = 0 := fun E F hFm hEF ↦ by
    simp [mkP, Measure.restrict_apply hFm, hEF.symm.inter_eq]
  have hmem₁ := mk_mem E₁ m₁ p₁ t₁; have hmem₂ := mk_mem E₂ m₂ p₂ t₂
  have hmem₃ := mk_mem E₃ m₃ p₃ t₃
  have hL : ∀ μ ∈ domMeasures ν, Integrable (fun θ ↦ Real.exp (-Φ θ)) μ := fun μ hμ ↦ by
    have hZp := hZ μ hμ
    by_contra hnot
    rw [gibbsPartition_eq_integral, integral_undef hnot] at hZp; exact lt_irrefl 0 hZp
  have hL₁ := hL _ hmem₁; have hL₂ := hL _ hmem₂; have hL₃ := hL _ hmem₃
  set z₁ := gibbsPartition (mkP E₁) Φ; set z₂ := gibbsPartition (mkP E₂) Φ
  set z₃ := gibbsPartition (mkP E₃) Φ
  rcases le_total z₁ z₂ with h12 | h21
  · rcases le_total z₂ z₃ with h23 | h32
    · exact exists_ne_convex_comb_gibbsPartition_eq hmem₂ hmem₁ hmem₃
        (mk_self E₂ m₂ p₂ t₂) (mk_disj E₁ E₂ m₂ d₁₂) (mk_disj E₃ E₂ m₂ d₂₃.symm) hL₁ hL₃ h12 h23
    · rcases le_total z₁ z₃ with h13 | h31
      · exact exists_ne_convex_comb_gibbsPartition_eq hmem₃ hmem₁ hmem₂
          (mk_self E₃ m₃ p₃ t₃) (mk_disj E₁ E₃ m₃ d₁₃) (mk_disj E₂ E₃ m₃ d₂₃) hL₁ hL₂ h13 h32
      · exact exists_ne_convex_comb_gibbsPartition_eq hmem₁ hmem₃ hmem₂ (mk_self E₁ m₁ p₁ t₁)
          (mk_disj E₃ E₁ m₁ d₁₃.symm) (mk_disj E₂ E₁ m₁ d₁₂.symm) hL₃ hL₂ h31 h12
  · rcases le_total z₁ z₃ with h13 | h31
    · exact exists_ne_convex_comb_gibbsPartition_eq hmem₁ hmem₂ hmem₃ (mk_self E₁ m₁ p₁ t₁)
        (mk_disj E₂ E₁ m₁ d₁₂.symm) (mk_disj E₃ E₁ m₁ d₁₃.symm) hL₂ hL₃ h21 h13
    · rcases le_total z₂ z₃ with h23 | h32
      · exact exists_ne_convex_comb_gibbsPartition_eq hmem₃ hmem₂ hmem₁
          (mk_self E₃ m₃ p₃ t₃) (mk_disj E₂ E₃ m₃ d₂₃) (mk_disj E₁ E₃ m₃ d₁₃) hL₂ hL₁ h23 h31
      · exact exists_ne_convex_comb_gibbsPartition_eq hmem₂ hmem₃ hmem₁
          (mk_self E₂ m₂ p₂ t₂) (mk_disj E₃ E₂ m₂ d₂₃.symm) (mk_disj E₁ E₂ m₂ d₁₂) hL₃ hL₁ h32 h21

private lemma weightedGibbsPartition_pos_of_isProbabilityMeasure {Θ : Type*} [MeasurableSpace Θ]
    {μ : Measure Θ} {A Φ : Θ → ℝ} (hA : 0 ≤ᵐ[μ] A)
    (hprob : IsProbabilityMeasure (weightedGibbsPosterior μ A Φ)) :
    0 < weightedGibbsPartition μ A Φ := by
  have hnn : 0 ≤ weightedGibbsPartition μ A Φ := by
    rw [weightedGibbsPartition_def]
    exact integral_nonneg_of_ae (hA.mono fun θ hθ ↦ by
      rw [weightedGibbsLikelihood_apply]; exact mul_nonneg hθ (Real.exp_nonneg _))
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have huniv := hprob.measure_univ
  rw [weightedGibbsPosterior_apply μ A Φ MeasurableSet.univ] at huniv
  simp only [weightedGibbsDensity_apply, ← h0, inv_zero, zero_mul, ENNReal.ofReal_zero,
    lintegral_zero] at huniv
  exact zero_ne_one huniv

private lemma toReal_rnDeriv_weightedGibbsPosterior_of_ac {Θ : Type*} [MeasurableSpace Θ]
    {μ ν : Measure Θ} [IsFiniteMeasure μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    {A Φ : Θ → ℝ} (hA : 0 ≤ᵐ[μ] A)
    (hprob : IsProbabilityMeasure (weightedGibbsPosterior μ A Φ)) :
    (fun θ ↦ ((weightedGibbsPosterior μ A Φ).rnDeriv ν θ).toReal) =ᵐ[ν]
      fun θ ↦ weightedGibbsDensity μ A Φ θ * (μ.rnDeriv ν θ).toReal := by
  let _ := hprob
  have hZ := weightedGibbsPartition_pos_of_isProbabilityMeasure hA hprob
  have hL : Integrable (weightedGibbsLikelihood A Φ) μ := by
    by_contra hnot
    rw [weightedGibbsPartition_def, integral_undef hnot] at hZ; exact lt_irrefl 0 hZ
  have hd_int : Integrable (weightedGibbsDensity μ A Φ) μ := by
    rw [show weightedGibbsDensity μ A Φ = fun θ ↦ (weightedGibbsPartition μ A Φ)⁻¹ *
      weightedGibbsLikelihood A Φ θ from funext fun θ ↦ weightedGibbsDensity_apply _ _ _ _]
    exact hL.const_mul _
  have hrn_self : (weightedGibbsPosterior μ A Φ).rnDeriv μ =ᵐ[μ]
      fun θ ↦ ENNReal.ofReal (weightedGibbsDensity μ A Φ θ) := by
    rw [weightedGibbsPosterior_def]
    exact Measure.rnDeriv_withDensity₀ μ hd_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hae_nn : 0 ≤ᵐ[μ] weightedGibbsDensity μ A Φ := hA.mono fun θ hθ ↦ by
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
    exact mul_nonneg (inv_nonneg.mpr hZ.le) (mul_nonneg hθ (Real.exp_nonneg _))
  obtain ⟨E, hsub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null hrn_self
  obtain ⟨F, hFsub, hF_meas, hF_null⟩ := exists_measurable_superset_of_null hae_nn
  have h_ae_null : ∀ {S : Set Θ}, MeasurableSet S → μ S = 0 →
      ∀ᵐ θ ∂ν, θ ∈ S → μ.rnDeriv ν θ = 0 := fun hSm hS0 ↦ by
    rw [← ae_restrict_iff' hSm]
    exact (lintegral_eq_zero_iff (μ.measurable_rnDeriv ν)).mp
      (by rw [Measure.setLIntegral_rnDeriv' hμν hSm, hS0])
  filter_upwards [Measure.rnDeriv_mul_rnDeriv (μ := weightedGibbsPosterior μ A Φ) (ν := μ)
    (κ := ν) (by rw [weightedGibbsPosterior_def]; exact withDensity_absolutelyContinuous _ _),
    h_ae_null hE_meas hE_null, h_ae_null hF_meas hF_null] with θ hc hE hF
  rw [← hc, Pi.mul_apply, ENNReal.toReal_mul]
  by_cases hθE : θ ∈ E
  · simp [hE hθE]
  · by_cases hθF : θ ∈ F
    · simp [hF hθF]
    · rw [not_not.mp fun hne ↦ hθE (hsub hne),
        ENNReal.toReal_ofReal (not_not.mp fun hlt ↦ hθF (hFsub hlt))]

/-- Prior-to-posterior injectivity on `domMeasures ν` with an a.e.-positive weight `A`:
for `μ₁, μ₂ ∈ domMeasures ν` and `∀ᵐ θ ∂ν, 0 < A θ`,
`weightedGibbsPosterior μ₁ A Φ = weightedGibbsPosterior μ₂ A Φ ↔ μ₁ = μ₂`. -/
theorem weightedGibbsPosterior_eq_weightedGibbsPosterior_iff {Θ : Type*} [MeasurableSpace Θ]
    {ν μ₁ μ₂ : Measure Θ} (hμ₁ : μ₁ ∈ domMeasures ν) (hμ₂ : μ₂ ∈ domMeasures ν)
    {A Φ : Θ → ℝ} (hA : ∀ᵐ θ ∂ν, 0 < A θ)
    (hΦ₁ : IsProbabilityMeasure (weightedGibbsPosterior μ₁ A Φ))
    (hΦ₂ : IsProbabilityMeasure (weightedGibbsPosterior μ₂ A Φ)) :
    weightedGibbsPosterior μ₁ A Φ = weightedGibbsPosterior μ₂ A Φ ↔ μ₁ = μ₂ := by
  refine ⟨fun hpost ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨_, h1_ac⟩ := mem_domMeasures.mp hμ₁; obtain ⟨_, h2_ac⟩ := mem_domMeasures.mp hμ₂
  let ξ : Measure Θ := μ₁ + μ₂
  have hξ₁ : μ₁ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hξ₂ : μ₂ ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hA₁_pos : ∀ᵐ θ ∂μ₁, 0 < A θ := h1_ac.ae_le hA
  have hA₂_pos : ∀ᵐ θ ∂μ₂, 0 < A θ := h2_ac.ae_le hA
  have hAξ_pos : ∀ᵐ θ ∂ξ, 0 < A θ := (h1_ac.add_left h2_ac).ae_le hA
  have hA₁ : 0 ≤ᵐ[μ₁] A := hA₁_pos.mono fun _ h ↦ h.le
  have hA₂ : 0 ≤ᵐ[μ₂] A := hA₂_pos.mono fun _ h ↦ h.le
  have hZ₂ := weightedGibbsPartition_pos_of_isProbabilityMeasure hA₂ hΦ₂
  have hdens_eq : ∀ᵐ θ ∂ξ, (weightedGibbsPartition μ₁ A Φ)⁻¹ * (μ₁.rnDeriv ξ θ).toReal =
      (weightedGibbsPartition μ₂ A Φ)⁻¹ * (μ₂.rnDeriv ξ θ).toReal := by
    filter_upwards [toReal_rnDeriv_weightedGibbsPosterior_of_ac hξ₁ hA₁ hΦ₁,
      toReal_rnDeriv_weightedGibbsPosterior_of_ac hξ₂ hA₂ hΦ₂, hAξ_pos] with θ h1 h2 hAθ
    have hpost_rn : ((weightedGibbsPosterior μ₁ A Φ).rnDeriv ξ θ).toReal =
        ((weightedGibbsPosterior μ₂ A Φ).rnDeriv ξ θ).toReal := by rw [hpost]
    rw [h1, h2, weightedGibbsDensity_apply, weightedGibbsDensity_apply,
      weightedGibbsLikelihood_apply] at hpost_rn
    nlinarith [mul_pos hAθ (Real.exp_pos (-Φ θ))]
  have hZ_inv_eq : (weightedGibbsPartition μ₁ A Φ)⁻¹ = (weightedGibbsPartition μ₂ A Φ)⁻¹ := by
    have hint := integral_congr_ae hdens_eq
    rwa [integral_const_mul, integral_const_mul, Measure.integral_toReal_rnDeriv hξ₁,
      Measure.integral_toReal_rnDeriv hξ₂, probReal_univ, probReal_univ, mul_one, mul_one] at hint
  have hrn_eq : μ₁.rnDeriv ξ =ᵐ[ξ] μ₂.rnDeriv ξ := by
    filter_upwards [hdens_eq, μ₁.rnDeriv_ne_top ξ, μ₂.rnDeriv_ne_top ξ] with θ hθ h1t h2t
    rw [hZ_inv_eq] at hθ
    exact (ENNReal.toReal_eq_toReal_iff' h1t h2t).mp (mul_left_cancel₀ (inv_ne_zero hZ₂.ne') hθ)
  ext s hs
  rw [← Measure.setLIntegral_rnDeriv' hξ₁ hs, ← Measure.setLIntegral_rnDeriv' hξ₂ hs]
  exact lintegral_congr_ae (ae_restrict_of_ae hrn_eq)

/-- Prior-to-posterior injectivity for unweighted Gibbs posteriors on probability measures. -/
theorem gibbsPosterior_eq_gibbsPosterior_iff {Θ : Type*} [MeasurableSpace Θ]
    {μ₁ μ₂ : Measure Θ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {Φ : Θ → ℝ}
    (hΦ₁ : IsProbabilityMeasure (gibbsPosterior μ₁ Φ))
    (hΦ₂ : IsProbabilityMeasure (gibbsPosterior μ₂ Φ)) :
    gibbsPosterior μ₁ Φ = gibbsPosterior μ₂ Φ ↔ μ₁ = μ₂ := by
  have hμ₁ : μ₁ ∈ domMeasures (μ₁ + μ₂) :=
    mem_domMeasures.mpr ⟨‹_›, Measure.AbsolutelyContinuous.rfl.add_right μ₂⟩
  have hμ₂ : μ₂ ∈ domMeasures (μ₁ + μ₂) :=
    mem_domMeasures.mpr ⟨‹_›, Measure.AbsolutelyContinuous.rfl.add_right' μ₁⟩
  simp_rw [gibbsPosterior_def] at hΦ₁ hΦ₂ ⊢
  exact weightedGibbsPosterior_eq_weightedGibbsPosterior_iff hμ₁ hμ₂
    (ae_of_all _ fun _ ↦ zero_lt_one) hΦ₁ hΦ₂

private lemma isProbabilityMeasure_third_Icc {a b : ℝ} (hba : b - a = 3) :
    IsProbabilityMeasure ((1 / 3 : ℝ≥0∞) • volume.restrict (Icc a b)) := ⟨by
  simp only [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, hba, one_div, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- The uniform measures on `[-2, 1]` and `[-1, 2]` belong to `domMeasures volume` on `ℝ` and
are distinct. -/
theorem example_uniform_domMeasures :
    let μ₁ : Measure ℝ := (1 / 3 : ℝ≥0∞) • volume.restrict (Icc (-2 : ℝ) 1)
    let μ₂ : Measure ℝ := (1 / 3 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 2)
    μ₁ ∈ domMeasures volume ∧ μ₂ ∈ domMeasures volume ∧ μ₁ ≠ μ₂ := by
  intro μ₁ μ₂
  have hac : ∀ A : Set ℝ, ((1 / 3 : ℝ≥0∞) • volume.restrict A) ≪ volume := fun A ↦
    ((Measure.AbsolutelyContinuous.rfl (μ := volume.restrict A)).smul_left _).trans
      Measure.restrict_le_self.absolutelyContinuous
  refine ⟨mem_domMeasures.mpr ⟨isProbabilityMeasure_third_Icc (by norm_num), hac _⟩,
    mem_domMeasures.mpr ⟨isProbabilityMeasure_third_Icc (by norm_num), hac _⟩, fun h ↦ ?_⟩
  have h1 : μ₁ (Ico (-2 : ℝ) (-1)) = 1 / 3 := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Ico_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))),
      Real.volume_Ico]; norm_num
  have h2 : μ₂ (Ico (-2 : ℝ) (-1)) = 0 := by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ico,
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun _ a b ↦ by
        linarith [a.2, b.1]), measure_empty, mul_zero]
  have h0 : (1 / 3 : ℝ≥0∞) = 0 := by rw [← h1, h, h2]
  norm_num at h0

/-- Counterexample showing noninjectivity of the prior-to-evidence map on `domMeasures volume`:
the uniform measures on `[-2, 1]` and `[-1, 2]` yield the same evidence
`(Real.exp (-1) + 2) / 3` for `Φ = (Icc (-2) (-1) ∪ Icc 1 2).indicator 1`. -/
theorem example_prior_to_evidence_noninjective :
    let μ₁ : Measure ℝ := (1 / 3 : ℝ≥0∞) • volume.restrict (Icc (-2 : ℝ) 1)
    let μ₂ : Measure ℝ := (1 / 3 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 2)
    let Φ : ℝ → ℝ := (Icc (-2 : ℝ) (-1) ∪ Icc 1 2).indicator (fun _ ↦ (1 : ℝ))
    gibbsPartition μ₁ Φ = (Real.exp (-1) + 2) / 3 ∧
      gibbsPartition μ₂ Φ = (Real.exp (-1) + 2) / 3 ∧
      gibbsPartition μ₁ Φ = gibbsPartition μ₂ Φ := by
  intro μ₁ μ₂ Φ
  let S : Set ℝ := Icc (-2 : ℝ) (-1) ∪ Icc 1 2
  have hSm : MeasurableSet S := measurableSet_Icc.union measurableSet_Icc
  have hexp : (fun x ↦ Real.exp (-Φ x)) =
      fun x ↦ (Real.exp (-1) - 1) * S.indicator (fun _ ↦ (1 : ℝ)) x + 1 := by
    ext x; by_cases hx : x ∈ S <;> simp [Φ, S, hx]
  have hZ_eq : ∀ {a b : ℝ} (hba : b - a = 3),
      gibbsPartition ((1 / 3 : ℝ≥0∞) • volume.restrict (Icc a b)) Φ =
        (Real.exp (-1) - 1) * ((1 / 3 : ℝ≥0∞) • volume.restrict (Icc a b)).real S + 1 := by
    intro a b hba
    let μ := (1 / 3 : ℝ≥0∞) • volume.restrict (Icc a b)
    let _ := isProbabilityMeasure_third_Icc hba
    rw [gibbsPartition_eq_integral, hexp, integral_add
        (((integrable_const (1 : ℝ)).indicator hSm).const_mul _) (integrable_const 1),
      integral_const_mul, integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_one,
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hμ₁_S : μ₁.real S = 1 / 3 := by
    have hinter : S ∩ Icc (-2 : ℝ) 1 = {(1 : ℝ)} ∪ Icc (-2 : ℝ) (-1) := by
      ext x; simp only [S, mem_inter_iff, mem_union, mem_Icc, mem_singleton_iff]
      refine ⟨fun ⟨h, _, h4⟩ ↦ h.elim Or.inr fun ⟨h1, _⟩ ↦ Or.inl (le_antisymm h4 h1), ?_⟩
      rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inr ⟨le_rfl, by norm_num⟩, by norm_num⟩
      · exact ⟨Or.inl ⟨h1, h2⟩, h1, by linarith⟩
    rw [measureReal_def, show μ₁ S = (1 / 3 : ℝ≥0∞) * volume (S ∩ Icc (-2 : ℝ) 1) from by
        simp [μ₁, smul_apply, smul_eq_mul, Measure.restrict_apply hSm], hinter,
      measure_union (disjoint_singleton_left.mpr (by simp)) measurableSet_Icc,
      measure_singleton, zero_add, Real.volume_Icc]; norm_num
  have hμ₂_S : μ₂.real S = 1 / 3 := by
    have hinter : S ∩ Icc (-1 : ℝ) 2 = {(-1 : ℝ)} ∪ Icc (1 : ℝ) 2 := by
      ext x; simp only [S, mem_inter_iff, mem_union, mem_Icc, mem_singleton_iff]
      refine ⟨fun ⟨h, h3, _⟩ ↦ h.elim (fun ⟨_, h2⟩ ↦ Or.inl (le_antisymm h2 h3)) Or.inr, ?_⟩
      rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inl ⟨by norm_num, le_rfl⟩, by norm_num⟩
      · exact ⟨Or.inr ⟨h1, h2⟩, by linarith, h2⟩
    rw [measureReal_def, show μ₂ S = (1 / 3 : ℝ≥0∞) * volume (S ∩ Icc (-1 : ℝ) 2) from by
        simp [μ₂, smul_apply, smul_eq_mul, Measure.restrict_apply hSm], hinter,
      measure_union (disjoint_singleton_left.mpr (by simp)) measurableSet_Icc,
      measure_singleton, zero_add, Real.volume_Icc]; norm_num
  have hZ₁ : gibbsPartition μ₁ Φ = (Real.exp (-1) + 2) / 3 := by
    rw [hZ_eq (a := -2) (b := 1) (by norm_num), hμ₁_S]; ring
  have hZ₂ : gibbsPartition μ₂ Φ = (Real.exp (-1) + 2) / 3 := by
    rw [hZ_eq (a := -1) (b := 2) (by norm_num), hμ₂_S]; ring
  exact ⟨hZ₁, hZ₂, hZ₁.trans hZ₂.symm⟩

/-- Counterexample showing noninjectivity of the prior-to-posterior map when the weight vanishes
on a set of positive prior measure: with `w = 1_{[-1, 1]}` and `Φ = 0`, the uniform priors on
`[-2, 1]` and `[-1, 2]` share evidence `2 / 3` and yield identical weighted Gibbs posteriors. -/
theorem example_prior_to_posterior_noninjective :
    let μ₁ : Measure ℝ := (1 / 3 : ℝ≥0∞) • volume.restrict (Icc (-2 : ℝ) 1)
    let μ₂ : Measure ℝ := (1 / 3 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 2)
    let w : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    weightedGibbsPartition μ₁ w 0 = 2 / 3 ∧
      weightedGibbsPartition μ₂ w 0 = 2 / 3 ∧
      weightedGibbsPosterior μ₁ w 0 = weightedGibbsPosterior μ₂ w 0 := by
  intro μ₁ μ₂ w
  have hsub₁ : Icc (-1 : ℝ) 1 ⊆ Icc (-2 : ℝ) 1 := fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hsub₂ : Icc (-1 : ℝ) 1 ⊆ Icc (-1 : ℝ) 2 := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hZ_aux : ∀ A : Set ℝ, Icc (-1 : ℝ) 1 ⊆ A →
      weightedGibbsPartition ((1 / 3 : ℝ≥0∞) • volume.restrict A) w 0 = 2 / 3 := fun A hsub ↦ by
    rw [weightedGibbsPartition_def, integral_smul_measure, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul,
      show (fun x ↦ weightedGibbsLikelihood w 0 x) = w from
        funext fun x ↦ by simp [weightedGibbsLikelihood_apply]]
    dsimp [w]
    rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr hsub, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Real.volume_Icc]; norm_num
  have hpost_aux : ∀ A : Set ℝ, Icc (-1 : ℝ) 1 ⊆ A →
      weightedGibbsPosterior ((1 / 3 : ℝ≥0∞) • volume.restrict A) w 0 =
        (1 / 2 : ℝ≥0∞) • volume.restrict (Icc (-1 : ℝ) 1) := fun A hsub ↦ by
    have hZ := hZ_aux A hsub; ext s hs
    rw [weightedGibbsPosterior_apply _ _ _ hs]
    have hd : (fun x ↦ ENNReal.ofReal
        (weightedGibbsDensity ((1 / 3 : ℝ≥0∞) • volume.restrict A) w 0 x)) =
        (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (3 / 2 : ℝ≥0∞)) := by
      ext x
      rw [weightedGibbsDensity_apply, hZ, weightedGibbsLikelihood_apply, Pi.zero_apply, neg_zero,
        Real.exp_zero, mul_one]; dsimp [w]
      by_cases hx : x ∈ Icc (-1 : ℝ) 1
      · simp only [Set.indicator_of_mem hx, mul_one, inv_div]
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
      · simp [hx]
    rw [hd, lintegral_indicator measurableSet_Icc, setLIntegral_const,
      Measure.restrict_apply measurableSet_Icc, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_Icc.inter hs), Set.inter_assoc, Set.inter_comm s A,
      ← Set.inter_assoc, Set.inter_eq_left.mpr hsub, Set.inter_comm (Icc (-1 : ℝ) 1) s,
      smul_apply, smul_eq_mul, Measure.restrict_apply hs, ← mul_assoc]
    congr 1
    rw [div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_div]
  exact ⟨hZ_aux _ hsub₁, hZ_aux _ hsub₂, (hpost_aux _ hsub₁).trans (hpost_aux _ hsub₂).symm⟩

end PriorNoninjectivity

end Papers.arxiv_2505_23541
