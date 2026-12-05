module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hyland, Mahault Albarracin, "On the
   Variational Costs of Changing Our Minds", arXiv:2509.17957 (v1),
   https://arxiv.org/abs/2509.17957v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17957.OptimalUpdate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-State Belief Updating, Evidence Selection, and Attitude Polarization

Formalizes the analytical properties underlying the three experimental regimes in Section 4
(`Experiments and Results`) of David Hyland and Mahault Albarracin, *On the Variational Costs of
Changing Our Minds* (`arXiv:2509.17957v1`):
1. Two-state (Bernoulli) closed-form logistic posterior and comparative statics in evidence
   strength, affective valence, and conservatism `\lambda` (Section 4.1).
2. Dominance versus unique threshold switching in motivated evidence selection
   (, Section 4.2), both for direct utility-cost trade-offs and
   for the optimal variational value function `V(\lambda) = \lambda \log Z(\lambda)`.
3. Attitude polarization between agents with opposing affective valences sharing the same prior
   and evidence, and convergence as `\lambda \to +\infty` or `\alpha \to +\infty` (Section 4.3).

## Main declarations

- `Papers.arxiv_2509_17957.logisticSigmoid`: standard logistic sigmoid `(1 + \exp(-x))^{-1}`.
- `Papers.arxiv_2509_17957.bernoulliLogOdds`: effective posterior log-odds for a two-state
  belief update.
- `Papers.arxiv_2509_17957.optimalPosterior_fin2_zero_eq_logistic`: closed-form logistic
  representation of `q^\star(0)` on `Fin 2`.
- `Papers.arxiv_2509_17957.optimalPosterior_fin2_zero_strictMono_evidence`: strict monotonicity
  of `q^\star(0)` in confirmatory likelihood `\ell(0)`.
- `Papers.arxiv_2509_17957.optimalPosterior_fin2_bias_strictAnti_conservatism`: strict
  attenuation of posterior deviation `|q^\star_\lambda(0) - p_0|` as `\lambda` increases.
- `Papers.arxiv_2509_17957.evidenceSelection_dominance`: strict dominance of high-utility,
  low-divergence evidence for all `\lambda \ge 0`.
- `Papers.arxiv_2509_17957.evidenceSelection_unique_threshold`: unique threshold
  `\lambda^\star = (\mathcal{U}_A - \mathcal{U}_B) / (D_A - D_B)` for confirmatory-vs-costly
  evidence selection.
- `Papers.arxiv_2509_17957.optimalValue_evidenceSelection_crossover`: existence of a threshold
  `\lambda^\star > 0` where optimal variational objective curves `V_A(\lambda)` and `V_B(\lambda)`
  cross.
- `Papers.arxiv_2509_17957.attitudePolarization_gap_pos`: strictly positive belief gap between
  agents with opposing affective valences under identical prior and evidence.
- `Papers.arxiv_2509_17957.attitudePolarization_gap_strictAnti_conservatism`: strict
  attenuation of opposing agents' belief gap as conservatism `\lambda` increases.
- `Papers.arxiv_2509_17957.attitudePolarization_gap_tendsto_zero_conservatism`: convergence of
  opposing agents' beliefs as `\lambda \to +\infty`.
- `Papers.arxiv_2509_17957.attitudePolarization_gap_tendsto_zero_alpha`: convergence of opposing
  agents' beliefs as `\alpha \to +\infty` under informative evidence.

## Source correspondence

- `main.tex` (`arXiv:2509.17957v1`):
  - Section 4.1: Bernoulli belief updating under varying evidence strength, `\lambda`, and
    `\alpha`.
  - Section 4.2: Scenarios 1 and 2 of motivated evidence
    selection.
  - Section 4.3: Attitude polarization and convergence in `\lambda` and `\alpha`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17957

open Filter InformationTheory ProbabilityTheory Topology

section Definitions

/-- Standard logistic sigmoid `\sigma(x) = (1 + \exp(-x))^{-1}`. -/
noncomputable def logisticSigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Unfolding lemma for `logisticSigmoid`. -/
lemma logisticSigmoid_def (x : ℝ) :
    logisticSigmoid x = (1 + Real.exp (-x))⁻¹ := by
  rw [logisticSigmoid]

/-- Evaluation lemma for `logisticSigmoid`. -/
@[simp]
lemma logisticSigmoid_apply (x : ℝ) :
    logisticSigmoid x = (1 + Real.exp (-x))⁻¹ := by
  rw [logisticSigmoid]

/-- Effective posterior log-odds
`\log(p_0 / (1 - p_0)) + (c_0 - c_1)/\lambda + (\alpha / \lambda)\log(\ell_0 / \ell_1)`
for a two-state motivated belief update. -/
noncomputable def bernoulliLogOdds (p0 l0 l1 c0 c1 alpha lam : ℝ) : ℝ :=
  Real.log (p0 / (1 - p0)) + (c0 - c1) / lam + (alpha / lam) * Real.log (l0 / l1)

/-- Unfolding lemma for `bernoulliLogOdds`. -/
lemma bernoulliLogOdds_def (p0 l0 l1 c0 c1 alpha lam : ℝ) :
    bernoulliLogOdds p0 l0 l1 c0 c1 alpha lam =
      Real.log (p0 / (1 - p0)) + (c0 - c1) / lam + (alpha / lam) * Real.log (l0 / l1) := by
  rw [bernoulliLogOdds]

/-- Evaluation lemma for `bernoulliLogOdds`. -/
@[simp]
lemma bernoulliLogOdds_apply (p0 l0 l1 c0 c1 alpha lam : ℝ) :
    bernoulliLogOdds p0 l0 l1 c0 c1 alpha lam =
      Real.log (p0 / (1 - p0)) + (c0 - c1) / lam + (alpha / lam) * Real.log (l0 / l1) := by
  rw [bernoulliLogOdds]

/-- Optimal variational objective value `V(\lambda) = \lambda \log Z(o)` attained at
`q^\star` for linear affective utility. -/
noncomputable def optimalValue {S : Type*} [Fintype S]
    (p lik c : S → ℝ) (alpha lam : ℝ) : ℝ :=
  lam * Real.log (partitionFunction p lik c alpha lam)

/-- Unfolding lemma for `optimalValue`. -/
lemma optimalValue_def {S : Type*} [Fintype S]
    (p lik c : S → ℝ) (alpha lam : ℝ) :
    optimalValue p lik c alpha lam =
      lam * Real.log (partitionFunction p lik c alpha lam) := by
  rw [optimalValue]

/-- Evaluation lemma for `optimalValue`. -/
@[simp]
lemma optimalValue_apply {S : Type*} [Fintype S]
    (p lik c : S → ℝ) (alpha lam : ℝ) :
    optimalValue p lik c alpha lam =
      lam * Real.log (partitionFunction p lik c alpha lam) := by
  rw [optimalValue]

end Definitions

section SigmoidProperties

lemma logisticSigmoid_pos (x : ℝ) : 0 < logisticSigmoid x := by
  rw [logisticSigmoid_apply]
  exact inv_pos.mpr (by linarith [Real.exp_pos (-x)])

lemma logisticSigmoid_lt_one (x : ℝ) : logisticSigmoid x < 1 := by
  rw [logisticSigmoid_apply]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-x)])

lemma logisticSigmoid_strictMono : StrictMono logisticSigmoid := by
  intro a b hab
  simp only [logisticSigmoid_apply]
  have ha : 0 < 1 + Real.exp (-a) := by linarith [Real.exp_pos (-a)]
  have hb : 0 < 1 + Real.exp (-b) := by linarith [Real.exp_pos (-b)]
  refine (inv_lt_inv₀ ha hb).mpr ?_
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]

lemma logisticSigmoid_log_div {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1) :
    logisticSigmoid (Real.log (p0 / (1 - p0))) = p0 := by
  have h1p : 0 < 1 - p0 := sub_pos.mpr hp1
  rw [logisticSigmoid_apply, ← Real.log_inv, inv_div, Real.exp_log (div_pos h1p hp0)]
  field_simp [hp0.ne']
  ring

lemma logisticSigmoid_tendsto_atTop :
    Tendsto logisticSigmoid atTop (nhds 1) := by
  have hneg : Tendsto (fun x : ℝ ↦ -x) atTop atBot := tendsto_neg_atTop_atBot
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hexp
  have hinv := hden.inv₀ one_ne_zero
  have hfun : logisticSigmoid = fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹ :=
    funext fun x ↦ logisticSigmoid_apply x
  rw [hfun]
  simpa using hinv

lemma logisticSigmoid_tendsto_atBot :
    Tendsto logisticSigmoid atBot (nhds 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ -x) atBot atTop := tendsto_neg_atBot_atTop
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atBot atTop :=
    Real.tendsto_exp_atTop.comp hneg
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atBot atTop :=
    tendsto_atTop_add_const_left atBot 1 hexp
  have hinv := tendsto_inv_atTop_zero.comp hden
  have hfun : logisticSigmoid = (fun r : ℝ ↦ r⁻¹) ∘ fun x : ℝ ↦ 1 + Real.exp (-x) :=
    funext fun x ↦ logisticSigmoid_apply x
  rw [hfun]
  exact hinv

end SigmoidProperties

section TwoStateBeliefUpdate

/-- Closed-form logistic representation of `q^\star(0)` in a two-state Bernoulli model with prior
`ProbabilityTheory.binaryPrior p0` (`0 < p0 < 1`) and positive likelihoods `lik 0, lik 1 > 0`. -/
theorem optimalPosterior_fin2_zero_eq_logistic
    {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1)
    {lik : Fin 2 → ℝ} (hl0 : 0 < lik 0) (hl1 : 0 < lik 1)
    (c : Fin 2 → ℝ) (alpha : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    optimalPosterior (binaryPrior p0) lik c alpha lam 0 =
      logisticSigmoid (bernoulliLogOdds p0 (lik 0) (lik 1) (c 0) (c 1) alpha lam) := by
  have h1p : 0 < 1 - p0 := sub_pos.mpr hp1
  have hw0 : boltzmannWeight (binaryPrior p0) lik c alpha lam 0 =
      p0 * Real.exp ((c 0 + alpha * Real.log (lik 0)) / lam) := by
    rw [boltzmannWeight_of_pos c alpha lam (by simpa using hp0) hl0, binaryPrior_zero]
  have hw1 : boltzmannWeight (binaryPrior p0) lik c alpha lam 1 =
      (1 - p0) * Real.exp ((c 1 + alpha * Real.log (lik 1)) / lam) := by
    rw [boltzmannWeight_of_pos c alpha lam (by simpa using h1p) hl1, binaryPrior_one]
  have hw0_pos : 0 < boltzmannWeight (binaryPrior p0) lik c alpha lam 0 := by
    rw [hw0]; exact mul_pos hp0 (Real.exp_pos _)
  have hw1_pos : 0 < boltzmannWeight (binaryPrior p0) lik c alpha lam 1 := by
    rw [hw1]; exact mul_pos h1p (Real.exp_pos _)
  have hZ : partitionFunction (binaryPrior p0) lik c alpha lam =
      boltzmannWeight (binaryPrior p0) lik c alpha lam 0 +
        boltzmannWeight (binaryPrior p0) lik c alpha lam 1 := by
    rw [partitionFunction_apply, Fin.sum_univ_two]
  have hratio : boltzmannWeight (binaryPrior p0) lik c alpha lam 1 /
      boltzmannWeight (binaryPrior p0) lik c alpha lam 0 =
      Real.exp (-bernoulliLogOdds p0 (lik 0) (lik 1) (c 0) (c 1) alpha lam) := by
    rw [hw0, hw1, bernoulliLogOdds_apply]
    have hlogp : Real.exp (-Real.log (p0 / (1 - p0))) = (1 - p0) / p0 := by
      rw [← Real.log_inv, inv_div, Real.exp_log (div_pos h1p hp0)]
    have hlogl : Real.exp (-((alpha / lam) * Real.log (lik 0 / lik 1))) =
        Real.exp ((alpha * Real.log (lik 1) - alpha * Real.log (lik 0)) / lam) := by
      congr 1
      rw [Real.log_div hl0.ne' hl1.ne']
      field_simp [hlam]
      ring
    have hexp_split :
        Real.exp (-(Real.log (p0 / (1 - p0)) + (c 0 - c 1) / lam +
          (alpha / lam) * Real.log (lik 0 / lik 1))) =
        Real.exp (-Real.log (p0 / (1 - p0))) *
          Real.exp (-((c 0 - c 1) / lam)) *
          Real.exp (-((alpha / lam) * Real.log (lik 0 / lik 1))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [hexp_split, hlogp, hlogl]
    have hexp_c :
        Real.exp (-((c 0 - c 1) / lam)) *
          Real.exp ((alpha * Real.log (lik 1) - alpha * Real.log (lik 0)) / lam) *
          Real.exp ((c 0 + alpha * Real.log (lik 0)) / lam) =
        Real.exp ((c 1 + alpha * Real.log (lik 1)) / lam) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hlam]
      ring
    calc
      (1 - p0) * Real.exp ((c 1 + alpha * Real.log (lik 1)) / lam) /
          (p0 * Real.exp ((c 0 + alpha * Real.log (lik 0)) / lam))
        = ((1 - p0) / p0) *
            (Real.exp ((c 1 + alpha * Real.log (lik 1)) / lam) /
              Real.exp ((c 0 + alpha * Real.log (lik 0)) / lam)) := by ring
      _ = ((1 - p0) / p0) *
            (Real.exp (-((c 0 - c 1) / lam)) *
              Real.exp ((alpha * Real.log (lik 1) - alpha * Real.log (lik 0)) / lam)) := by
          congr 1
          rw [div_eq_iff (Real.exp_pos _).ne', hexp_c]
      _ = (1 - p0) / p0 * Real.exp (-((c 0 - c 1) / lam)) *
            Real.exp ((alpha * Real.log (lik 1) - alpha * Real.log (lik 0)) / lam) := by ring
  rw [optimalPosterior_apply, hZ, logisticSigmoid_apply, ← hratio]
  have hden_pos : 0 < boltzmannWeight (binaryPrior p0) lik c alpha lam 0 +
      boltzmannWeight (binaryPrior p0) lik c alpha lam 1 := add_pos hw0_pos hw1_pos
  rw [inv_eq_one_div, div_eq_div_iff hden_pos.ne'
    (by positivity : 1 + boltzmannWeight (binaryPrior p0) lik c alpha lam 1 /
      boltzmannWeight (binaryPrior p0) lik c alpha lam 0 ≠ 0)]
  field_simp [hw0_pos.ne']

/-- Strict monotonicity of the two-state optimal posterior `q^\star(0)` with respect to
confirmatory likelihood `\ell(0)` when `\alpha > 0` and `\lambda > 0` (Section 4.1). -/
theorem optimalPosterior_fin2_zero_strictMono_evidence
    {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1)
    {lik₁ lik₂ : Fin 2 → ℝ} (hl1_eq : lik₁ 1 = lik₂ 1) (hl1_pos : 0 < lik₁ 1)
    (hl0₁ : 0 < lik₁ 0) (hl0_lt : lik₁ 0 < lik₂ 0)
    (c : Fin 2 → ℝ) {alpha lam : ℝ} (halpha : 0 < alpha) (hlam : 0 < lam) :
    optimalPosterior (binaryPrior p0) lik₁ c alpha lam 0 <
      optimalPosterior (binaryPrior p0) lik₂ c alpha lam 0 := by
  have hl0₂ : 0 < lik₂ 0 := hl0₁.trans hl0_lt
  have hl1₂ : 0 < lik₂ 1 := hl1_eq ▸ hl1_pos
  rw [optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0₁ hl1_pos c alpha hlam.ne',
    optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0₂ hl1₂ c alpha hlam.ne']
  refine logisticSigmoid_strictMono ?_
  simp only [bernoulliLogOdds_apply, hl1_eq]
  have hdiv_lt : lik₁ 0 / lik₂ 1 < lik₂ 0 / lik₂ 1 := div_lt_div_of_pos_right hl0_lt hl1₂
  have hlog_lt : Real.log (lik₁ 0 / lik₂ 1) < Real.log (lik₂ 0 / lik₂ 1) :=
    Real.log_lt_log (div_pos hl0₁ hl1₂) hdiv_lt
  have hmul_lt := mul_lt_mul_of_pos_left hlog_lt (div_pos halpha hlam)
  linarith

/-- Strict monotonicity of the two-state optimal posterior `q^\star(0)` with respect to the
affective valence difference `c_0 - c_1` when `\lambda > 0` (Section 4.1). -/
theorem optimalPosterior_fin2_zero_strictMono_valence
    {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1)
    {lik : Fin 2 → ℝ} (hl0 : 0 < lik 0) (hl1 : 0 < lik 1)
    {c₁ c₂ : Fin 2 → ℝ} (hc : c₁ 0 - c₁ 1 < c₂ 0 - c₂ 1)
    (alpha : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    optimalPosterior (binaryPrior p0) lik c₁ alpha lam 0 <
      optimalPosterior (binaryPrior p0) lik c₂ alpha lam 0 := by
  rw [optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c₁ alpha hlam.ne',
    optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c₂ alpha hlam.ne']
  refine logisticSigmoid_strictMono ?_
  simp only [bernoulliLogOdds_apply]
  have hdiv_lt : (c₁ 0 - c₁ 1) / lam < (c₂ 0 - c₂ 1) / lam :=
    div_lt_div_of_pos_right hc hlam
  linarith

/-- Higher conservatism `\lambda` pulls the two-state posterior strictly closer to the prior
`p_0` whenever the net directional drive `(c_0 - c_1) + \alpha \log(\ell_0 / \ell_1)` is nonzero
(Section 4.1). -/
theorem optimalPosterior_fin2_bias_strictAnti_conservatism
    {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1)
    {lik : Fin 2 → ℝ} (hl0 : 0 < lik 0) (hl1 : 0 < lik 1)
    (c : Fin 2 → ℝ) (alpha : ℝ)
    (hdrive : (c 0 - c 1) + alpha * Real.log (lik 0 / lik 1) ≠ 0)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam_lt : lam₁ < lam₂) :
    |optimalPosterior (binaryPrior p0) lik c alpha lam₂ 0 - p0| <
      |optimalPosterior (binaryPrior p0) lik c alpha lam₁ 0 - p0| := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam_lt
  set D := (c 0 - c 1) + alpha * Real.log (lik 0 / lik 1)
  have hrewrite : ∀ lam : ℝ,
      bernoulliLogOdds p0 (lik 0) (lik 1) (c 0) (c 1) alpha lam =
        Real.log (p0 / (1 - p0)) + D / lam := fun lam ↦ by
    simp only [bernoulliLogOdds_apply, D]
    ring
  rw [optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c alpha hlam₁.ne',
    optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c alpha hlam₂.ne',
    hrewrite lam₁, hrewrite lam₂]
  have hp0_eq : logisticSigmoid (Real.log (p0 / (1 - p0))) = p0 :=
    logisticSigmoid_log_div hp0 hp1
  rcases lt_or_gt_of_ne hdrive with hD_neg | hD_pos
  · have h1 : Real.log (p0 / (1 - p0)) + D / lam₁ < Real.log (p0 / (1 - p0)) + D / lam₂ := by
      have hdiv : (-D) / lam₂ < (-D) / lam₁ :=
        div_lt_div_of_pos_left (neg_pos.mpr hD_neg) hlam₁ hlam_lt
      linarith [show D / lam₁ = -((-D) / lam₁) by ring, show D / lam₂ = -((-D) / lam₂) by ring]
    have h2 : Real.log (p0 / (1 - p0)) + D / lam₂ < Real.log (p0 / (1 - p0)) := by
      linarith [div_neg_of_neg_of_pos hD_neg hlam₂]
    have hq₁_lt : logisticSigmoid (Real.log (p0 / (1 - p0)) + D / lam₁) < p0 := by
      have h := logisticSigmoid_strictMono (h1.trans h2)
      rwa [hp0_eq] at h
    have hq₂_lt : logisticSigmoid (Real.log (p0 / (1 - p0)) + D / lam₂) < p0 := by
      have h := logisticSigmoid_strictMono h2
      rwa [hp0_eq] at h
    have hq_lt : logisticSigmoid (Real.log (p0 / (1 - p0)) + D / lam₁) <
        logisticSigmoid (Real.log (p0 / (1 - p0)) + D / lam₂) :=
      logisticSigmoid_strictMono h1
    rw [abs_of_neg (sub_neg.mpr hq₂_lt), abs_of_neg (sub_neg.mpr hq₁_lt)]
    linarith
  · have h1 : Real.log (p0 / (1 - p0)) < Real.log (p0 / (1 - p0)) + D / lam₂ := by
      linarith [div_pos hD_pos hlam₂]
    have h2 : Real.log (p0 / (1 - p0)) + D / lam₂ < Real.log (p0 / (1 - p0)) + D / lam₁ := by
      linarith [div_lt_div_of_pos_left hD_pos hlam₁ hlam_lt]
    have hq₂_gt : p0 < logisticSigmoid (Real.log (p0 / (1 - p0)) + D / lam₂) := by
      have h := logisticSigmoid_strictMono h1
      rwa [hp0_eq] at h
    have hq₁_gt : p0 < logisticSigmoid (Real.log (p0 / (1 - p0)) + D / lam₁) := by
      have h := logisticSigmoid_strictMono (h1.trans h2)
      rwa [hp0_eq] at h
    have hq_lt : logisticSigmoid (Real.log (p0 / (1 - p0)) + D / lam₂) <
        logisticSigmoid (Real.log (p0 / (1 - p0)) + D / lam₁) :=
      logisticSigmoid_strictMono h2
    rw [abs_of_pos (sub_pos.mpr hq₂_gt), abs_of_pos (sub_pos.mpr hq₁_gt)]
    linarith

end TwoStateBeliefUpdate

section EvidenceSelection

/-- Scenario 2 of Section 4.2: when Evidence `oA` (with
posterior `qA`) yields strictly higher belief utility (`util qB oB < util qA oA`) and no greater
Kullback–Leibler revision cost (`discreteKLDiv qA p ≤ discreteKLDiv qB p`) than Evidence `oB`
(with posterior `qB`), Evidence `oA` strictly dominates Evidence `oB` for every conservatism
parameter `\lambda \ge 0`. -/
theorem evidenceSelection_dominance {S O : Type*} [Fintype S]
    (util : (S → ℝ) → O → ℝ) {p qA qB : S → ℝ} {oA oB : O}
    (hutil : util qB oB < util qA oA)
    (hkl : discreteKLDiv qA p ≤ discreteKLDiv qB p)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    motivatedObjective util lam qB p oB < motivatedObjective util lam qA p oA := by
  rw [motivatedObjective_apply, motivatedObjective_apply]
  have hmul : lam * discreteKLDiv qA p ≤ lam * discreteKLDiv qB p :=
    mul_le_mul_of_nonneg_left hkl hlam
  linarith

/-- Scenario 1 of Section 4.2: when confirmatory Evidence `oA`
(with posterior `qA`) yields strictly higher belief utility (`util qB oB < util qA oA`) but
incurs a strictly larger Kullback–Leibler revision cost (`discreteKLDiv qB p < discreteKLDiv qA p`)
than contradictory Evidence `oB` (with posterior `qB`), there exists a unique positive threshold
`\lambda^\star = (\mathcal{U}_A - \mathcal{U}_B) / (D_A - D_B)` at which the agent switches
from selecting Evidence `oA` (`\lambda < \lambda^\star`) to selecting Evidence `oB`
(`\lambda > \lambda^\star`). -/
theorem evidenceSelection_unique_threshold {S O : Type*} [Fintype S]
    (util : (S → ℝ) → O → ℝ) {p qA qB : S → ℝ} {oA oB : O}
    (hutil : util qB oB < util qA oA)
    (hkl : discreteKLDiv qB p < discreteKLDiv qA p) :
    let lamStar := (util qA oA - util qB oB) / (discreteKLDiv qA p - discreteKLDiv qB p)
    0 < lamStar ∧
      (∀ lam, lam < lamStar →
        motivatedObjective util lam qB p oB < motivatedObjective util lam qA p oA) ∧
      (motivatedObjective util lamStar qA p oA = motivatedObjective util lamStar qB p oB) ∧
      (∀ lam, lamStar < lam →
        motivatedObjective util lam qA p oA < motivatedObjective util lam qB p oB) ∧
      (∀ lam, motivatedObjective util lam qA p oA = motivatedObjective util lam qB p oB →
        lam = lamStar) := by
  intro lamStar
  have hdu : 0 < util qA oA - util qB oB := sub_pos.mpr hutil
  have hdkl : 0 < discreteKLDiv qA p - discreteKLDiv qB p := sub_pos.mpr hkl
  refine ⟨div_pos hdu hdkl, fun lam hlt ↦ ?_, ?_, fun lam hgt ↦ ?_, fun lam heq ↦ ?_⟩
  · rw [motivatedObjective_apply, motivatedObjective_apply]
    have hprod : lam * (discreteKLDiv qA p - discreteKLDiv qB p) < util qA oA - util qB oB :=
      (lt_div_iff₀ hdkl).mp hlt
    linarith
  · rw [motivatedObjective_apply, motivatedObjective_apply]
    dsimp only [lamStar]
    field_simp [hdkl.ne']
    ring
  · rw [motivatedObjective_apply, motivatedObjective_apply]
    have hprod : util qA oA - util qB oB < lam * (discreteKLDiv qA p - discreteKLDiv qB p) :=
      (div_lt_iff₀ hdkl).mp hgt
    linarith
  · rw [motivatedObjective_apply, motivatedObjective_apply] at heq
    dsimp only [lamStar]
    rw [eq_div_iff hdkl.ne']
    linarith

/-- High-conservatism limit of `optimalValue`: as `\lambda \to +\infty`,
`\lambda \log Z(o)` converges to the prior-expected score
`\sum_{s \in S} p(s)(c_s + \alpha \log \ell(s))`. -/
theorem tendsto_optimalValue_atTop {S : Type*} [Fintype S]
    {p lik : S → ℝ} (c : S → ℝ) (alpha : ℝ)
    (hp_dist : IsProbDist p) (hp : ∀ s, 0 < p s) (hlik : ∀ s, 0 < lik s) :
    Tendsto (fun lam : ℝ ↦ optimalValue p lik c alpha lam) atTop
      (nhds (∑ s, p s * (c s + alpha * Real.log (lik s)))) := by
  let u : S → ℝ := fun s ↦ c s + alpha * Real.log (lik s)
  let g : ℝ → ℝ := fun t ↦ Real.log (∑ s, p s * Real.exp (t * u s))
  have hne : (Finset.univ : Finset S).Nonempty := ⟨hp_dist.nonempty.some, Finset.mem_univ _⟩
  have hsum_pos : ∀ t : ℝ, 0 < ∑ s, p s * Real.exp (t * u s) := fun t ↦
    Finset.sum_pos (fun s _ ↦ mul_pos (hp s) (Real.exp_pos _)) hne
  have hg_deriv : HasDerivAt g (∑ s, p s * u s) 0 := by
    have hinner : HasDerivAt (fun t : ℝ ↦ ∑ s, p s * Real.exp (t * u s))
        (∑ s, p s * u s) 0 := by
      have hterm : ∀ s ∈ (Finset.univ : Finset S),
          HasDerivAt (fun t : ℝ ↦ p s * Real.exp (t * u s)) (p s * u s) 0 := fun s _ ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ t * u s) (u s) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (u s)
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t * u s)) (u s) 0 := by
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (0 * u s)).comp 0 hlin
        simpa [mul_assoc] using hexp.const_mul (p s)
      simpa using HasDerivAt.fun_sum hterm
    have hlog := HasDerivAt.log hinner (hsum_pos 0).ne'
    simpa [g, hp_dist.sum_eq_one] using hlog
  have hg0 : g 0 = 0 := by
    simp [g, hp_dist.sum_eq_one]
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * g t) (nhdsWithin 0 {0}ᶜ)
      (nhds (∑ s, p s * u s)) := by
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
    simpa [slope_def_field, hg0, div_eq_inv_mul] using hs
  have hinv_tendsto : Tendsto (fun lam : ℝ ↦ lam⁻¹) atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact inv_ne_zero hlam.ne'
  have hcomp := hslope.comp hinv_tendsto
  have heventually : ∀ᶠ lam : ℝ in atTop,
      optimalValue p lik c alpha lam = (lam⁻¹)⁻¹ * g (lam⁻¹) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    rw [optimalValue_apply, partitionFunction_apply, inv_inv]
    congr 1
    simp only [g]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [boltzmannWeight_of_pos c alpha lam (hp s) (hlik s), div_eq_inv_mul, mul_comm lam⁻¹]
  exact hcomp.congr' (heventually.mono fun _ h ↦ h.symm)

private lemma tendsto_optimalValue_nhdsGT_zero {S : Type*} [Fintype S]
    {p lik : S → ℝ} (c : S → ℝ) (alpha : ℝ)
    (hp_dist : IsProbDist p) (hp : ∀ s, 0 < p s) (hlik : ∀ s, 0 < lik s) :
    Tendsto (fun lam : ℝ ↦ optimalValue p lik c alpha lam) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Finset.univ.sup' ⟨hp_dist.nonempty.some, Finset.mem_univ _⟩
        (fun s ↦ c s + alpha * Real.log (lik s)))) := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨hp_dist.nonempty.some, Finset.mem_univ _⟩
  let u : S → ℝ := fun s ↦ c s + alpha * Real.log (lik s)
  let M : ℝ := Finset.univ.sup' hne u
  let mLogP : ℝ := Finset.univ.inf' hne (fun s ↦ Real.log (p s))
  let MLogP : ℝ := Finset.univ.sup' hne (fun s ↦ Real.log (p s))
  have hbounds : ∀ lam : ℝ, 0 < lam →
      M + lam * mLogP ≤ optimalValue p lik c alpha lam ∧
        optimalValue p lik c alpha lam ≤
          M + lam * (MLogP + Real.log (Fintype.card S)) := by
    intro lam hlam
    have hZ_eq : partitionFunction p lik c alpha lam =
        ∑ s, Real.exp (Real.log (p s) + u s / lam) := by
      rw [partitionFunction_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [boltzmannWeight_of_pos c alpha lam (hp s) (hlik s), Real.exp_add, Real.exp_log (hp s)]
    have hopt_lse : optimalValue p lik c alpha lam =
        lam * Finset.univ.logSumExp (fun s ↦ Real.log (p s) + u s / lam) := by
      rw [optimalValue_apply, hZ_eq, Finset.logSumExp_def]
    rw [hopt_lse]
    obtain ⟨sMax, _, hsMax⟩ := Finset.exists_mem_eq_sup' hne u
    have hlower_lse : Real.log (p sMax) + u sMax / lam ≤
        Finset.univ.logSumExp (fun s ↦ Real.log (p s) + u s / lam) :=
      Finset.le_logSumExp (fun s ↦ Real.log (p s) + u s / lam) (Finset.mem_univ sMax)
    have hmLogP_le : mLogP ≤ Real.log (p sMax) :=
      Finset.inf'_le (fun s ↦ Real.log (p s)) (Finset.mem_univ sMax)
    have hlower : M + lam * mLogP ≤
        lam * Finset.univ.logSumExp (fun s ↦ Real.log (p s) + u s / lam) := by
      have hmul := mul_le_mul_of_nonneg_left hlower_lse hlam.le
      have hmul_p := mul_le_mul_of_nonneg_left hmLogP_le hlam.le
      have hcancel : lam * (Real.log (p sMax) + u sMax / lam) =
          u sMax + lam * Real.log (p sMax) := by
        field_simp [hlam.ne']
        ring
      have hM_eq : M = u sMax := hsMax
      linarith
    have hupper_lse : Finset.univ.logSumExp (fun s ↦ Real.log (p s) + u s / lam) ≤
        Finset.univ.sup' hne (fun s ↦ Real.log (p s) + u s / lam) +
          Real.log (Fintype.card S) := by
      simpa using Finset.logSumExp_le_sup'_add_log_card hne (fun s ↦ Real.log (p s) + u s / lam)
    have hsup_le : Finset.univ.sup' hne (fun s ↦ Real.log (p s) + u s / lam) ≤
        MLogP + M / lam := by
      rw [Finset.sup'_le_iff]
      intro s _
      have hp_le : Real.log (p s) ≤ MLogP :=
        Finset.le_sup' (fun s' ↦ Real.log (p s')) (Finset.mem_univ s)
      have hu_le : u s ≤ M := Finset.le_sup' u (Finset.mem_univ s)
      have hdiv_le : u s / lam ≤ M / lam := div_le_div_of_nonneg_right hu_le hlam.le
      linarith
    have htot : Finset.univ.logSumExp (fun s ↦ Real.log (p s) + u s / lam) ≤
        MLogP + M / lam + Real.log (Fintype.card S) := by linarith
    have hupper : lam * Finset.univ.logSumExp (fun s ↦ Real.log (p s) + u s / lam) ≤
        M + lam * (MLogP + Real.log (Fintype.card S)) := by
      have hmul := mul_le_mul_of_nonneg_left htot hlam.le
      have hcancel : lam * (MLogP + M / lam + Real.log (Fintype.card S)) =
          M + lam * (MLogP + Real.log (Fintype.card S)) := by
        field_simp [hlam.ne']
        ring
      linarith
    exact ⟨hlower, hupper⟩
  have ht_id : Tendsto (fun lam : ℝ ↦ lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlow_lim : Tendsto (fun lam : ℝ ↦ M + lam * mLogP) (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
    simpa using tendsto_const_nhds.add (ht_id.mul_const mLogP)
  have hup_lim : Tendsto (fun lam : ℝ ↦ M + lam * (MLogP + Real.log (Fintype.card S)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds M) := by
    simpa using tendsto_const_nhds.add (ht_id.mul_const (MLogP + Real.log (Fintype.card S)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (hbounds lam hlam).1
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (hbounds lam hlam).2

private lemma continuousOn_optimalValue_Icc {S : Type*} [Fintype S]
    {p lik : S → ℝ} (c : S → ℝ) (alpha : ℝ)
    (hp_dist : IsProbDist p) (hp : ∀ s, 0 < p s) (hlik : ∀ s, 0 < lik s)
    {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun lam : ℝ ↦ optimalValue p lik c alpha lam) (Set.Icc a b) := by
  have hne : (Finset.univ : Finset S).Nonempty := ⟨hp_dist.nonempty.some, Finset.mem_univ _⟩
  have heq : (fun lam : ℝ ↦ optimalValue p lik c alpha lam) =
      fun lam : ℝ ↦ lam * Real.log (∑ s, p s * Real.exp ((c s + alpha * Real.log (lik s)) / lam)) :=
    funext fun lam ↦ by
      rw [optimalValue_apply, partitionFunction_apply]
      congr 2
      exact Finset.sum_congr rfl fun s _ ↦ boltzmannWeight_of_pos c alpha lam (hp s) (hlik s)
  rw [heq]
  have hsum_cont : ∀ t : Finset S,
      ContinuousOn (fun lam : ℝ ↦ ∑ s ∈ t, p s * Real.exp ((c s + alpha * Real.log (lik s)) / lam))
        (Set.Icc a b) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert s t hs ih =>
      simp only [Finset.sum_insert hs]
      refine ContinuousOn.add ?_ ih
      refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
      exact continuousOn_const.div continuousOn_id fun lam hlam ↦ (lt_of_lt_of_le ha hlam.1).ne'
  refine continuousOn_id.mul (ContinuousOn.log (hsum_cont Finset.univ) fun lam _ ↦ ?_)
  exact (Finset.sum_pos (fun s _ ↦ mul_pos (hp s) (Real.exp_pos _)) hne).ne'

/-- Optimal-value evidence-selection crossover (Figure 4, ):
when confirmatory Evidence A achieves a strictly higher maximum score
`\max_s (c_s + \alpha \log \ell_A(s))` than Evidence B (`\lambda \to 0^+` regime) while
Evidence B achieves a strictly higher prior-expected score
`\sum_s p(s)(c_s + \alpha \log \ell_B(s))` (`\lambda \to +\infty` regime), there exists a
positive conservatism threshold `\lambda^\star > 0` at which the optimal variational objective
values coincide: `V_A(\lambda^\star) = V_B(\lambda^\star)`. -/
theorem optimalValue_evidenceSelection_crossover {S : Type*} [Fintype S]
    {p likA likB : S → ℝ} (c : S → ℝ) (alpha : ℝ)
    (hp_dist : IsProbDist p) (hp : ∀ s, 0 < p s)
    (hlikA : ∀ s, 0 < likA s) (hlikB : ∀ s, 0 < likB s)
    (hpeak : Finset.univ.sup' ⟨hp_dist.nonempty.some, Finset.mem_univ _⟩
        (fun s ↦ c s + alpha * Real.log (likB s)) <
      Finset.univ.sup' ⟨hp_dist.nonempty.some, Finset.mem_univ _⟩
        (fun s ↦ c s + alpha * Real.log (likA s)))
    (hprior_exp : ∑ s, p s * (c s + alpha * Real.log (likA s)) <
      ∑ s, p s * (c s + alpha * Real.log (likB s))) :
    ∃ lamStar > 0, optimalValue p likA c alpha lamStar = optimalValue p likB c alpha lamStar := by
  have hlim0 := (tendsto_optimalValue_nhdsGT_zero c alpha hp_dist hp hlikA).sub
    (tendsto_optimalValue_nhdsGT_zero c alpha hp_dist hp hlikB)
  have hlimInf := (tendsto_optimalValue_atTop c alpha hp_dist hp hlikA).sub
    (tendsto_optimalValue_atTop c alpha hp_dist hp hlikB)
  have hev0 : ∀ᶠ lam : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < optimalValue p likA c alpha lam - optimalValue p likB c alpha lam :=
    hlim0.eventually (Ioi_mem_nhds (sub_pos.mpr hpeak))
  have hevInf : ∀ᶠ lam : ℝ in atTop,
      optimalValue p likA c alpha lam - optimalValue p likB c alpha lam < 0 :=
    hlimInf.eventually (Iio_mem_nhds (sub_neg.mpr hprior_exp))
  obtain ⟨lam₁, hdiff₁, hlam₁_pos⟩ := (hev0.and self_mem_nhdsWithin).exists
  rw [eventually_atTop] at hevInf
  obtain ⟨M, hM⟩ := hevInf
  let lam₂ := max (lam₁ + 1) M
  have hlam₁₂ : lam₁ ≤ lam₂ := le_trans (by linarith) (le_max_left _ _)
  have hdiff₂ : optimalValue p likA c alpha lam₂ - optimalValue p likB c alpha lam₂ < 0 :=
    hM lam₂ (le_max_right _ _)
  have hcont : ContinuousOn
      ((fun lam : ℝ ↦ optimalValue p likA c alpha lam) -
        fun lam : ℝ ↦ optimalValue p likB c alpha lam)
      (Set.Icc lam₁ lam₂) :=
    (continuousOn_optimalValue_Icc (a := lam₁) (b := lam₂) c alpha hp_dist hp hlikA hlam₁_pos).sub
      (continuousOn_optimalValue_Icc (a := lam₁) (b := lam₂) c alpha hp_dist hp hlikB hlam₁_pos)
  have hivt : (0 : ℝ) ∈
      ((fun lam : ℝ ↦ optimalValue p likA c alpha lam) -
        fun lam : ℝ ↦ optimalValue p likB c alpha lam) '' Set.Icc lam₁ lam₂ :=
    intermediate_value_Icc' hlam₁₂ hcont ⟨hdiff₂.le, hdiff₁.le⟩
  rcases hivt with ⟨lamStar, hmem, hdiff_zero⟩
  exact ⟨lamStar, lt_of_lt_of_le hlam₁_pos hmem.1, sub_eq_zero.mp hdiff_zero⟩

end EvidenceSelection

section AttitudePolarization

/-- Persistent attitude polarization (Section 4.3): two agents beginning with the same prior
`binaryPrior p0` (`0 < p_0 < 1`) and observing the same positive evidence `lik`, where Agent 1
favors state `0` more strongly than Agent 2 (`c_1(0) - c_1(1) > c_2(0) - c_2(1)`), arrive at
strictly divergent posterior beliefs `q^\star_1(0) > q^\star_2(0)` for every finite conservatism
`\lambda > 0`. -/
theorem attitudePolarization_gap_pos
    {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1)
    {lik : Fin 2 → ℝ} (hl0 : 0 < lik 0) (hl1 : 0 < lik 1)
    {c₁ c₂ : Fin 2 → ℝ} (hc : c₂ 0 - c₂ 1 < c₁ 0 - c₁ 1)
    (alpha : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    optimalPosterior (binaryPrior p0) lik c₂ alpha lam 0 <
      optimalPosterior (binaryPrior p0) lik c₁ alpha lam 0 :=
  optimalPosterior_fin2_zero_strictMono_valence hp0 hp1 hl0 hl1 hc alpha hlam

/-- Monotone attenuation of attitude polarization with conservatism `\lambda` (Section 4.3):
when Agent 1's net directional drive favors state `0` (`\ge 0`) and Agent 2's net directional
drive favors state `1` (`\le 0`), increasing conservatism from `\lambda_1` to `\lambda_2`
strictly reduces the belief gap `q^\star_1(0) - q^\star_2(0)`. -/
theorem attitudePolarization_gap_strictAnti_conservatism
    {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1)
    {lik : Fin 2 → ℝ} (hl0 : 0 < lik 0) (hl1 : 0 < lik 1)
    {c₁ c₂ : Fin 2 → ℝ} (alpha : ℝ)
    (hdrive₁ : 0 ≤ (c₁ 0 - c₁ 1) + alpha * Real.log (lik 0 / lik 1))
    (hdrive₂ : (c₂ 0 - c₂ 1) + alpha * Real.log (lik 0 / lik 1) ≤ 0)
    (hstrict : (c₂ 0 - c₂ 1) + alpha * Real.log (lik 0 / lik 1) <
      (c₁ 0 - c₁ 1) + alpha * Real.log (lik 0 / lik 1))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam_lt : lam₁ < lam₂) :
    optimalPosterior (binaryPrior p0) lik c₁ alpha lam₂ 0 -
        optimalPosterior (binaryPrior p0) lik c₂ alpha lam₂ 0 <
      optimalPosterior (binaryPrior p0) lik c₁ alpha lam₁ 0 -
        optimalPosterior (binaryPrior p0) lik c₂ alpha lam₁ 0 := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam_lt
  set D₁ := (c₁ 0 - c₁ 1) + alpha * Real.log (lik 0 / lik 1)
  set D₂ := (c₂ 0 - c₂ 1) + alpha * Real.log (lik 0 / lik 1)
  have hrew : ∀ (c : Fin 2 → ℝ) (lam : ℝ),
      bernoulliLogOdds p0 (lik 0) (lik 1) (c 0) (c 1) alpha lam =
        Real.log (p0 / (1 - p0)) + ((c 0 - c 1) + alpha * Real.log (lik 0 / lik 1)) / lam :=
    fun c lam ↦ by simp only [bernoulliLogOdds_apply]; ring
  rw [optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c₁ alpha hlam₁.ne',
    optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c₂ alpha hlam₁.ne',
    optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c₁ alpha hlam₂.ne',
    optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c₂ alpha hlam₂.ne',
    hrew c₁ lam₁, hrew c₂ lam₁, hrew c₁ lam₂, hrew c₂ lam₂]
  have hq₁_le : logisticSigmoid (Real.log (p0 / (1 - p0)) + D₁ / lam₂) ≤
      logisticSigmoid (Real.log (p0 / (1 - p0)) + D₁ / lam₁) := by
    rcases eq_or_lt_of_le hdrive₁ with h0 | hpos
    · simp [← h0]
    · exact (logisticSigmoid_strictMono (by
        linarith [div_lt_div_of_pos_left hpos hlam₁ hlam_lt])).le
  have hq₂_ge : logisticSigmoid (Real.log (p0 / (1 - p0)) + D₂ / lam₁) ≤
      logisticSigmoid (Real.log (p0 / (1 - p0)) + D₂ / lam₂) := by
    rcases eq_or_lt_of_le hdrive₂ with h0 | hneg
    · simp [h0]
    · have hdiv : (-D₂) / lam₂ < (-D₂) / lam₁ :=
        div_lt_div_of_pos_left (neg_pos.mpr hneg) hlam₁ hlam_lt
      exact (logisticSigmoid_strictMono (by
        linarith [show D₂ / lam₁ = -((-D₂) / lam₁) by ring,
          show D₂ / lam₂ = -((-D₂) / lam₂) by ring])).le
  have hstrict_one :
      logisticSigmoid (Real.log (p0 / (1 - p0)) + D₁ / lam₂) <
          logisticSigmoid (Real.log (p0 / (1 - p0)) + D₁ / lam₁) ∨
        logisticSigmoid (Real.log (p0 / (1 - p0)) + D₂ / lam₁) <
          logisticSigmoid (Real.log (p0 / (1 - p0)) + D₂ / lam₂) := by
    by_cases hD₁0 : D₁ = 0
    · right
      have hD₂_neg : D₂ < 0 := by linarith
      have hdiv : (-D₂) / lam₂ < (-D₂) / lam₁ :=
        div_lt_div_of_pos_left (neg_pos.mpr hD₂_neg) hlam₁ hlam_lt
      exact logisticSigmoid_strictMono (by
        linarith [show D₂ / lam₁ = -((-D₂) / lam₁) by ring,
          show D₂ / lam₂ = -((-D₂) / lam₂) by ring])
    · left
      have hD₁_pos : 0 < D₁ := lt_of_le_of_ne hdrive₁ (Ne.symm hD₁0)
      exact logisticSigmoid_strictMono (by
        linarith [div_lt_div_of_pos_left hD₁_pos hlam₁ hlam_lt])
  rcases hstrict_one with hlt₁ | hlt₂ <;> linarith

/-- Convergence under high conservatism (`\lambda \to +\infty`, Section 4.3): two agents with
different affective valences `c_1, c_2` sharing the same prior `binaryPrior p0` and positive
evidence `lik` converge to the shared prior `p_0`, so their belief gap vanishes. -/
theorem attitudePolarization_gap_tendsto_zero_conservatism
    {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1)
    {lik : Fin 2 → ℝ} (hl0 : 0 < lik 0) (hl1 : 0 < lik 1)
    (c₁ c₂ : Fin 2 → ℝ) (alpha : ℝ) :
    Tendsto (fun lam : ℝ ↦
        optimalPosterior (binaryPrior p0) lik c₁ alpha lam 0 -
          optimalPosterior (binaryPrior p0) lik c₂ alpha lam 0)
      atTop (nhds 0) := by
  have hp_dist : IsProbDist (binaryPrior p0) := isProbDist_binaryPrior hp0.le hp1.le
  have hp_pos : ∀ s : Fin 2, 0 < binaryPrior p0 s := fun s ↦ by
    fin_cases s
    · simpa using hp0
    · simpa using sub_pos.mpr hp1
  have hlik_pos : ∀ s : Fin 2, 0 < lik s := fun s ↦ by
    fin_cases s <;> assumption
  have h1 := tendsto_optimalPosterior_atTop c₁ alpha hp_dist hp_pos hlik_pos 0
  have h2 := tendsto_optimalPosterior_atTop c₂ alpha hp_dist hp_pos hlik_pos 0
  simpa using h1.sub h2

/-- Convergence under high likelihood weight (`\alpha \to +\infty`, Section 4.3): when the
evidence distinguishes the two states (`\ell_0 \ne \ell_1`) and `\lambda > 0`, two agents with
different affective valences `c_1, c_2` both converge to the evidence-driven belief (`1` if
`\ell_0 > \ell_1`, `0` if `\ell_0 < \ell_1`), so their belief gap vanishes. -/
theorem attitudePolarization_gap_tendsto_zero_alpha
    {p0 : ℝ} (hp0 : 0 < p0) (hp1 : p0 < 1)
    {lik : Fin 2 → ℝ} (hl0 : 0 < lik 0) (hl1 : 0 < lik 1) (hl_ne : lik 0 ≠ lik 1)
    (c₁ c₂ : Fin 2 → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun alpha : ℝ ↦
        optimalPosterior (binaryPrior p0) lik c₁ alpha lam 0 -
          optimalPosterior (binaryPrior p0) lik c₂ alpha lam 0)
      atTop (nhds 0) := by
  have hlog_ne : Real.log (lik 0 / lik 1) ≠ 0 := by
    intro h0
    have hdiv1 : lik 0 / lik 1 = 1 :=
      (Real.log_eq_zero.mp h0).resolve_left (div_pos hl0 hl1).ne' |>.resolve_right
        (by linarith [div_pos hl0 hl1])
    exact hl_ne ((div_eq_one_iff_eq hl1.ne').mp hdiv1)
  have hagent : ∀ c : Fin 2 → ℝ,
      Tendsto (fun alpha : ℝ ↦ optimalPosterior (binaryPrior p0) lik c alpha lam 0)
        atTop (nhds (if lik 1 < lik 0 then 1 else 0)) := fun c ↦ by
    have heq : (fun alpha : ℝ ↦ optimalPosterior (binaryPrior p0) lik c alpha lam 0) =
        fun alpha : ℝ ↦
          logisticSigmoid (bernoulliLogOdds p0 (lik 0) (lik 1) (c 0) (c 1) alpha lam) :=
      funext fun alpha ↦
        optimalPosterior_fin2_zero_eq_logistic hp0 hp1 hl0 hl1 c alpha hlam.ne'
    rw [heq]
    simp_rw [bernoulliLogOdds_apply]
    have hlin : ∀ alpha : ℝ,
        Real.log (p0 / (1 - p0)) + (c 0 - c 1) / lam + (alpha / lam) * Real.log (lik 0 / lik 1) =
          alpha * (Real.log (lik 0 / lik 1) / lam) +
            (Real.log (p0 / (1 - p0)) + (c 0 - c 1) / lam) := fun alpha ↦ by ring
    simp_rw [hlin]
    split_ifs with hgt
    · have hlog_pos : 0 < Real.log (lik 0 / lik 1) :=
        Real.log_pos ((one_lt_div hl1).mpr hgt)
      have harg : Tendsto (fun alpha : ℝ ↦
          alpha * (Real.log (lik 0 / lik 1) / lam) +
            (Real.log (p0 / (1 - p0)) + (c 0 - c 1) / lam)) atTop atTop :=
        tendsto_atTop_add_const_right atTop _
          (tendsto_id.atTop_mul_const (div_pos hlog_pos hlam))
      exact logisticSigmoid_tendsto_atTop.comp harg
    · push Not at hgt
      have hlt : lik 0 < lik 1 := lt_of_le_of_ne hgt hl_ne
      have hlog_neg : Real.log (lik 0 / lik 1) < 0 :=
        Real.log_neg (div_pos hl0 hl1) ((div_lt_one hl1).mpr hlt)
      have harg : Tendsto (fun alpha : ℝ ↦
          alpha * (Real.log (lik 0 / lik 1) / lam) +
            (Real.log (p0 / (1 - p0)) + (c 0 - c 1) / lam)) atTop atBot :=
        tendsto_atBot_add_const_right atTop _
          (tendsto_id.atTop_mul_const_of_neg (div_neg_of_neg_of_pos hlog_neg hlam))
      exact logisticSigmoid_tendsto_atBot.comp harg
  have hsub := (hagent c₁).sub (hagent c₂)
  rw [sub_self] at hsub
  exact hsub

end AttitudePolarization

end Papers.arxiv_2509_17957

end
