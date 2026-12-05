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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Motivated Variational Belief Change Model

Formalizes the variational free energy decompositions, expected free energy, motivated
variational belief-updating objective, linear belief utility functionals, and general monotone
comparative statics of David Hyland and Mahault Albarracin, *On the Variational Costs of Changing
Our Minds* (`arXiv:2509.17957v1`).

## Main declarations

- `Papers.arxiv_2509_17957.expectedLogLikelihood`: expected log-likelihood under a candidate
  belief distribution.
- `Papers.arxiv_2509_17957.variationalFreeEnergy`: accuracy-complexity decomposition of
  variational free energy.
- `Papers.arxiv_2509_17957.jointVariationalFreeEnergy`: energy-entropy decomposition of
  variational free energy.
- `Papers.arxiv_2509_17957.expectedFreeEnergy`: expected free energy of a policy decomposing
  into epistemic and pragmatic value.
- `Papers.arxiv_2509_17957.motivatedObjective`: variational belief-updating objective balancing
  belief utility against Kullback–Leibler complexity.
- `Papers.arxiv_2509_17957.linearBeliefUtility`: linear combination of affective utility and
  weighted accuracy.
- `Papers.arxiv_2509_17957.linearAffectiveUtility`: linear affective utility functional.
- `Papers.arxiv_2509_17957.linearMotivatedObjective`: specialized motivated objective with linear
  affective utility.
- `Papers.arxiv_2509_17957.variationalFreeEnergy_eq_jointVariationalFreeEnergy`: equivalence of
  the accuracy-complexity and energy-entropy decompositions of variational free energy.
- `Papers.arxiv_2509_17957.motivatedObjective_recover_variationalFreeEnergy`: recovery of
  variational free energy for constant affective utility and unit weights.
- `Papers.arxiv_2509_17957.klDiv_antitone_of_isMaxOn_motivatedObjective`: monotone reduction in
  belief revision cost as conservatism increases.
- `Papers.arxiv_2509_17957.expectedLogLikelihood_monotone_of_isMaxOn`: monotone increase in
  expected log-likelihood as likelihood weighting increases.

## Source correspondence

- `main.tex` (`arXiv:2509.17957v1`):
  - Section 3: , ,
    , , , and special-case VFE
    recovery.
  - Appendix A:  and
    .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17957

open InformationTheory ProbabilityTheory

section Definitions

variable {S O Pol : Type*}

/-- Expected log-likelihood `\mathbb{E}_{q(s)}[\log \ell(s)] = \sum_{s \in S} q(s) \log \ell(s)`
of a candidate distribution `q` with respect to a likelihood vector `lik`. -/
noncomputable def expectedLogLikelihood [Fintype S] (q lik : S → ℝ) : ℝ :=
  ∑ s, q s * Real.log (lik s)

/-- Unfolding lemma for `expectedLogLikelihood`. -/
lemma expectedLogLikelihood_def [Fintype S] (q lik : S → ℝ) :
    expectedLogLikelihood q lik = ∑ s, q s * Real.log (lik s) := by
  rw [expectedLogLikelihood]

/-- Evaluation lemma for `expectedLogLikelihood`. -/
@[simp]
lemma expectedLogLikelihood_apply [Fintype S] (q lik : S → ℝ) :
    expectedLogLikelihood q lik = ∑ s, q s * Real.log (lik s) := by
  rw [expectedLogLikelihood]

/-- Accuracy-complexity form of variational free energy:
`F[q, o] = -\mathbb{E}_{q(s)}[\log p(o \mid s)] + D_{\mathrm{KL}}[q(s) \,\|\, p(s)]`. -/
noncomputable def variationalFreeEnergy [Fintype S] (q p lik : S → ℝ) : ℝ :=
  -expectedLogLikelihood q lik + discreteKLDiv q p

/-- Unfolding lemma for `variationalFreeEnergy`. -/
lemma variationalFreeEnergy_def [Fintype S] (q p lik : S → ℝ) :
    variationalFreeEnergy q p lik = -expectedLogLikelihood q lik + discreteKLDiv q p := by
  rw [variationalFreeEnergy]

/-- Evaluation lemma for `variationalFreeEnergy`. -/
@[simp]
lemma variationalFreeEnergy_apply [Fintype S] (q p lik : S → ℝ) :
    variationalFreeEnergy q p lik = -expectedLogLikelihood q lik + discreteKLDiv q p := by
  rw [variationalFreeEnergy]

/-- Energy-entropy form of variational free energy:
`F[q, o] = -\mathbb{E}_{q(s)}[\log p(s, o)] - H[q(s)]`, where
`H[q(s)] = \sum_{s \in S} (-q(s) \log q(s))` is Shannon entropy. -/
noncomputable def jointVariationalFreeEnergy [Fintype S] (q joint : S → ℝ) : ℝ :=
  -expectedLogLikelihood q joint - ∑ s, Real.negMulLog (q s)

/-- Unfolding lemma for `jointVariationalFreeEnergy`. -/
lemma jointVariationalFreeEnergy_def [Fintype S] (q joint : S → ℝ) :
    jointVariationalFreeEnergy q joint =
      -expectedLogLikelihood q joint - ∑ s, Real.negMulLog (q s) := by
  rw [jointVariationalFreeEnergy]

/-- Evaluation lemma for `jointVariationalFreeEnergy`. -/
@[simp]
lemma jointVariationalFreeEnergy_apply [Fintype S] (q joint : S → ℝ) :
    jointVariationalFreeEnergy q joint =
      -expectedLogLikelihood q joint - ∑ s, Real.negMulLog (q s) := by
  rw [jointVariationalFreeEnergy]

/-- Expected free energy `G(\pi)` of a policy `\pi`, decomposed into negative epistemic value
`-\mathbb{E}_{q(s, o \mid \pi)}[D_{\mathrm{KL}}[q(s \mid o, \pi) \,\|\, q(s \mid \pi)]]` and
negative pragmatic value `-\mathbb{E}_{q(o \mid \pi)}[\log \tilde{p}(o)]`. -/
noncomputable def expectedFreeEnergy [Fintype S] [Fintype O]
    (qJoint : Pol → S × O → ℝ) (qStateGivenObs : Pol → O → S → ℝ)
    (qState : Pol → S → ℝ) (qObs : Pol → O → ℝ) (prefObs : O → ℝ) (π : Pol) : ℝ :=
  -(∑ p : S × O, qJoint π p * discreteKLDiv (qStateGivenObs π p.2) (qState π)) -
    ∑ o : O, qObs π o * Real.log (prefObs o)

/-- Unfolding lemma for `expectedFreeEnergy`. -/
lemma expectedFreeEnergy_def [Fintype S] [Fintype O]
    (qJoint : Pol → S × O → ℝ) (qStateGivenObs : Pol → O → S → ℝ)
    (qState : Pol → S → ℝ) (qObs : Pol → O → ℝ) (prefObs : O → ℝ) (π : Pol) :
    expectedFreeEnergy qJoint qStateGivenObs qState qObs prefObs π =
      -(∑ p : S × O, qJoint π p * discreteKLDiv (qStateGivenObs π p.2) (qState π)) -
        ∑ o : O, qObs π o * Real.log (prefObs o) := by
  rw [expectedFreeEnergy]

/-- Evaluation lemma for `expectedFreeEnergy`. -/
@[simp]
lemma expectedFreeEnergy_apply [Fintype S] [Fintype O]
    (qJoint : Pol → S × O → ℝ) (qStateGivenObs : Pol → O → S → ℝ)
    (qState : Pol → S → ℝ) (qObs : Pol → O → ℝ) (prefObs : O → ℝ) (π : Pol) :
    expectedFreeEnergy qJoint qStateGivenObs qState qObs prefObs π =
      -(∑ p : S × O, qJoint π p * discreteKLDiv (qStateGivenObs π p.2) (qState π)) -
        ∑ o : O, qObs π o * Real.log (prefObs o) := by
  rw [expectedFreeEnergy]

/-- Motivated variational belief-updating objective:
`\mathcal{F}[q, o] = \mathcal{U}[q, o] - \lambda D_{\mathrm{KL}}[q \,\|\, p]`. -/
noncomputable def motivatedObjective [Fintype S]
    (util : (S → ℝ) → O → ℝ) (lam : ℝ) (q p : S → ℝ) (o : O) : ℝ :=
  util q o - lam * discreteKLDiv q p

/-- Unfolding lemma for `motivatedObjective`. -/
lemma motivatedObjective_def [Fintype S]
    (util : (S → ℝ) → O → ℝ) (lam : ℝ) (q p : S → ℝ) (o : O) :
    motivatedObjective util lam q p o = util q o - lam * discreteKLDiv q p := by
  rw [motivatedObjective]

/-- Evaluation lemma for `motivatedObjective`. -/
@[simp]
lemma motivatedObjective_apply [Fintype S]
    (util : (S → ℝ) → O → ℝ) (lam : ℝ) (q p : S → ℝ) (o : O) :
    motivatedObjective util lam q p o = util q o - lam * discreteKLDiv q p := by
  rw [motivatedObjective]

/-- Belief utility functional formed as a linear combination of an affective utility `U[q, o]`
and an `\alpha`-weighted expected log-likelihood accuracy term:
`\mathcal{U}[q, o] = U[q, o] + \alpha \mathbb{E}_{q(s)}[\log p(o \mid s)]`. -/
noncomputable def linearBeliefUtility [Fintype S]
    (affectiveUtil : (S → ℝ) → O → ℝ) (alpha : ℝ) (lik : O → S → ℝ)
    (q : S → ℝ) (o : O) : ℝ :=
  affectiveUtil q o + alpha * expectedLogLikelihood q (lik o)

/-- Unfolding lemma for `linearBeliefUtility`. -/
lemma linearBeliefUtility_def [Fintype S]
    (affectiveUtil : (S → ℝ) → O → ℝ) (alpha : ℝ) (lik : O → S → ℝ)
    (q : S → ℝ) (o : O) :
    linearBeliefUtility affectiveUtil alpha lik q o =
      affectiveUtil q o + alpha * expectedLogLikelihood q (lik o) := by
  rw [linearBeliefUtility]

/-- Evaluation lemma for `linearBeliefUtility`. -/
@[simp]
lemma linearBeliefUtility_apply [Fintype S]
    (affectiveUtil : (S → ℝ) → O → ℝ) (alpha : ℝ) (lik : O → S → ℝ)
    (q : S → ℝ) (o : O) :
    linearBeliefUtility affectiveUtil alpha lik q o =
      affectiveUtil q o + alpha * expectedLogLikelihood q (lik o) := by
  rw [linearBeliefUtility]

/-- Linear affective utility `U[q] = \sum_{s \in S} c_s q(s)` parameterized by state valences
`c : S → ℝ`. -/
def linearAffectiveUtility [Fintype S] (c q : S → ℝ) : ℝ :=
  ∑ s, c s * q s

/-- Unfolding lemma for `linearAffectiveUtility`. -/
lemma linearAffectiveUtility_def [Fintype S] (c q : S → ℝ) :
    linearAffectiveUtility c q = ∑ s, c s * q s := by
  rw [linearAffectiveUtility]

/-- Evaluation lemma for `linearAffectiveUtility`. -/
@[simp]
lemma linearAffectiveUtility_apply [Fintype S] (c q : S → ℝ) :
    linearAffectiveUtility c q = ∑ s, c s * q s := by
  rw [linearAffectiveUtility]

/-- Motivated variational objective specialized to linear affective utility:
`\mathcal{F}[q, o] = \sum_s c_s q(s) + \alpha \mathbb{E}_q[\log p(o \mid s)] -
\lambda D_{\mathrm{KL}}[q \,\|\, p]`. -/
noncomputable def linearMotivatedObjective [Fintype S]
    (c : S → ℝ) (alpha lam : ℝ) (q p lik : S → ℝ) : ℝ :=
  linearAffectiveUtility c q + alpha * expectedLogLikelihood q lik - lam * discreteKLDiv q p

/-- Unfolding lemma for `linearMotivatedObjective`. -/
lemma linearMotivatedObjective_def [Fintype S] (c : S → ℝ) (alpha lam : ℝ) (q p lik : S → ℝ) :
    linearMotivatedObjective c alpha lam q p lik =
      linearAffectiveUtility c q + alpha * expectedLogLikelihood q lik -
        lam * discreteKLDiv q p := by
  rw [linearMotivatedObjective]

/-- Evaluation lemma for `linearMotivatedObjective`. -/
@[simp]
lemma linearMotivatedObjective_apply [Fintype S] (c : S → ℝ) (alpha lam : ℝ) (q p lik : S → ℝ) :
    linearMotivatedObjective c alpha lam q p lik =
      linearAffectiveUtility c q + alpha * expectedLogLikelihood q lik -
        lam * discreteKLDiv q p := by
  rw [linearMotivatedObjective]

end Definitions

section Properties

variable {S O : Type*}

/-- For a probability distribution `q : S → ℝ`, `jointVariationalFreeEnergy` expresses the
entropy term via `InformationTheory.pmfShannonEntropyReal hp.toPMF`. -/
theorem jointVariationalFreeEnergy_eq_neg_expected_sub_pmfShannonEntropyReal [Fintype S]
    {q : S → ℝ} (hp : IsProbDist q) (joint : S → ℝ) :
    jointVariationalFreeEnergy q joint =
      -expectedLogLikelihood q joint - pmfShannonEntropyReal hp.toPMF := by
  rw [jointVariationalFreeEnergy_apply, pmfShannonEntropyReal_def]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hp.toReal_toPMF_apply]

/-- Equivalence of the accuracy-complexity and energy-entropy decompositions of variational free
energy when `joint s = lik s * p s` and `q` is supported on states with positive prior `p s` and
positive likelihood `lik s`. -/
theorem variationalFreeEnergy_eq_jointVariationalFreeEnergy [Fintype S]
    {q p lik joint : S → ℝ}
    (hjoint : ∀ s, joint s = lik s * p s)
    (hp : ∀ s, q s ≠ 0 → 0 < p s)
    (hlik : ∀ s, q s ≠ 0 → 0 < lik s) :
    variationalFreeEnergy q p lik = jointVariationalFreeEnergy q joint := by
  rw [variationalFreeEnergy_apply, jointVariationalFreeEnergy_apply,
    expectedLogLikelihood_apply, expectedLogLikelihood_apply, discreteKLDiv_eq_sum]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hq : q s = 0
  · simp [hq, Real.negMulLog]
  · have hps : p s ≠ 0 := (hp s hq).ne'
    have hls : lik s ≠ 0 := (hlik s hq).ne'
    have hlog_div : Real.log (q s / p s) = Real.log (q s) - Real.log (p s) :=
      Real.log_div hq hps
    have hlog_joint : Real.log (joint s) = Real.log (lik s) + Real.log (p s) := by
      rw [hjoint s, Real.log_mul hls hps]
    rw [hlog_div, hlog_joint, Real.negMulLog]
    ring

/-- Substituting `linearBeliefUtility` with linear affective utility `U[q, o] = \sum_s c_s q(s)`
into `motivatedObjective` yields `linearMotivatedObjective`. -/
theorem motivatedObjective_linearBeliefUtility_eq [Fintype S]
    (c : S → ℝ) (alpha lam : ℝ) (q p : S → ℝ) (lik : O → S → ℝ) (o : O) :
    motivatedObjective (linearBeliefUtility (fun q' _ ↦ linearAffectiveUtility c q') alpha lik)
      lam q p o = linearMotivatedObjective c alpha lam q p (lik o) := by
  rw [motivatedObjective_apply, linearBeliefUtility_apply, linearMotivatedObjective_apply]

/-- When affective utility is a constant `C` and `\alpha = \lambda = 1`, the motivated objective
recovers variational free energy up to sign and constant offset:
`\mathcal{F}[q, o] = C - F[q, o]`. -/
theorem motivatedObjective_recover_variationalFreeEnergy [Fintype S]
    (C : ℝ) (q p : S → ℝ) (lik : O → S → ℝ) (o : O) :
    motivatedObjective (linearBeliefUtility (fun _ _ ↦ C) 1 lik) 1 q p o =
      C - variationalFreeEnergy q p (lik o) := by
  rw [motivatedObjective_apply, linearBeliefUtility_apply, variationalFreeEnergy_apply]
  ring

/-- When affective utility vanishes (`C = 0`) and `\alpha = \lambda = 1`, maximizing
`motivatedObjective` coincides with minimizing `variationalFreeEnergy`. -/
theorem motivatedObjective_zero_recover_neg_variationalFreeEnergy [Fintype S]
    (q p : S → ℝ) (lik : O → S → ℝ) (o : O) :
    motivatedObjective (linearBeliefUtility (fun _ _ ↦ 0) 1 lik) 1 q p o =
      -variationalFreeEnergy q p (lik o) := by
  rw [motivatedObjective_recover_variationalFreeEnergy]
  ring

/-- Monotone comparative statics in conservatism `\lambda`: if `q₁` maximizes
`motivatedObjective util lam₁ · p o` over a set `Q` and `q₂` maximizes
`motivatedObjective util lam₂ · p o` over `Q` with `lam₁ < lam₂`, then the Kullback–Leibler
revision cost is antitone: `discreteKLDiv q₂ p ≤ discreteKLDiv q₁ p`. -/
theorem klDiv_antitone_of_isMaxOn_motivatedObjective [Fintype S]
    {Q : Set (S → ℝ)} {util : (S → ℝ) → O → ℝ} {p : S → ℝ} {o : O}
    {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂)
    {q₁ q₂ : S → ℝ} (hq₁Q : q₁ ∈ Q) (hq₂Q : q₂ ∈ Q)
    (hmax₁ : IsMaxOn (fun q ↦ motivatedObjective util lam₁ q p o) Q q₁)
    (hmax₂ : IsMaxOn (fun q ↦ motivatedObjective util lam₂ q p o) Q q₂) :
    discreteKLDiv q₂ p ≤ discreteKLDiv q₁ p := by
  have h1 : motivatedObjective util lam₁ q₂ p o ≤ motivatedObjective util lam₁ q₁ p o :=
    hmax₁ hq₂Q
  have h2 : motivatedObjective util lam₂ q₁ p o ≤ motivatedObjective util lam₂ q₂ p o :=
    hmax₂ hq₁Q
  simp only [motivatedObjective_apply] at h1 h2
  have hprod : 0 ≤ (lam₂ - lam₁) * (discreteKLDiv q₁ p - discreteKLDiv q₂ p) := by linarith
  have hdiff : 0 ≤ discreteKLDiv q₁ p - discreteKLDiv q₂ p :=
    nonneg_of_mul_nonneg_right hprod (sub_pos.mpr hlam)
  linarith

/-- Monotone comparative statics in likelihood weight `\alpha`: if `q₁` maximizes the objective
at `alpha₁` and `q₂` maximizes it at `alpha₂` over `Q` with `alpha₁ < alpha₂`, then expected
log-likelihood is monotone: `expectedLogLikelihood q₁ (lik o) ≤ expectedLogLikelihood q₂ (lik o)`.
-/
theorem expectedLogLikelihood_monotone_of_isMaxOn [Fintype S]
    {Q : Set (S → ℝ)} {affectiveUtil : (S → ℝ) → O → ℝ} {p : S → ℝ} {lik : O → S → ℝ} {o : O}
    {lam alpha₁ alpha₂ : ℝ} (halpha : alpha₁ < alpha₂)
    {q₁ q₂ : S → ℝ} (hq₁Q : q₁ ∈ Q) (hq₂Q : q₂ ∈ Q)
    (hmax₁ : IsMaxOn (fun q ↦ motivatedObjective
      (linearBeliefUtility affectiveUtil alpha₁ lik) lam q p o) Q q₁)
    (hmax₂ : IsMaxOn (fun q ↦ motivatedObjective
      (linearBeliefUtility affectiveUtil alpha₂ lik) lam q p o) Q q₂) :
    expectedLogLikelihood q₁ (lik o) ≤ expectedLogLikelihood q₂ (lik o) := by
  have h1 : motivatedObjective (linearBeliefUtility affectiveUtil alpha₁ lik) lam q₂ p o ≤
      motivatedObjective (linearBeliefUtility affectiveUtil alpha₁ lik) lam q₁ p o :=
    hmax₁ hq₂Q
  have h2 : motivatedObjective (linearBeliefUtility affectiveUtil alpha₂ lik) lam q₁ p o ≤
      motivatedObjective (linearBeliefUtility affectiveUtil alpha₂ lik) lam q₂ p o :=
    hmax₂ hq₁Q
  simp only [motivatedObjective_apply, linearBeliefUtility_apply] at h1 h2
  have hprod : 0 ≤ (alpha₂ - alpha₁) *
      (expectedLogLikelihood q₂ (lik o) - expectedLogLikelihood q₁ (lik o)) := by linarith
  have hdiff : 0 ≤ expectedLogLikelihood q₂ (lik o) - expectedLogLikelihood q₁ (lik o) :=
    nonneg_of_mul_nonneg_right hprod (sub_pos.mpr halpha)
  linarith

end Properties

end Papers.arxiv_2509_17957

end
