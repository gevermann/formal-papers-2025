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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2509_17957.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Analytical Optimal Variational Posterior for Linear Affective Utility

Formalizes Appendix A and the Bayes-recovery and
infinite-conservatism regimes of Section 3 of David Hyland and Mahault
Albarracin, *On the Variational Costs of Changing Our Minds* (`arXiv:2509.17957v1`).

## Main declarations

- `Papers.arxiv_2509_17957.boltzmannWeight`: unnormalized Gibbs/Boltzmann weight for each
  latent state.
- `Papers.arxiv_2509_17957.partitionFunction`: normalizing partition function `Z(o)`.
- `Papers.arxiv_2509_17957.optimalPosterior`: closed-form optimal variational posterior
  `q^\star(s)`.
- `Papers.arxiv_2509_17957.lagrangian`: simplex-constrained augmented Lagrangian
  `\mathcal{L}(q, o, \eta)`.
- `Papers.arxiv_2509_17957.optimalPosterior_eq_explicit_of_pos`: closed-form expression for
  `q^\star(s)` on full-support priors and likelihoods.
- `Papers.arxiv_2509_17957.isProbDist_optimalPosterior`: verification that `q^\star` lies on
  the probability simplex.
- `Papers.arxiv_2509_17957.hasDerivAt_lagrangian_update`: partial derivative of `lagrangian` with
  respect to coordinate `q(s)` (Appendix A, Eq. 9).
- `Papers.arxiv_2509_17957.lagrangian_stationarity_optimalPosterior`: first-order stationarity
  of the augmented Lagrangian `lagrangian` at `q^\star` via `HasDerivAt` and `deriv`.
- `Papers.arxiv_2509_17957.eq_optimalPosterior_of_lagrangian_stationarity`: derivation of
  `q^\star` and Lagrange multiplier `\eta` from `lagrangian` stationarity on the simplex.
- `Papers.arxiv_2509_17957.linearMotivatedObjective_eq_log_partition_sub_klDiv`: exact
  variational identity
  `\mathcal{F}[q, o] = \lambda \log Z(o) - \lambda D_{\mathrm{KL}}[q \,\|\, q^\star]`.
- `Papers.arxiv_2509_17957.linearMotivatedObjective_le_optimalPosterior`: global simplex
  optimality of `q^\star`.
- `Papers.arxiv_2509_17957.linearMotivatedObjective_eq_optimalPosterior_iff`: strict uniqueness
  of the global maximizer `q^\star` on the probability simplex.
- `Papers.arxiv_2509_17957.optimalPosterior_eq_bayes_of_const_valence`: recovery of exact
  Bayes' rule under constant valence and `\alpha = \lambda > 0`.
- `Papers.arxiv_2509_17957.tendsto_optimalPosterior_atTop`: convergence `q^\star_\lambda \to p`
  as conservatism `\lambda \to +\infty`.

## Source correspondence

- `main.tex` (`arXiv:2509.17957v1`):
  - Section 3: `\lambda \to \infty` limit and Bayesian special case.
  - Appendix A: augmented Lagrangian (Eq. 8), stationarity (Eqs. 9–11),
    partition function `Z(o)` (Eq. 12), and closed-form optimal posterior (Eq. 13).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17957

open Filter InformationTheory ProbabilityTheory Topology

section Definitions

variable {S : Type*}

/-- Unnormalized Boltzmann weight `p(s) \exp(\lambda^{-1}(c_s + \alpha \log \ell(s)))`, guarded
so that states with zero prior (`p s = 0`) or zero likelihood under positive accuracy weight
(`0 < alpha ∧ lik s = 0`) receive weight `0`. -/
noncomputable def boltzmannWeight (p lik c : S → ℝ) (alpha lam : ℝ) (s : S) : ℝ :=
  if p s = 0 ∨ (0 < alpha ∧ lik s = 0) then 0
  else p s * Real.exp ((c s + alpha * Real.log (lik s)) / lam)

/-- Unfolding lemma for `boltzmannWeight`. -/
lemma boltzmannWeight_def (p lik c : S → ℝ) (alpha lam : ℝ) (s : S) :
    boltzmannWeight p lik c alpha lam s =
      if p s = 0 ∨ (0 < alpha ∧ lik s = 0) then 0
      else p s * Real.exp ((c s + alpha * Real.log (lik s)) / lam) := by
  rw [boltzmannWeight]

/-- Normalizing partition function `Z(o) = \sum_{s' \in S} w(s')`. -/
noncomputable def partitionFunction [Fintype S] (p lik c : S → ℝ) (alpha lam : ℝ) : ℝ :=
  ∑ s, boltzmannWeight p lik c alpha lam s

/-- Unfolding lemma for `partitionFunction`. -/
lemma partitionFunction_def [Fintype S] (p lik c : S → ℝ) (alpha lam : ℝ) :
    partitionFunction p lik c alpha lam = ∑ s, boltzmannWeight p lik c alpha lam s := by
  rw [partitionFunction]

/-- Closed-form optimal variational posterior `q^\star(s) = w(s) / Z(o)` for linear affective
utility. -/
noncomputable def optimalPosterior [Fintype S] (p lik c : S → ℝ) (alpha lam : ℝ) (s : S) : ℝ :=
  boltzmannWeight p lik c alpha lam s / partitionFunction p lik c alpha lam

/-- Unfolding lemma for `optimalPosterior`. -/
lemma optimalPosterior_def [Fintype S] (p lik c : S → ℝ) (alpha lam : ℝ) (s : S) :
    optimalPosterior p lik c alpha lam s =
      boltzmannWeight p lik c alpha lam s / partitionFunction p lik c alpha lam := by
  rw [optimalPosterior]

/-- Augmented Lagrangian `\mathcal{L}(q, o, \eta)` for maximizing `linearMotivatedObjective`
subject to the normalization constraint `\sum_{s \in S} q(s) = 1`. -/
noncomputable def lagrangian [Fintype S]
    (c : S → ℝ) (alpha lam : ℝ) (q p lik : S → ℝ) (eta : ℝ) : ℝ :=
  linearMotivatedObjective c alpha lam q p lik + eta * (1 - ∑ s, q s)

/-- Unfolding lemma for `lagrangian`. -/
lemma lagrangian_def [Fintype S] (c : S → ℝ) (alpha lam : ℝ) (q p lik : S → ℝ) (eta : ℝ) :
    lagrangian c alpha lam q p lik eta =
      linearMotivatedObjective c alpha lam q p lik + eta * (1 - ∑ s, q s) := by
  rw [lagrangian]

end Definitions

section AnalyticalSolution

variable {S : Type*}

/-- On states with strictly positive prior and likelihood, `boltzmannWeight` simplifies directly to
`p s * Real.exp ((c s + alpha * Real.log (lik s)) / lam)`. -/
lemma boltzmannWeight_of_pos {p lik : S → ℝ} (c : S → ℝ) (alpha lam : ℝ) {s : S}
    (hp : 0 < p s) (hlik : 0 < lik s) :
    boltzmannWeight p lik c alpha lam s =
      p s * Real.exp ((c s + alpha * Real.log (lik s)) / lam) := by
  rw [boltzmannWeight_def]
  split_ifs with h
  · exfalso
    rcases h with hp0 | ⟨_, hl0⟩
    · exact hp.ne' hp0
    · exact hlik.ne' hl0
  · rfl

/-- Nonnegativity of `boltzmannWeight` whenever `0 ≤ p s`. -/
lemma boltzmannWeight_nonneg {p : S → ℝ} (lik c : S → ℝ) (alpha lam : ℝ) {s : S}
    (hp : 0 ≤ p s) :
    0 ≤ boltzmannWeight p lik c alpha lam s := by
  rw [boltzmannWeight_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg hp (Real.exp_pos _).le

/-- Positivity characterization of `boltzmannWeight` when `0 ≤ p s` and `0 ≤ lik s`. -/
lemma boltzmannWeight_pos_iff {p lik : S → ℝ} (c : S → ℝ) (alpha lam : ℝ) {s : S}
    (hp : 0 ≤ p s) (hlik : 0 ≤ lik s) :
    0 < boltzmannWeight p lik c alpha lam s ↔ 0 < p s ∧ (alpha ≤ 0 ∨ 0 < lik s) := by
  rw [boltzmannWeight_def]
  split_ifs with hzero
  · simp only [lt_irrefl, false_iff, not_and_or, not_lt, not_or, not_le]
    rcases hzero with hp0 | ⟨ha, hl0⟩
    · exact Or.inl (hp0 ▸ le_rfl)
    · exact Or.inr ⟨ha, hl0 ▸ le_rfl⟩
  · push Not at hzero
    rcases hzero with ⟨hpne, hcond⟩
    have hppos : 0 < p s := lt_of_le_of_ne hp (Ne.symm hpne)
    refine ⟨fun _ ↦ ⟨hppos, ?_⟩, fun _ ↦ mul_pos hppos (Real.exp_pos _)⟩
    by_cases ha : alpha ≤ 0
    · exact Or.inl ha
    · push Not at ha
      exact Or.inr (lt_of_le_of_ne hlik (Ne.symm (hcond ha)))

/-- On full-support priors and likelihoods, `optimalPosterior` equals the explicit ratio in
Equation (13). -/
theorem optimalPosterior_eq_explicit_of_pos [Fintype S]
    {p lik : S → ℝ} (c : S → ℝ) (alpha lam : ℝ)
    (hp : ∀ s, 0 < p s) (hlik : ∀ s, 0 < lik s) (s : S) :
    optimalPosterior p lik c alpha lam s =
      p s * Real.exp (lam⁻¹ * (c s + alpha * Real.log (lik s))) /
        ∑ s', p s' * Real.exp (lam⁻¹ * (c s' + alpha * Real.log (lik s'))) := by
  rw [optimalPosterior_def, partitionFunction_def,
    boltzmannWeight_of_pos c alpha lam (hp s) (hlik s)]
  have hden : (∑ s', boltzmannWeight p lik c alpha lam s') =
      ∑ s', p s' * Real.exp (lam⁻¹ * (c s' + alpha * Real.log (lik s'))) :=
    Finset.sum_congr rfl fun s' _ ↦ by
      rw [boltzmannWeight_of_pos c alpha lam (hp s') (hlik s'), div_eq_inv_mul]
  rw [hden]
  ring_nf

/-- The optimal posterior `q^\star` defines a probability distribution on `S` whenever `p` is
nonnegative and `partitionFunction p lik c alpha lam > 0`. -/
theorem isProbDist_optimalPosterior [Fintype S]
    {p lik : S → ℝ} (c : S → ℝ) (alpha lam : ℝ)
    (hp : ∀ s, 0 ≤ p s) (hZ : 0 < partitionFunction p lik c alpha lam) :
    IsProbDist (optimalPosterior p lik c alpha lam) := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [optimalPosterior_def]
    exact div_nonneg (boltzmannWeight_nonneg lik c alpha lam (hp s)) hZ.le
  · simp only [optimalPosterior_def]
    rw [← Finset.sum_div, ← partitionFunction_def, div_self hZ.ne']

/-- Bridge to `Finset.softmax`: on full-support priors and likelihoods, `optimalPosterior`
coincides with `Finset.univ.softmax` of the effective log-potential
`\log p(s) + \lambda^{-1}(c_s + \alpha \log \ell(s))`. -/
theorem optimalPosterior_eq_softmax_of_pos [Fintype S]
    {p lik : S → ℝ} (c : S → ℝ) (alpha lam : ℝ)
    (hp : ∀ s, 0 < p s) (hlik : ∀ s, 0 < lik s) :
    optimalPosterior p lik c alpha lam =
      Finset.univ.softmax (fun s ↦ Real.log (p s) + (c s + alpha * Real.log (lik s)) / lam) := by
  ext s
  rw [optimalPosterior_def, partitionFunction_def, Finset.softmax_apply,
    boltzmannWeight_of_pos c alpha lam (hp s) (hlik s)]
  have hexp : ∀ s', Real.exp (Real.log (p s') + (c s' + alpha * Real.log (lik s')) / lam) =
      p s' * Real.exp ((c s' + alpha * Real.log (lik s')) / lam) := fun s' ↦ by
    rw [Real.exp_add, Real.exp_log (hp s')]
  rw [hexp s]
  congr 1
  exact Finset.sum_congr rfl fun s' _ ↦ by
    rw [boltzmannWeight_of_pos c alpha lam (hp s') (hlik s'), hexp s']

/-- Partial derivative of the augmented Lagrangian `lagrangian` with respect to coordinate `q(s)`
(Appendix A, Eq. 9): for `0 < q s` and `0 < p s`, the coordinate perturbation
`t ↦ lagrangian c alpha lam (Function.update q s t) p lik eta` has derivative
`c s + alpha * Real.log (lik s) - lam * (1 + Real.log (q s / p s)) - eta` at `q s`. -/
theorem hasDerivAt_lagrangian_update [Fintype S] [DecidableEq S]
    (c : S → ℝ) (alpha lam : ℝ) {q p : S → ℝ} (lik : S → ℝ) (eta : ℝ)
    {s : S} (hq : 0 < q s) (hp : 0 < p s) :
    HasDerivAt
      (fun t ↦ lagrangian c alpha lam (Function.update q s t) p lik eta)
      (c s + alpha * Real.log (lik s) - lam * (1 + Real.log (q s / p s)) - eta)
      (q s) := by
  let rest : ℝ :=
    (∑ s' ∈ Finset.univ.erase s, c s' * q s') +
      alpha * (∑ s' ∈ Finset.univ.erase s, q s' * Real.log (lik s')) -
      lam * (∑ s' ∈ Finset.univ.erase s, q s' * Real.log (q s' / p s')) +
      eta * (1 - ∑ s' ∈ Finset.univ.erase s, q s')
  have hdecomp : (fun t : ℝ ↦ lagrangian c alpha lam (Function.update q s t) p lik eta) =
      fun t : ℝ ↦
        (c s + alpha * Real.log (lik s) - eta) * t - lam * (t * Real.log (t / p s)) + rest := by
    funext t
    rw [lagrangian_def, linearMotivatedObjective_def, linearAffectiveUtility_def,
      expectedLogLikelihood_def, discreteKLDiv_eq_sum]
    have h1 : (∑ s', c s' * Function.update q s t s') =
        c s * t + ∑ s' ∈ Finset.univ.erase s, c s' * q s' := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun s' hs' ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hs').1]
    have h2 : (∑ s', Function.update q s t s' * Real.log (lik s')) =
        t * Real.log (lik s) + ∑ s' ∈ Finset.univ.erase s, q s' * Real.log (lik s') := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun s' hs' ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hs').1]
    have h3 : (∑ s', Function.update q s t s' * Real.log (Function.update q s t s' / p s')) =
        t * Real.log (t / p s) +
          ∑ s' ∈ Finset.univ.erase s, q s' * Real.log (q s' / p s') := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun s' hs' ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hs').1]
    have h4 : (∑ s', Function.update q s t s') = t + ∑ s' ∈ Finset.univ.erase s, q s' := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun s' hs' ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hs').1]
    rw [h1, h2, h3, h4]
    dsimp only [rest]
    ring
  rw [hdecomp]
  have hlin : HasDerivAt (fun t : ℝ ↦ (c s + alpha * Real.log (lik s) - eta) * t)
      (c s + alpha * Real.log (lik s) - eta) (q s) := by
    simpa using (hasDerivAt_id (q s)).const_mul (c s + alpha * Real.log (lik s) - eta)
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / p s) (1 / p s) (q s) := by
    simpa using (hasDerivAt_id (q s)).div_const (p s)
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t / p s)) ((1 / p s) / (q s / p s)) (q s) :=
    hdiv.log (div_pos hq hp).ne'
  have hmul_id : HasDerivAt (fun t : ℝ ↦ t * Real.log (t / p s))
      (1 * Real.log (q s / p s) + q s * ((1 / p s) / (q s / p s))) (q s) :=
    (hasDerivAt_id (q s)).mul hlog
  have hmul_eq : 1 * Real.log (q s / p s) + q s * ((1 / p s) / (q s / p s)) =
      1 + Real.log (q s / p s) := by
    field_simp [hq.ne', hp.ne']
    ring
  rw [hmul_eq] at hmul_id
  have hkl : HasDerivAt (fun t : ℝ ↦ lam * (t * Real.log (t / p s)))
      (lam * (1 + Real.log (q s / p s))) (q s) :=
    hmul_id.const_mul lam
  have htot := (hlin.sub hkl).add (hasDerivAt_const (q s) rest)
  have hderiv_eq : (c s + alpha * Real.log (lik s) - eta) -
      lam * (1 + Real.log (q s / p s)) + 0 =
      c s + alpha * Real.log (lik s) - lam * (1 + Real.log (q s / p s)) - eta := by ring
  rw [hderiv_eq] at htot
  exact htot

/-- Coordinate partial derivative `deriv` of `lagrangian` with respect to `q(s)`
(Appendix A, Eq. 9). -/
theorem deriv_lagrangian_update [Fintype S] [DecidableEq S]
    (c : S → ℝ) (alpha lam : ℝ) {q p : S → ℝ} (lik : S → ℝ) (eta : ℝ)
    {s : S} (hq : 0 < q s) (hp : 0 < p s) :
    deriv (fun t ↦ lagrangian c alpha lam (Function.update q s t) p lik eta) (q s) =
      c s + alpha * Real.log (lik s) - lam * (1 + Real.log (q s / p s)) - eta :=
  (hasDerivAt_lagrangian_update c alpha lam lik eta hq hp).deriv

/-- First-order stationarity of the augmented Lagrangian (Appendix A, Eqs. 8–10):
for `\lambda \ne 0`, `Z > 0`, and positive `p(s), \ell(s) > 0`, setting
`\eta = \lambda (\log Z - 1)` yields `\partial \mathcal{L} / \partial q(s) = 0` at `q^\star`
(via `HasDerivAt` and `deriv` of `lagrangian`), as well as the exponentiated form and explicit
stationarity identity. -/
theorem lagrangian_stationarity_optimalPosterior [Fintype S] [DecidableEq S]
    {p lik : S → ℝ} (c : S → ℝ) {alpha lam : ℝ} (hlam : lam ≠ 0)
    (hZ : 0 < partitionFunction p lik c alpha lam)
    {s : S} (hp : 0 < p s) (hlik : 0 < lik s) :
    let qStar := optimalPosterior p lik c alpha lam
    let eta := lam * (Real.log (partitionFunction p lik c alpha lam) - 1)
    HasDerivAt (fun t ↦ lagrangian c alpha lam (Function.update qStar s t) p lik eta)
        0 (qStar s) ∧
      deriv (fun t ↦ lagrangian c alpha lam (Function.update qStar s t) p lik eta)
        (qStar s) = 0 ∧
      qStar s = p s * Real.exp ((c s + alpha * Real.log (lik s) - eta) / lam - 1) ∧
      c s + alpha * Real.log (lik s) - lam * (1 + Real.log (qStar s / p s)) - eta = 0 := by
  intro qStar eta
  have hq : qStar s =
      p s * Real.exp ((c s + alpha * Real.log (lik s)) / lam) /
        partitionFunction p lik c alpha lam := by
    dsimp only [qStar]
    rw [optimalPosterior_def, boltzmannWeight_of_pos c alpha lam hp hlik]
  have hq_pos : 0 < qStar s := by
    rw [hq]
    exact div_pos (mul_pos hp (Real.exp_pos _)) hZ
  have hratio : qStar s / p s =
      Real.exp ((c s + alpha * Real.log (lik s)) / lam) /
        partitionFunction p lik c alpha lam := by
    rw [hq, mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  have hlog : Real.log (qStar s / p s) =
      (c s + alpha * Real.log (lik s)) / lam -
        Real.log (partitionFunction p lik c alpha lam) := by
    rw [hratio, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hstat_rhs : c s + alpha * Real.log (lik s) - lam * (1 + Real.log (qStar s / p s)) - eta =
      0 := by
    rw [hlog]
    dsimp only [eta]
    field_simp [hlam]
    ring
  have hderiv : HasDerivAt
      (fun t ↦ lagrangian c alpha lam (Function.update qStar s t) p lik eta) 0 (qStar s) := by
    have h := hasDerivAt_lagrangian_update c alpha lam lik eta hq_pos hp
    rwa [hstat_rhs] at h
  refine ⟨hderiv, hderiv.deriv, ?_, hstat_rhs⟩
  have hexp_arg : (c s + alpha * Real.log (lik s) - eta) / lam - 1 =
      (c s + alpha * Real.log (lik s)) / lam -
        Real.log (partitionFunction p lik c alpha lam) := by
    dsimp only [eta]
    field_simp [hlam]
    ring
  rw [hq, hexp_arg, Real.exp_sub, Real.exp_log hZ, mul_div_assoc]

/-- Derivation of the closed-form optimal posterior from augmented Lagrangian stationarity
(Appendix A, Eqs. 9–13): if a normalized full-support distribution `q` and Lagrange multiplier
`eta` satisfy `\partial \mathcal{L} / \partial q(s) = 0` at every `s \in S` for `\lambda \ne 0`,
then `\eta = \lambda (\log Z - 1)` and `q = optimalPosterior p lik c alpha lam`. -/
theorem eq_optimalPosterior_of_lagrangian_stationarity [Fintype S] [DecidableEq S]
    {p lik q : S → ℝ} (c : S → ℝ) {alpha lam : ℝ} (hlam : lam ≠ 0)
    (hp : ∀ s, 0 < p s) (hlik : ∀ s, 0 < lik s)
    (hq : ∀ s, 0 < q s) (hq_sum : ∑ s, q s = 1) {eta : ℝ}
    (hstat : ∀ s, HasDerivAt
      (fun t ↦ lagrangian c alpha lam (Function.update q s t) p lik eta) 0 (q s)) :
    eta = lam * (Real.log (partitionFunction p lik c alpha lam) - 1) ∧
      q = optimalPosterior p lik c alpha lam := by
  have hq_exp : ∀ s, q s = boltzmannWeight p lik c alpha lam s * Real.exp (-eta / lam - 1) := by
    intro s
    have hd := (hstat s).unique (hasDerivAt_lagrangian_update c alpha lam lik eta (hq s) (hp s))
    have hlog : Real.log (q s / p s) =
        (c s + alpha * Real.log (lik s)) / lam + (-eta / lam - 1) := by
      have hmul : lam * Real.log (q s / p s) =
          c s + alpha * Real.log (lik s) - lam - eta := by linarith
      have hdiv := congrArg (· / lam) hmul
      rw [mul_div_cancel_left₀ _ hlam] at hdiv
      rw [hdiv]
      field_simp [hlam]
      ring
    have hratio : q s / p s = Real.exp ((c s + alpha * Real.log (lik s)) / lam) *
        Real.exp (-eta / lam - 1) := by
      rw [← Real.exp_log (div_pos (hq s) (hp s)), hlog, Real.exp_add]
    rw [boltzmannWeight_of_pos c alpha lam (hp s) (hlik s)]
    have hq_eq : q s = p s * (q s / p s) := (mul_div_cancel₀ _ (hp s).ne').symm
    rw [hq_eq, hratio, mul_assoc]
  have hsum_eq : 1 = partitionFunction p lik c alpha lam * Real.exp (-eta / lam - 1) := by
    calc
      (1 : ℝ) = ∑ s, q s := hq_sum.symm
      _ = ∑ s, boltzmannWeight p lik c alpha lam s * Real.exp (-eta / lam - 1) :=
        Finset.sum_congr rfl fun s _ ↦ hq_exp s
      _ = (∑ s, boltzmannWeight p lik c alpha lam s) * Real.exp (-eta / lam - 1) :=
        (Finset.sum_mul _ _ _).symm
      _ = partitionFunction p lik c alpha lam * Real.exp (-eta / lam - 1) := by
        rw [partitionFunction_def]
  have hZ_pos : 0 < partitionFunction p lik c alpha lam := by
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ partitionFunction p lik c alpha lam := by
      rw [partitionFunction_def]
      exact Finset.sum_nonneg fun s _ ↦ boltzmannWeight_nonneg lik c alpha lam (hp s).le
    have hZ0 : partitionFunction p lik c alpha lam = 0 := le_antisymm hle hnonneg
    rw [hZ0, zero_mul] at hsum_eq
    exact one_ne_zero hsum_eq
  have hexp_inv : Real.exp (-eta / lam - 1) = (partitionFunction p lik c alpha lam)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right hsum_eq.symm
  have heta : eta = lam * (Real.log (partitionFunction p lik c alpha lam) - 1) := by
    have hlog_eq := congrArg Real.log hexp_inv
    rw [Real.log_exp, Real.log_inv] at hlog_eq
    have hmul := congrArg (lam * ·) hlog_eq
    have hlhs : lam * (-eta / lam - 1) = -eta - lam := by
      field_simp [hlam]
    linarith
  refine ⟨heta, ?_⟩
  ext s
  rw [hq_exp s, hexp_inv, optimalPosterior_def, div_eq_mul_inv]

/-- Exact variational decomposition identity for linear affective utility: for every normalized
distribution `q` supported on `{s | boltzmannWeight p lik c alpha lam s ≠ 0}`,
`\mathcal{F}_{\mathrm{lin}}[q, o] = \lambda \log Z(o) - \lambda D_{\mathrm{KL}}[q \,\|\, q^\star]`.
-/
theorem linearMotivatedObjective_eq_log_partition_sub_klDiv [Fintype S]
    {p lik q : S → ℝ} (c : S → ℝ) {alpha lam : ℝ} (hlam : lam ≠ 0)
    (hp : ∀ s, 0 ≤ p s) (hlik : ∀ s, 0 ≤ lik s)
    (hZ : 0 < partitionFunction p lik c alpha lam)
    (hq_sum : ∑ s, q s = 1)
    (hq_supp : ∀ s, boltzmannWeight p lik c alpha lam s = 0 → q s = 0) :
    linearMotivatedObjective c alpha lam q p lik =
      lam * Real.log (partitionFunction p lik c alpha lam) -
        lam * discreteKLDiv q (optimalPosterior p lik c alpha lam) := by
  set Z := partitionFunction p lik c alpha lam
  set qStar := optimalPosterior p lik c alpha lam
  rw [linearMotivatedObjective_def, linearAffectiveUtility_def, expectedLogLikelihood_def,
    discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  have hlogZ : lam * Real.log Z = ∑ s, q s * (lam * Real.log Z) := by
    rw [← Finset.sum_mul, hq_sum, one_mul]
  rw [hlogZ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  symm
  rw [← Finset.sum_sub_distrib]
  symm
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hqs : q s = 0
  · simp [hqs]
  · have hw_ne : boltzmannWeight p lik c alpha lam s ≠ 0 := mt (hq_supp s) hqs
    have hw_pos : 0 < boltzmannWeight p lik c alpha lam s :=
      lt_of_le_of_ne (boltzmannWeight_nonneg lik c alpha lam (hp s)) (Ne.symm hw_ne)
    obtain ⟨hps_pos, hlik_cond⟩ := (boltzmannWeight_pos_iff c alpha lam (hp s) (hlik s)).mp hw_pos
    have hw_eq : boltzmannWeight p lik c alpha lam s =
        p s * Real.exp ((c s + alpha * Real.log (lik s)) / lam) := by
      rw [boltzmannWeight_def]
      split_ifs with h
      · exfalso
        rcases h with hp0 | ⟨ha, hl0⟩
        · exact hps_pos.ne' hp0
        · rcases hlik_cond with hale | hlpos
          · exact not_lt_of_ge hale ha
          · exact hlpos.ne' hl0
      · rfl
    have hqStar_pos : 0 < qStar s := div_pos hw_pos hZ
    have hlog_qp : Real.log (q s / p s) = Real.log (q s) - Real.log (p s) :=
      Real.log_div hqs hps_pos.ne'
    have hlog_qqStar : Real.log (q s / qStar s) =
        Real.log (q s) -
          (Real.log (p s) + (c s + alpha * Real.log (lik s)) / lam - Real.log Z) := by
      rw [Real.log_div hqs hqStar_pos.ne']
      have hlog_qStar : Real.log (qStar s) =
          Real.log (p s) + (c s + alpha * Real.log (lik s)) / lam - Real.log Z := by
        change Real.log (boltzmannWeight p lik c alpha lam s / Z) = _
        rw [hw_eq, Real.log_div (mul_pos hps_pos (Real.exp_pos _)).ne' hZ.ne',
          Real.log_mul hps_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [hlog_qStar]
    rw [hlog_qp, hlog_qqStar]
    field_simp [hlam]
    ring

/-- Global optimality of `q^\star` on the probability simplex: for `\lambda > 0`, every
probability distribution `q` supported on `{s | boltzmannWeight p lik c alpha lam s ≠ 0}`
satisfies `\mathcal{F}_{\mathrm{lin}}[q, o] \le \mathcal{F}_{\mathrm{lin}}[q^\star, o]`. -/
theorem linearMotivatedObjective_le_optimalPosterior [Fintype S]
    {p lik q : S → ℝ} (c : S → ℝ) {alpha lam : ℝ} (hlam : 0 < lam)
    (hp : ∀ s, 0 ≤ p s) (hlik : ∀ s, 0 ≤ lik s)
    (hZ : 0 < partitionFunction p lik c alpha lam)
    (hq : IsProbDist q)
    (hq_supp : ∀ s, boltzmannWeight p lik c alpha lam s = 0 → q s = 0) :
    linearMotivatedObjective c alpha lam q p lik ≤
      linearMotivatedObjective c alpha lam (optimalPosterior p lik c alpha lam) p lik := by
  have hqStar_dist := isProbDist_optimalPosterior c alpha lam hp hZ
  have hqStar_supp : ∀ s, boltzmannWeight p lik c alpha lam s = 0 →
      optimalPosterior p lik c alpha lam s = 0 := fun s hs ↦ by
    rw [optimalPosterior_def, hs, zero_div]
  rw [linearMotivatedObjective_eq_log_partition_sub_klDiv c hlam.ne' hp hlik hZ
        hq.sum_eq_one hq_supp,
      linearMotivatedObjective_eq_log_partition_sub_klDiv c hlam.ne' hp hlik hZ
        hqStar_dist.sum_eq_one hqStar_supp,
      discreteKLDiv_self, mul_zero, sub_zero, sub_le_self_iff]
  refine mul_nonneg hlam.le (discreteKLDiv_nonneg hq.nonneg hqStar_dist.nonneg
    hq.sum_eq_one hqStar_dist.sum_eq_one fun s hs ↦ ?_)
  rw [optimalPosterior_def, div_eq_zero_iff] at hs
  rcases hs with hw0 | hZ0
  · exact hq_supp s hw0
  · exact absurd hZ0 hZ.ne'

private lemma eq_of_discreteKLDiv_eq_zero [Fintype S] {q r : S → ℝ}
    (hq : IsProbDist q) (hr : IsProbDist r)
    (hsupp : ∀ s, r s = 0 → q s = 0) (hkl : discreteKLDiv q r = 0) :
    q = r := by
  have hsum0 : ∑ s, (q s * Real.log (q s / r s) - (q s - r s)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum,
      hkl, hq.sum_eq_one, hr.sum_eq_one]
    ring
  have hterm0 : ∀ s ∈ (Finset.univ : Finset S),
      q s * Real.log (q s / r s) - (q s - r s) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ ?_).mp hsum0
    by_cases hqs : q s = 0
    · simp [hqs, hr.nonneg s]
    · have hq_pos : 0 < q s := lt_of_le_of_ne (hq.nonneg s) (Ne.symm hqs)
      have hr_pos : 0 < r s := lt_of_le_of_ne (hr.nonneg s) (Ne.symm (mt (hsupp s) hqs))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr_pos hq_pos)
      rw [show Real.log (r s / q s) = -Real.log (q s / r s) by
        rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have hsimp : q s * (r s / q s - 1) = r s - q s := by field_simp [hq_pos.ne']
      linarith
  ext s
  have hs0 := hterm0 s (Finset.mem_univ s)
  by_cases hqs : q s = 0
  · simp only [hqs, zero_mul, zero_sub, neg_eq_zero] at hs0
    rw [hqs, hs0]
  · have hq_pos : 0 < q s := lt_of_le_of_ne (hq.nonneg s) (Ne.symm hqs)
    have hr_pos : 0 < r s := lt_of_le_of_ne (hr.nonneg s) (Ne.symm (mt (hsupp s) hqs))
    have hratio_pos : 0 < r s / q s := div_pos hr_pos hq_pos
    have hlog_eq : Real.log (r s / q s) = r s / q s - 1 := by
      have hinv : Real.log (r s / q s) = -Real.log (q s / r s) := by
        rw [← inv_div, Real.log_inv]
      have hmul : q s * Real.log (r s / q s) = q s * (r s / q s - 1) := by
        rw [hinv]
        have hsimp : q s * (r s / q s - 1) = r s - q s := by field_simp [hq_pos.ne']
        linarith
      exact mul_left_cancel₀ hq_pos.ne' hmul
    by_contra hne
    have hratio_ne : r s / q s ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hq_pos.ne').mp h1).symm
    have hlt := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
    linarith

/-- Strict uniqueness of the global maximizer `q^\star` on the probability simplex: for
`\lambda > 0`, a supported probability distribution `q` achieves
`\mathcal{F}_{\mathrm{lin}}[q^\star, o]` if and only if `q = q^\star`. -/
theorem linearMotivatedObjective_eq_optimalPosterior_iff [Fintype S]
    {p lik q : S → ℝ} (c : S → ℝ) {alpha lam : ℝ} (hlam : 0 < lam)
    (hp : ∀ s, 0 ≤ p s) (hlik : ∀ s, 0 ≤ lik s)
    (hZ : 0 < partitionFunction p lik c alpha lam)
    (hq : IsProbDist q)
    (hq_supp : ∀ s, boltzmannWeight p lik c alpha lam s = 0 → q s = 0) :
    linearMotivatedObjective c alpha lam q p lik =
        linearMotivatedObjective c alpha lam (optimalPosterior p lik c alpha lam) p lik ↔
      q = optimalPosterior p lik c alpha lam := by
  have hqStar_dist := isProbDist_optimalPosterior c alpha lam hp hZ
  have hqStar_supp : ∀ s, boltzmannWeight p lik c alpha lam s = 0 →
      optimalPosterior p lik c alpha lam s = 0 := fun s hs ↦ by
    rw [optimalPosterior_def, hs, zero_div]
  rw [linearMotivatedObjective_eq_log_partition_sub_klDiv c hlam.ne' hp hlik hZ
        hq.sum_eq_one hq_supp,
      linearMotivatedObjective_eq_log_partition_sub_klDiv c hlam.ne' hp hlik hZ
        hqStar_dist.sum_eq_one hqStar_supp,
      discreteKLDiv_self, mul_zero, sub_zero, sub_eq_self, mul_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (by rw [h, discreteKLDiv_self])⟩
  rcases h with hlam0 | hkl0
  · exact absurd hlam0 hlam.ne'
  · refine eq_of_discreteKLDiv_eq_zero hq hqStar_dist (fun s hs ↦ ?_) hkl0
    rw [optimalPosterior_def, div_eq_zero_iff] at hs
    rcases hs with hw0 | hZ0
    · exact hq_supp s hw0
    · exact absurd hZ0 hZ.ne'

/-- Recovery of exact Bayes' rule: when affective valence is constant (`c s = c₀`) and
`\alpha = \lambda > 0` on full-support priors and likelihoods, `optimalPosterior` reduces to the
exact Bayesian posterior `p(s)\ell(s) / \sum_{s'} p(s')\ell(s')`. -/
theorem optimalPosterior_eq_bayes_of_const_valence [Fintype S]
    {p lik : S → ℝ} {c : S → ℝ} {c₀ lam : ℝ} (hc : ∀ s, c s = c₀) (hlam : 0 < lam)
    (hp : ∀ s, 0 < p s) (hlik : ∀ s, 0 < lik s) (s : S) :
    optimalPosterior p lik c lam lam s = (p s * lik s) / ∑ s', p s' * lik s' := by
  have hterm : ∀ s', boltzmannWeight p lik c lam lam s' =
      Real.exp (c₀ / lam) * (p s' * lik s') := fun s' ↦ by
    rw [boltzmannWeight_of_pos c lam lam (hp s') (hlik s'), hc s', add_div,
      mul_div_cancel_left₀ _ hlam.ne', Real.exp_add, Real.exp_log (hlik s')]
    ring
  rw [optimalPosterior_def, partitionFunction_def, hterm s]
  have hden : (∑ s', boltzmannWeight p lik c lam lam s') =
      Real.exp (c₀ / lam) * ∑ s', p s' * lik s' := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ hterm s'
  rw [hden, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Asymptotic infinite-conservatism limit (`\lambda \to +\infty`): for a full-support prior
`IsProbDist p` and positive likelihood `lik`, `optimalPosterior p lik c alpha lam s` converges to
the prior `p s` for every state `s`. -/
theorem tendsto_optimalPosterior_atTop [Fintype S]
    {p lik : S → ℝ} (c : S → ℝ) (alpha : ℝ)
    (hp_dist : IsProbDist p) (hp : ∀ s, 0 < p s) (hlik : ∀ s, 0 < lik s) (s : S) :
    Tendsto (fun lam : ℝ ↦ optimalPosterior p lik c alpha lam s) atTop (nhds (p s)) := by
  have hw : ∀ s', Tendsto (fun lam : ℝ ↦ boltzmannWeight p lik c alpha lam s')
      atTop (nhds (p s')) := fun s' ↦ by
    have heq : (fun lam : ℝ ↦ boltzmannWeight p lik c alpha lam s') =
        fun lam : ℝ ↦ p s' * Real.exp ((c s' + alpha * Real.log (lik s')) / lam) :=
      funext fun lam ↦ boltzmannWeight_of_pos c alpha lam (hp s') (hlik s')
    rw [heq]
    have hdiv : Tendsto (fun lam : ℝ ↦ (c s' + alpha * Real.log (lik s')) / lam)
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hexp : Tendsto (fun lam : ℝ ↦ Real.exp ((c s' + alpha * Real.log (lik s')) / lam))
        atTop (nhds 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv
    simpa using tendsto_const_nhds.mul hexp
  have hZ : Tendsto (fun lam : ℝ ↦ partitionFunction p lik c alpha lam) atTop (nhds 1) := by
    have hsum : ∀ t : Finset S,
        Tendsto (fun lam : ℝ ↦ ∑ s' ∈ t, boltzmannWeight p lik c alpha lam s')
          atTop (nhds (∑ s' ∈ t, p s')) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hw a).add ih
    have huniv := hsum Finset.univ
    simp only [hp_dist.sum_eq_one] at huniv
    simpa [partitionFunction_def] using huniv
  have hdiv_tendsto := (hw s).div hZ one_ne_zero
  have hfun_eq : (fun lam : ℝ ↦ optimalPosterior p lik c alpha lam s) =
      ((fun lam : ℝ ↦ boltzmannWeight p lik c alpha lam s) /
        fun lam : ℝ ↦ partitionFunction p lik c alpha lam) :=
    funext fun lam ↦ optimalPosterior_def p lik c alpha lam s
  rw [hfun_eq]
  simpa using hdiv_tendsto

end AnalyticalSolution

end Papers.arxiv_2509_17957

end
