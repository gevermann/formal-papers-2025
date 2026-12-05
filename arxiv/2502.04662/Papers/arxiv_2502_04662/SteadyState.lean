module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreejeet Maity, Aritra Mitra,
   "Adversarially-Robust TD Learning with Markovian Data: Finite-Time Rates and Fundamental
   Limits", arXiv:2502.04662 (v1), https://arxiv.org/abs/2502.04662v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04662.Model

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Steady-State TD(0) Operators, Coercivity, Projected Bellman Fixed Point, and Ergodicity

This module formalizes the steady-state feature covariance $\Sigma$, steady-state $\mathrm{TD}(0)$
operators $\bar{A}, \bar{b}, \bar{g}$, steady-state coercivity, unique projected Bellman fixed
point $\theta^* = -\bar{A}^{-1}\bar{b}$, and Assumption 1 (ergodicity of the policy-induced Markov
chain) of Sreejeet Maity and Aritra Mitra, *Adversarially-Robust TD Learning with Markovian Data:
Finite-Time Rates and Fundamental Limits* (`Main.tex`,
`arXiv:2502.04662v1`).

## Main declarations

- `Papers.arxiv_2502_04662.featureCovCLM`, `Papers.arxiv_2502_04662.IsMinEigenvalueBound`,
  `Papers.arxiv_2502_04662.minEigenvalueBound_le_one`,
  `Papers.arxiv_2502_04662.exists_pos_isMinEigenvalueBound`:
  steady-state feature covariance $\Sigma = \Phi^\top D \Phi$ and its minimum eigenvalue bound
  $\omega \in (0, 1]$.
- `Papers.arxiv_2502_04662.steadyTDMatrix`, `Papers.arxiv_2502_04662.steadyTDRewardVec`,
  `Papers.arxiv_2502_04662.steadyTDDirection`,
  `Papers.arxiv_2502_04662.norm_steadyTDMatrix_le_two`,
  `Papers.arxiv_2502_04662.norm_steadyTDRewardVec_le`:
  steady-state operators $\bar{A}, \bar{b}, \bar{g}$ and norm bounds $\|\bar{A}\|_2 \le 2$,
  $\|\bar{b}\|_2 \le \bar{r}$.
- `Papers.arxiv_2502_04662.inner_neg_steadyTDMatrix_ge`,
  `Papers.arxiv_2502_04662.inner_sub_steadyTDDirection_ge`,
  `Papers.arxiv_2502_04662.tdFixedPoint`,
  `Papers.arxiv_2502_04662.steadyTDDirection_eq_zero_iff_projectedBellman`:
  steady-state coercivity, unique $\mathrm{TD}(0)$ fixed point $\theta^* = -\bar{A}^{-1}\bar{b}$,
  and equivalence with the $D$-weighted projected Bellman equation.
- `Papers.arxiv_2502_04662.IsErgodicMarkovChain`,
  `Papers.arxiv_2502_04662.pos_of_isErgodicMarkovChain`,
  `Papers.arxiv_2502_04662.exists_pos_isMinEigenvalueBound_of_isErgodicMarkovChain`:
  irreducibility and aperiodicity of the policy-induced Markov chain and positivity of its
  stationary distribution.

## Source correspondence

- `\label{eqn:TD(0)update}` (`Main.tex:229–230`, projected Bellman characterization):
  `tdFixedPoint`, `steadyTDDirection_eq_zero_iff_projectedBellman`.
- `\label{ass:MC}` (`Main.tex:254–255`):
  `IsErgodicMarkovChain`, `isErgodicMarkovChain_iff_isPrimitive`,
  `pos_of_isErgodicMarkovChain`, `exists_pos_isMinEigenvalueBound_of_isErgodicMarkovChain`.
- `\label{lemma:convex}` (`Main.tex:511–516`):
  `inner_neg_steadyTDMatrix_ge`, `inner_sub_steadyTDDirection_ge`,
  `inner_steadyTDDirection_le_neg`.
- `\label{eqn:norms}` (`Main.tex:518–521`, steady-state part):
  `norm_steadyTDMatrix_le`, `norm_steadyTDMatrix_le_two`, `norm_steadyTDRewardVec_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04662

open scoped BigOperators Matrix InnerProductSpace Topology
open Finset ProbabilityTheory

/-! ### 1. Steady-State Feature Covariance and TD(0) Operators -/

section SteadyStateTD

variable {S : Type*} [Fintype S] {K : ℕ}

/-- Steady-state feature covariance operator
$\Sigma = \Phi^\top D \Phi = \sum_{s \in S} \pi(s) \phi(s)\phi(s)^\top$. -/
noncomputable def featureCovCLM (ϕ : S → EuclideanSpace ℝ (Fin K)) (π : S → ℝ) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  ∑ s : S, π s • (innerSL ℝ (ϕ s)).smulRight (ϕ s)

lemma featureCovCLM_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (π : S → ℝ) :
    featureCovCLM ϕ π = ∑ s : S, π s • (innerSL ℝ (ϕ s)).smulRight (ϕ s) := by
  rfl

@[simp, grind =]
lemma featureCovCLM_apply (ϕ : S → EuclideanSpace ℝ (Fin K)) (π : S → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    featureCovCLM ϕ π θ = ∑ s : S, (π s * ⟪ϕ s, θ⟫_ℝ) • ϕ s := by
  simp [featureCovCLM_def, smul_smul]

/-- Bilinear form identity
$\langle \theta_1, \Sigma \theta_2 \rangle =
\sum_{s \in S} \pi(s) \langle \phi(s), \theta_1 \rangle \langle \phi(s), \theta_2 \rangle$. -/
theorem inner_featureCovCLM (ϕ : S → EuclideanSpace ℝ (Fin K)) (π : S → ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin K)) :
    ⟪θ₁, featureCovCLM ϕ π θ₂⟫_ℝ = ∑ s : S, π s * ⟪ϕ s, θ₁⟫_ℝ * ⟪ϕ s, θ₂⟫_ℝ := by
  rw [featureCovCLM_apply, inner_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (ϕ s) θ₁]
  ring

/-- Quadratic form identity
$\langle \theta, \Sigma \theta \rangle =
\sum_{s \in S} \pi(s) \langle \phi(s), \theta \rangle^2$. -/
theorem inner_featureCovCLM_self (ϕ : S → EuclideanSpace ℝ (Fin K)) (π : S → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    ⟪θ, featureCovCLM ϕ π θ⟫_ℝ = ∑ s : S, π s * ⟪ϕ s, θ⟫_ℝ ^ 2 := by
  rw [inner_featureCovCLM]
  refine sum_congr rfl fun s _ ↦ by ring

/-- Minimum eigenvalue lower-bound predicate for the steady-state feature covariance operator
$\Sigma = \Phi^\top D \Phi$: $\langle \theta, \Sigma \theta \rangle \ge \omega \|\theta\|_2^2$
for all $\theta \in \mathbb{R}^K$. -/
def IsMinEigenvalueBound (ϕ : S → EuclideanSpace ℝ (Fin K)) (π : S → ℝ) (ω : ℝ) : Prop :=
  ∀ θ : EuclideanSpace ℝ (Fin K), ω * ‖θ‖ ^ 2 ≤ ⟪θ, featureCovCLM ϕ π θ⟫_ℝ

lemma isMinEigenvalueBound_def (ϕ : S → EuclideanSpace ℝ (Fin K)) (π : S → ℝ) (ω : ℝ) :
    IsMinEigenvalueBound ϕ π ω =
      ∀ θ : EuclideanSpace ℝ (Fin K), ω * ‖θ‖ ^ 2 ≤ ⟪θ, featureCovCLM ϕ π θ⟫_ℝ := by
  rfl

@[simp, grind =]
lemma isMinEigenvalueBound_iff (ϕ : S → EuclideanSpace ℝ (Fin K)) (π : S → ℝ) (ω : ℝ) :
    IsMinEigenvalueBound ϕ π ω ↔
      ∀ θ : EuclideanSpace ℝ (Fin K), ω * ‖θ‖ ^ 2 ≤ ⟪θ, featureCovCLM ϕ π θ⟫_ℝ := by
  rfl

/-- Quadratic form lower bound extracted from `IsMinEigenvalueBound ϕ π ω`. -/
theorem IsMinEigenvalueBound.le_inner {ϕ : S → EuclideanSpace ℝ (Fin K)} {π : S → ℝ} {ω : ℝ}
    (hω : IsMinEigenvalueBound ϕ π ω) (θ : EuclideanSpace ℝ (Fin K)) :
    ω * ‖θ‖ ^ 2 ≤ ⟪θ, featureCovCLM ϕ π θ⟫_ℝ :=
  hω θ

/-- Under normalized features and a probability distribution $\pi$, any minimum eigenvalue bound
$\omega$ on a nonempty feature space (`0 < K`) satisfies $\omega \le 1$. -/
theorem minEigenvalueBound_le_one [NeZero K] {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {π : S → ℝ} (hπ : IsProbDist π) {ω : ℝ}
    (hω : IsMinEigenvalueBound ϕ π ω) : ω ≤ 1 := by
  let e₀ : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single ⟨0, NeZero.pos K⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hle := hω e₀
  rw [he₀, one_pow, mul_one, inner_featureCovCLM_self] at hle
  have hbd : ∑ s : S, π s * ⟪ϕ s, e₀⟫_ℝ ^ 2 ≤ 1 := by
    calc
      ∑ s : S, π s * ⟪ϕ s, e₀⟫_ℝ ^ 2
        ≤ ∑ s : S, π s * (‖ϕ s‖ * ‖e₀‖) ^ 2 := by
          refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg s)
          have hcs := abs_real_inner_le_norm (ϕ s) e₀
          nlinarith [abs_nonneg ⟪ϕ s, e₀⟫_ℝ, sq_abs ⟪ϕ s, e₀⟫_ℝ]
      _ ≤ ∑ s : S, π s * 1 := by
          refine sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg s)
          rw [he₀, mul_one]
          exact (isNormalizedFeature_iff_sq_le_one ϕ).mp hϕ s
      _ = 1 := by simp [hπ.sum_eq_one]
  exact hle.trans hbd

/-- Existence of a strictly positive minimum eigenvalue bound $\omega > 0$ of
$\Sigma = \Phi^\top D \Phi$ whenever $\Phi$ has full column rank and $\pi(s) > 0$ for all $s$. -/
theorem exists_pos_isMinEigenvalueBound {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hRank : HasFullColumnRank ϕ) {π : S → ℝ} (hπ : ∀ s : S, 0 < π s) :
    ∃ ω > 0, IsMinEigenvalueBound ϕ π ω := by
  by_cases hK : K = 0
  · subst hK
    refine ⟨1, zero_lt_one, fun θ ↦ ?_⟩
    have hθ : θ = 0 := Subsingleton.elim θ 0
    simp [hθ]
  · have : NeZero K := ⟨hK⟩
    have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1) :=
      isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, NeZero.pos K⟩ 1, by simp⟩
    have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin K) ↦ ⟪θ, featureCovCLM ϕ π θ⟫_ℝ) :=
      continuous_id.inner (featureCovCLM ϕ π).continuous
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hθ₀_norm : ‖θ₀‖ = 1 := by simpa using hθ₀_mem
    have hθ₀_ne : θ₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hθ₀_norm
      exact zero_ne_one hθ₀_norm
    have hpos : 0 < ⟪θ₀, featureCovCLM ϕ π θ₀⟫_ℝ := by
      rw [inner_featureCovCLM_self]
      by_contra! hle
      have hzero_univ : ∀ s ∈ (univ : Finset S), π s * ⟪ϕ s, θ₀⟫_ℝ ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun s _ ↦ mul_nonneg (hπ s).le (sq_nonneg _)).mp
          (le_antisymm hle (sum_nonneg fun s _ ↦ mul_nonneg (hπ s).le (sq_nonneg _)))
      have hinner_zero : ∀ s : S, ⟪ϕ s, θ₀⟫_ℝ = 0 := fun s ↦
        sq_eq_zero_iff.mp ((mul_eq_zero.mp (hzero_univ s (mem_univ s))).resolve_left (hπ s).ne')
      exact hθ₀_ne (hRank.eq_zero hinner_zero)
    refine ⟨⟪θ₀, featureCovCLM ϕ π θ₀⟫_ℝ, hpos, fun θ ↦ ?_⟩
    by_cases hθ : θ = 0
    · simp [hθ]
    · have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
      let u : EuclideanSpace ℝ (Fin K) := ‖θ‖⁻¹ • θ
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      have hle_u : ⟪θ₀, featureCovCLM ϕ π θ₀⟫_ℝ ≤ ⟪u, featureCovCLM ϕ π u⟫_ℝ :=
        hθ₀_min hu_mem
      have hu_eq : ⟪u, featureCovCLM ϕ π u⟫_ℝ = ‖θ‖⁻¹ ^ 2 * ⟪θ, featureCovCLM ϕ π θ⟫_ℝ := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
        ring
      rw [hu_eq] at hle_u
      have hmul := mul_le_mul_of_nonneg_right hle_u (sq_nonneg ‖θ‖)
      have hcancel : ‖θ‖⁻¹ ^ 2 * ⟪θ, featureCovCLM ϕ π θ⟫_ℝ * ‖θ‖ ^ 2 =
          ⟪θ, featureCovCLM ϕ π θ⟫_ℝ := by
        field_simp [hnorm_pos.ne']
      rwa [hcancel] at hmul

/-- Steady-state TD linear operator
$\bar{A} = \Phi^\top D (\gamma P_\mu - I) \Phi =
\sum_{s, s' \in S} \pi(s) P_\mu(s, s') A(s, s')$. -/
noncomputable def steadyTDMatrix (P : Matrix S S ℝ) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (γ : ℝ) :
    EuclideanSpace ℝ (Fin K) →L[ℝ] EuclideanSpace ℝ (Fin K) :=
  ∑ s : S, ∑ s' : S, (π s * P s s') • tdMatrix ϕ γ s s'

lemma steadyTDMatrix_def (P : Matrix S S ℝ) (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K))
    (γ : ℝ) :
    steadyTDMatrix P π ϕ γ = ∑ s : S, ∑ s' : S, (π s * P s s') • tdMatrix ϕ γ s s' := by
  rfl

@[simp, grind =]
lemma steadyTDMatrix_apply (P : Matrix S S ℝ) (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K))
    (γ : ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTDMatrix P π ϕ γ θ =
      ∑ s : S, ∑ s' : S, (π s * P s s') • tdMatrix ϕ γ s s' θ := by
  simp [steadyTDMatrix_def]

/-- Steady-state TD reward vector
$\bar{b} = \Phi^\top D R_\mu = \sum_{s \in S} \pi(s) R_\mu(s) \phi(s)$. -/
noncomputable def steadyTDRewardVec (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) :
    EuclideanSpace ℝ (Fin K) :=
  ∑ s : S, (π s * R s) • ϕ s

lemma steadyTDRewardVec_def (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) :
    steadyTDRewardVec π ϕ R = ∑ s : S, (π s * R s) • ϕ s := by
  rfl

@[simp, grind =]
lemma steadyTDRewardVec_coord (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ)
    (i : Fin K) :
    steadyTDRewardVec π ϕ R i = ∑ s : S, π s * R s * ϕ s i := by
  simp [steadyTDRewardVec_def]

/-- Linearity of `steadyTDRewardVec` in the reward vector `R`. -/
theorem steadyTDRewardVec_add (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K)) (R₁ R₂ : S → ℝ) :
    steadyTDRewardVec π ϕ (R₁ + R₂) = steadyTDRewardVec π ϕ R₁ + steadyTDRewardVec π ϕ R₂ := by
  simp only [steadyTDRewardVec_def, Pi.add_apply, mul_add, add_smul, sum_add_distrib]

/-- Scalar homogeneity of `steadyTDRewardVec` in the reward vector `R`. -/
theorem steadyTDRewardVec_smul (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K)) (c : ℝ)
    (R : S → ℝ) :
    steadyTDRewardVec π ϕ (c • R) = c • steadyTDRewardVec π ϕ R := by
  simp only [steadyTDRewardVec_def, Pi.smul_apply, smul_eq_mul, smul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul]
  ring_nf

/-- Mean-path (steady-state) $\mathrm{TD}(0)$ update direction
$\bar{g}(\theta) = \bar{A}\theta + \bar{b}$. -/
noncomputable def steadyTDDirection (P : Matrix S S ℝ) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  steadyTDMatrix P π ϕ γ θ + steadyTDRewardVec π ϕ R

lemma steadyTDDirection_def (P : Matrix S S ℝ) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTDDirection P π ϕ R γ θ = steadyTDMatrix P π ϕ γ θ + steadyTDRewardVec π ϕ R := by
  rfl

@[simp, grind =]
lemma steadyTDDirection_apply (P : Matrix S S ℝ) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTDDirection P π ϕ R γ θ = steadyTDMatrix P π ϕ γ θ + steadyTDRewardVec π ϕ R := by
  rfl

/-- Operator norm bound $\|\bar{A}\|_2 \le 1 + \gamma$ for a row-stochastic matrix `P`,
probability distribution `π`, normalized features `ϕ`, and `γ ≥ 0`. -/
theorem norm_steadyTDMatrix_le {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ : IsProbDist π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ‖steadyTDMatrix P π ϕ γ‖ ≤ 1 + γ := by
  rw [steadyTDMatrix_def]
  have hsum_weights : ∑ s : S, ∑ s' : S, π s * P s s' = 1 := by
    calc
      ∑ s : S, ∑ s' : S, π s * P s s'
        = ∑ s : S, π s * (∑ s' : S, P s s') := sum_congr rfl fun s _ ↦ (mul_sum ..).symm
      _ = ∑ s : S, π s := sum_congr rfl fun s _ ↦ by rw [hP.row_sum s, mul_one]
      _ = 1 := hπ.sum_eq_one
  calc
    ‖∑ s : S, ∑ s' : S, (π s * P s s') • tdMatrix ϕ γ s s'‖
      ≤ ∑ s : S, ‖∑ s' : S, (π s * P s s') • tdMatrix ϕ γ s s'‖ := norm_sum_le _ _
    _ ≤ ∑ s : S, ∑ s' : S, ‖(π s * P s s') • tdMatrix ϕ γ s s'‖ :=
        sum_le_sum fun s _ ↦ norm_sum_le _ _
    _ = ∑ s : S, ∑ s' : S, (π s * P s s') * ‖tdMatrix ϕ γ s s'‖ := by
        refine sum_congr rfl fun s _ ↦ sum_congr rfl fun s' _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hπ.nonneg s) (hP.nonneg s s'))]
    _ ≤ ∑ s : S, ∑ s' : S, (π s * P s s') * (1 + γ) :=
        sum_le_sum fun s _ ↦ sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (norm_tdMatrix_le hϕ hγ s s')
            (mul_nonneg (hπ.nonneg s) (hP.nonneg s s'))
    _ = (∑ s : S, ∑ s' : S, π s * P s s') * (1 + γ) := by simp_rw [← sum_mul]
    _ = 1 + γ := by rw [hsum_weights, one_mul]

/-- Operator norm bound $\|\bar{A}\|_2 \le 2$ under feature normalization and
$\gamma \in [0, 1]$. -/
theorem norm_steadyTDMatrix_le_two {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ : IsProbDist π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hϕ : IsNormalizedFeature ϕ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ‖steadyTDMatrix P π ϕ γ‖ ≤ 2 :=
  (norm_steadyTDMatrix_le hP hπ hϕ hγ0).trans (by linarith)

/-- Norm bound $\|\bar{b}\|_2 \le \bar{r}$ on the steady-state reward vector under feature
normalization, probability distribution `π`, and $|R_\mu(s)| \le \bar{r}$. -/
theorem norm_steadyTDRewardVec_le {π : S → ℝ} (hπ : IsProbDist π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} (hϕ : IsNormalizedFeature ϕ)
    {R : S → ℝ} {rBar : ℝ} (hR : ∀ s : S, |R s| ≤ rBar) :
    ‖steadyTDRewardVec π ϕ R‖ ≤ rBar := by
  rw [steadyTDRewardVec_def]
  calc
    ‖∑ s : S, (π s * R s) • ϕ s‖
      ≤ ∑ s : S, ‖(π s * R s) • ϕ s‖ := norm_sum_le _ _
    _ = ∑ s : S, π s * |R s| * ‖ϕ s‖ := by
        refine sum_congr rfl fun s _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ.nonneg s)]
    _ ≤ ∑ s : S, π s * rBar * 1 := by
        refine sum_le_sum fun s _ ↦ ?_
        have h1 : π s * |R s| ≤ π s * rBar :=
          mul_le_mul_of_nonneg_left (hR s) (hπ.nonneg s)
        exact mul_le_mul h1 (hϕ.norm_le_one s) (norm_nonneg _)
          (mul_nonneg (hπ.nonneg s) ((abs_nonneg (R s)).trans (hR s)))
    _ = (∑ s : S, π s) * rBar := by simp_rw [mul_one, ← sum_mul]
    _ = rBar := by rw [hπ.sum_eq_one, one_mul]

/-- Negative-definiteness / coercivity of the steady-state TD operator $\bar{A}$:
$\langle v, (-\bar{A}) v \rangle \ge \omega (1 - \gamma) \|v\|_2^2$ for all $v \in \mathbb{R}^K$. -/
theorem inner_neg_steadyTDMatrix_ge {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {ω : ℝ} (hω : IsMinEigenvalueBound ϕ π ω) (v : EuclideanSpace ℝ (Fin K)) :
    ω * (1 - γ) * ‖v‖ ^ 2 ≤ -⟪v, steadyTDMatrix P π ϕ γ v⟫_ℝ := by
  let u : S → ℝ := fun s ↦ ⟪ϕ s, v⟫_ℝ
  have hinner :
      ⟪v, steadyTDMatrix P π ϕ γ v⟫_ℝ =
        γ * (∑ s : S, ∑ s' : S, π s * P s s' * (u s * u s')) - ∑ s : S, π s * u s ^ 2 := by
    rw [steadyTDMatrix_apply, inner_sum]
    have hstep : ∀ s : S,
        ⟪v, ∑ s' : S, (π s * P s s') • tdMatrix ϕ γ s s' v⟫_ℝ =
          (∑ s' : S, γ * (π s * P s s' * (u s * u s'))) - π s * u s ^ 2 := by
      intro s
      rw [inner_sum]
      have hterm : ∀ s' : S,
          ⟪v, (π s * P s s') • tdMatrix ϕ γ s s' v⟫_ℝ =
            γ * (π s * P s s' * (u s * u s')) - π s * P s s' * u s ^ 2 := by
        intro s'
        rw [inner_smul_right, tdMatrix_apply, inner_smul_right, real_inner_comm (ϕ s) v]
        dsimp only [u]
        ring
      simp_rw [hterm, sum_sub_distrib]
      congr 1
      calc
        ∑ s' : S, π s * P s s' * u s ^ 2
          = π s * u s ^ 2 * ∑ s' : S, P s s' := by
            rw [mul_sum]
            refine sum_congr rfl fun s' _ ↦ by ring
        _ = π s * u s ^ 2 := by rw [hP.row_sum s, mul_one]
    simp_rw [hstep, sum_sub_distrib, ← mul_sum]
  have hcross :
      ∑ s : S, ∑ s' : S, π s * P s s' * (u s * u s') ≤ ∑ s : S, π s * u s ^ 2 := by
    have h2 :
        2 * (∑ s : S, ∑ s' : S, π s * P s s' * (u s * u s')) ≤
          2 * (∑ s : S, π s * u s ^ 2) := by
      calc
        2 * (∑ s : S, ∑ s' : S, π s * P s s' * (u s * u s'))
          = ∑ s : S, ∑ s' : S, π s * P s s' * (2 * (u s * u s')) := by
            rw [mul_sum]
            refine sum_congr rfl fun s _ ↦ ?_
            rw [mul_sum]
            refine sum_congr rfl fun s' _ ↦ by ring
        _ ≤ ∑ s : S, ∑ s' : S, π s * P s s' * (u s ^ 2 + u s' ^ 2) := by
            refine sum_le_sum fun s _ ↦ sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u s - u s')])
                (mul_nonneg (hπ_prob.nonneg s) (hP.nonneg s s'))
        _ = (∑ s : S, ∑ s' : S, π s * P s s' * u s ^ 2) +
              (∑ s : S, ∑ s' : S, π s * P s s' * u s' ^ 2) := by
            simp_rw [mul_add, sum_add_distrib]
        _ = (∑ s : S, π s * u s ^ 2) + (∑ s' : S, π s' * u s' ^ 2) := by
            congr 1
            · refine sum_congr rfl fun s _ ↦ ?_
              calc
                ∑ s' : S, π s * P s s' * u s ^ 2
                  = π s * u s ^ 2 * ∑ s' : S, P s s' := by
                    rw [mul_sum]
                    refine sum_congr rfl fun s' _ ↦ by ring
                _ = π s * u s ^ 2 := by rw [hP.row_sum s, mul_one]
            · rw [sum_comm]
              refine sum_congr rfl fun s' _ ↦ ?_
              have hstat_s' : ∑ s : S, π s * P s s' = π s' := by
                have h := congrFun hπ_stat s'
                simpa [Matrix.vecMul, dotProduct] using h
              rw [← sum_mul, hstat_s']
        _ = 2 * (∑ s : S, π s * u s ^ 2) := (two_mul _).symm
    linarith
  have hcov : ∑ s : S, π s * u s ^ 2 = ⟪v, featureCovCLM ϕ π v⟫_ℝ :=
    (inner_featureCovCLM_self ϕ π v).symm
  have h1 : (1 - γ) * ⟪v, featureCovCLM ϕ π v⟫_ℝ ≤ -⟪v, steadyTDMatrix P π ϕ γ v⟫_ℝ := by
    rw [hinner, ← hcov]
    nlinarith
  have h2 : ω * (1 - γ) * ‖v‖ ^ 2 ≤ (1 - γ) * ⟪v, featureCovCLM ϕ π v⟫_ℝ := by
    have hωv := hω v
    nlinarith
  exact h2.trans h1

/-- Steady-state coercivity inequality: for any $\theta^*$ satisfying
$\bar{g}(\theta^*) = \bar{A}\theta^* + \bar{b} = 0$ and any $\theta \in \mathbb{R}^K$,
$\langle \theta^* - \theta, \bar{g}(\theta) \rangle \ge
\omega (1 - \gamma) \|\theta^* - \theta\|_2^2$. -/
theorem inner_sub_steadyTDDirection_ge {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} {R : S → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {ω : ℝ} (hω : IsMinEigenvalueBound ϕ π ω)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTDDirection P π ϕ R γ θStar = 0)
    (θ : EuclideanSpace ℝ (Fin K)) :
    ω * (1 - γ) * ‖θStar - θ‖ ^ 2 ≤ ⟪θStar - θ, steadyTDDirection P π ϕ R γ θ⟫_ℝ := by
  have hdiff :
      steadyTDDirection P π ϕ R γ θ = -steadyTDMatrix P π ϕ γ (θStar - θ) := by
    have h0 : steadyTDMatrix P π ϕ γ θStar + steadyTDRewardVec π ϕ R = 0 := hStar
    have hneg : steadyTDRewardVec π ϕ R = -steadyTDMatrix P π ϕ γ θStar :=
      eq_neg_of_add_eq_zero_right h0
    rw [steadyTDDirection_def, hneg, map_sub]
    abel
  rw [hdiff, inner_neg_right]
  exact inner_neg_steadyTDMatrix_ge hP hπ_prob hπ_stat hγ0 hγ1 hω (θStar - θ)

/-- Negated-inner-product form of steady-state coercivity:
$\langle \theta - \theta^*, \bar{g}(\theta) \rangle \le
-\omega(1 - \gamma)\|\theta - \theta^*\|_2^2$. -/
theorem inner_steadyTDDirection_le_neg {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} {R : S → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {ω : ℝ} (hω : IsMinEigenvalueBound ϕ π ω)
    {θStar : EuclideanSpace ℝ (Fin K)} (hStar : steadyTDDirection P π ϕ R γ θStar = 0)
    (θ : EuclideanSpace ℝ (Fin K)) :
    ⟪θ - θStar, steadyTDDirection P π ϕ R γ θ⟫_ℝ ≤ -ω * (1 - γ) * ‖θ - θStar‖ ^ 2 := by
  have h := inner_sub_steadyTDDirection_ge hP hπ_prob hπ_stat hγ0 hγ1 hω hStar θ
  have hneg : ⟪θ - θStar, steadyTDDirection P π ϕ R γ θ⟫_ℝ =
      -⟪θStar - θ, steadyTDDirection P π ϕ R γ θ⟫_ℝ := by
    rw [← inner_neg_left, neg_sub]
  rw [hneg, norm_sub_rev θ θStar]
  linarith

/-- Injectivity of $\bar{A}$ when $\omega > 0$ and $\gamma \in [0, 1)$. -/
theorem injective_steadyTDMatrix {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω) :
    Function.Injective (steadyTDMatrix P π ϕ γ) := by
  intro v₁ v₂ hv
  have hsub : steadyTDMatrix P π ϕ γ (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
  have hcoerc := inner_neg_steadyTDMatrix_ge hP hπ_prob hπ_stat hγ0 hγ1.le hω (v₁ - v₂)
  rw [hsub, inner_zero_right, neg_zero] at hcoerc
  have hpos : 0 < ω * (1 - γ) := mul_pos hω_pos (sub_pos.mpr hγ1)
  have hnorm0 : ‖v₁ - v₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))

/-- Surjectivity of $\bar{A}$ on `EuclideanSpace ℝ (Fin K)` when $\omega > 0$ and
$\gamma \in [0, 1)$. -/
theorem surjective_steadyTDMatrix {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω) :
    Function.Surjective (steadyTDMatrix P π ϕ γ) :=
  LinearMap.surjective_of_injective
    (injective_steadyTDMatrix hP hπ_prob hπ_stat hγ0 hγ1 hω_pos hω)

/-- Continuous linear equivalence $\bar{A} : \mathbb{R}^K \simeq_L \mathbb{R}^K$ under $\omega > 0$
and $\gamma \in [0, 1)$. -/
noncomputable def steadyTDLinearEquiv {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω) :
    EuclideanSpace ℝ (Fin K) ≃L[ℝ] EuclideanSpace ℝ (Fin K) :=
  (LinearEquiv.ofBijective (steadyTDMatrix P π ϕ γ).toLinearMap
    ⟨injective_steadyTDMatrix hP hπ_prob hπ_stat hγ0 hγ1 hω_pos hω,
      surjective_steadyTDMatrix hP hπ_prob hπ_stat hγ0 hγ1 hω_pos hω⟩).toContinuousLinearEquiv

/-- The unique $\mathrm{TD}(0)$ limit point $\theta^* = -\bar{A}^{-1} \bar{b}$, defined as a
solution to $\bar{A}\theta^* = -\bar{b}$ when one exists (and $0$ otherwise). -/
noncomputable def tdFixedPoint (P : Matrix S S ℝ) (π : S → ℝ)
    (ϕ : S → EuclideanSpace ℝ (Fin K)) (R : S → ℝ) (γ : ℝ) :
    EuclideanSpace ℝ (Fin K) := by
  classical
  exact if h : ∃ θ : EuclideanSpace ℝ (Fin K), steadyTDMatrix P π ϕ γ θ = -steadyTDRewardVec π ϕ R
    then Classical.choose h else 0

/-- Under $\omega > 0$ and $\gamma \in [0, 1)$, `tdFixedPoint P π ϕ R γ` satisfies
$\bar{A} \theta^* = -\bar{b}$. -/
theorem steadyTDMatrix_tdFixedPoint {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} (R : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω) :
    steadyTDMatrix P π ϕ γ (tdFixedPoint P π ϕ R γ) = -steadyTDRewardVec π ϕ R := by
  classical
  have hex : ∃ θ : EuclideanSpace ℝ (Fin K), steadyTDMatrix P π ϕ γ θ = -steadyTDRewardVec π ϕ R :=
    surjective_steadyTDMatrix hP hπ_prob hπ_stat hγ0 hγ1 hω_pos hω (-steadyTDRewardVec π ϕ R)
  rw [tdFixedPoint, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Under $\omega > 0$ and $\gamma \in [0, 1)$, `tdFixedPoint P π ϕ R γ` is a root of the
steady-state TD direction: $\bar{g}(\theta^*) = \bar{A}\theta^* + \bar{b} = 0$. -/
theorem steadyTDDirection_tdFixedPoint {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} (R : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω) :
    steadyTDDirection P π ϕ R γ (tdFixedPoint P π ϕ R γ) = 0 := by
  rw [steadyTDDirection_apply, steadyTDMatrix_tdFixedPoint hP hπ_prob hπ_stat R hγ0 hγ1 hω_pos hω,
    neg_add_cancel]

/-- Uniqueness characterization of `tdFixedPoint`: $\bar{g}(\theta) = 0 \iff \theta = \theta^*$. -/
theorem steadyTDDirection_eq_zero_iff {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} (R : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω)
    (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTDDirection P π ϕ R γ θ = 0 ↔ θ = tdFixedPoint P π ϕ R γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    subst h; exact steadyTDDirection_tdFixedPoint hP hπ_prob hπ_stat R hγ0 hγ1 hω_pos hω⟩
  apply injective_steadyTDMatrix hP hπ_prob hπ_stat hγ0 hγ1 hω_pos hω
  rw [steadyTDMatrix_tdFixedPoint hP hπ_prob hπ_stat R hγ0 hγ1 hω_pos hω]
  rw [steadyTDDirection_apply] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Explicit inverse representation $\theta^* = -\bar{A}^{-1} \bar{b}$ via `steadyTDLinearEquiv`. -/
theorem tdFixedPoint_eq_neg_symm_steadyTDRewardVec {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {π : S → ℝ} (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure P π)
    {ϕ : S → EuclideanSpace ℝ (Fin K)} (R : S → ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {ω : ℝ} (hω_pos : 0 < ω) (hω : IsMinEigenvalueBound ϕ π ω) :
    tdFixedPoint P π ϕ R γ =
      -(steadyTDLinearEquiv hP hπ_prob hπ_stat hγ0 hγ1 hω_pos hω).symm
        (steadyTDRewardVec π ϕ R) := by
  apply injective_steadyTDMatrix hP hπ_prob hπ_stat hγ0 hγ1 hω_pos hω
  rw [steadyTDMatrix_tdFixedPoint hP hπ_prob hπ_stat R hγ0 hγ1 hω_pos hω, map_neg]
  exact congrArg Neg.neg
    ((steadyTDLinearEquiv hP hπ_prob hπ_stat hγ0 hγ1 hω_pos hω).apply_symm_apply
      (steadyTDRewardVec π ϕ R)).symm

/-- Equivalence between the steady-state equation $\bar{A}\theta + \bar{b} = 0$ and the
$D$-weighted projected Bellman orthogonality condition
$\langle \Phi v, \mathcal{T}_\mu(\Phi\theta) - \Phi\theta \rangle_D = 0$ for all
$v \in \mathbb{R}^K$. -/
theorem steadyTDDirection_eq_zero_iff_projectedBellman {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (π : S → ℝ) (ϕ : S → EuclideanSpace ℝ (Fin K))
    (R : S → ℝ) (γ : ℝ) (θ : EuclideanSpace ℝ (Fin K)) :
    steadyTDDirection P π ϕ R γ θ = 0 ↔
      ∀ v : EuclideanSpace ℝ (Fin K),
        ∑ s : S, π s * approxValue ϕ v s *
          (policyBellman P R γ (approxValue ϕ θ) s - approxValue ϕ θ s) = 0 := by
  have hinner : ∀ v : EuclideanSpace ℝ (Fin K),
      ⟪v, steadyTDDirection P π ϕ R γ θ⟫_ℝ =
        ∑ s : S, π s * approxValue ϕ v s *
          (policyBellman P R γ (approxValue ϕ θ) s - approxValue ϕ θ s) := by
    intro v
    rw [steadyTDDirection_apply, inner_add_right, steadyTDMatrix_apply, steadyTDRewardVec_def,
      inner_sum, inner_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [inner_sum]
    have h1 : ∑ s' : S, ⟪v, (π s * P s s') • tdMatrix ϕ γ s s' θ⟫_ℝ =
        π s * ⟪ϕ s, v⟫_ℝ * (γ * (∑ s' : S, P s s' * ⟪ϕ s', θ⟫_ℝ) -
          (∑ s' : S, P s s') * ⟪ϕ s, θ⟫_ℝ) := by
      have hterm : ∀ s' : S, ⟪v, (π s * P s s') • tdMatrix ϕ γ s s' θ⟫_ℝ =
          π s * ⟪ϕ s, v⟫_ℝ * (γ * (P s s' * ⟪ϕ s', θ⟫_ℝ) - P s s' * ⟪ϕ s, θ⟫_ℝ) := by
        intro s'
        rw [inner_smul_right, tdMatrix_apply, inner_smul_right, real_inner_comm (ϕ s) v]
        ring
      simp_rw [hterm, ← mul_sum, sum_sub_distrib, ← mul_sum, ← sum_mul]
    rw [h1, hP.row_sum s, one_mul, inner_smul_right, real_inner_comm (ϕ s) v]
    simp only [approxValue_apply, policyBellman_apply, Matrix.mulVec, dotProduct]
    ring
  refine ⟨fun h v ↦ by rw [← hinner v, h, inner_zero_right], fun h ↦ ?_⟩
  have hv := h (steadyTDDirection P π ϕ R γ θ)
  rw [← hinner, real_inner_self_eq_norm_sq] at hv
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv)

end SteadyStateTD

/-! ### 2. Ergodicity of the Policy-Induced Markov Chain -/

section Ergodicity

variable {S : Type*} [Fintype S] [DecidableEq S] {K : ℕ}

/-- Ergodicity hypothesis on the Markov chain induced by policy $\mu$: irreducibility and
aperiodicity. -/
def IsErgodicMarkovChain (P : Matrix S S ℝ) : Prop :=
  P.IsIrreducible ∧ P.IsAperiodic

lemma isErgodicMarkovChain_def (P : Matrix S S ℝ) :
    IsErgodicMarkovChain P = (P.IsIrreducible ∧ P.IsAperiodic) := by
  rfl

@[simp, grind =]
lemma isErgodicMarkovChain_iff (P : Matrix S S ℝ) :
    IsErgodicMarkovChain P ↔ P.IsIrreducible ∧ P.IsAperiodic := by
  rfl

/-- Irreducibility extracted from `IsErgodicMarkovChain P`. -/
theorem IsErgodicMarkovChain.isIrreducible {P : Matrix S S ℝ} (h : IsErgodicMarkovChain P) :
    P.IsIrreducible :=
  h.1

/-- Aperiodicity extracted from `IsErgodicMarkovChain P`. -/
theorem IsErgodicMarkovChain.isAperiodic {P : Matrix S S ℝ} (h : IsErgodicMarkovChain P) :
    P.IsAperiodic :=
  h.2

/-- Equivalence between irreducibility plus aperiodicity and matrix primitivity. -/
theorem isErgodicMarkovChain_iff_isPrimitive (P : Matrix S S ℝ) :
    IsErgodicMarkovChain P ↔ P.IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).symm

/-- For an irreducible and aperiodic Markov chain, every stationary probability distribution $\pi$
has strictly positive entries $\pi(s) > 0$ at every state $s \in S$. -/
theorem pos_of_isErgodicMarkovChain {P : Matrix S S ℝ}
    (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) (s : S) : 0 < π s :=
  hMC.1.transpose.pos_of_mulVec_eq_smul hπ_prob.nonneg
    (fun h0 ↦ by have := hπ_prob.sum_eq_one; simp [h0] at this)
    (by rw [Matrix.mulVec_transpose, one_smul]; exact hπ_stat) s

/-- Under irreducibility, aperiodicity, and full column rank of $\Phi$, the steady-state feature
covariance operator $\Sigma = \Phi^\top D \Phi$ admits a strictly positive minimum eigenvalue
bound $\omega > 0$. -/
theorem exists_pos_isMinEigenvalueBound_of_isErgodicMarkovChain
    {P : Matrix S S ℝ} (hMC : IsErgodicMarkovChain P) {π : S → ℝ} (hπ_prob : IsProbDist π)
    (hπ_stat : IsStationaryMeasure P π) {ϕ : S → EuclideanSpace ℝ (Fin K)}
    (hRank : HasFullColumnRank ϕ) :
    ∃ ω > 0, IsMinEigenvalueBound ϕ π ω :=
  exists_pos_isMinEigenvalueBound hRank (pos_of_isErgodicMarkovChain hMC hπ_prob hπ_stat)

end Ergodicity

end Papers.arxiv_2502_04662
