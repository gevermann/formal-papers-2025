module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "Why Smooth Stability
   Assumptions Fail for ReLU Learning", arXiv:2512.22055 (v1), https://arxiv.org/abs/2512.22055.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ClarkeMeanValue
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2512_22055.SmoothnessObstruction

/-!
# Minimal Nonsmooth Regularity and Clarke Generalized Jacobian Contraction

This module formalizes Section 3.4 ("A minimal nonsmooth regularity that matches the geometry",
`\label{subsec:minimal}`) of Ronald Katende, *Why Smooth Stability Assumptions Fail for ReLU
Learning* (`arXiv:2512.22055v1`), under standard Lean axioms.

The general paper-independent Clarke generalized Jacobian operator-norm supremum
(`VariationalAnalysis.clarkeJacobianNormSup`), uniform bound predicate
(`VariationalAnalysis.HasUniformClarkeJacobianBound`), vector-valued Clarke mean value inequality,
and convex-region contraction theorem live in
`PaperLib.Optimization.VariationalAnalysis.ClarkeMeanValue`. This module recalls those
canonical theorems for Section 3.4, instantiates them on gradient-descent trajectories
`gradientTrajectory` and ReLU activation margin regions (using Mathlib's canonical
`InnerProductSpace.rankOne`), provides a genuine strict-contraction ($\rho < 1$) joint
non-vacuity witness on a two-datum ReLU empirical risk, and proves two ReLU gradient-update
counterexamples establishing the necessity of $[\theta, \theta'] \subseteq \mathcal{D}$ (or
convexity of $\mathcal{D}$) in Proposition 2.

## Main declarations

* `Papers.«arxiv-2512.22055».clarkeJacobian_eq_convexHull_bouligandJacobian`,
  `nonempty_clarkeJacobian_of_locallyLipschitzAt`,
  `isCompact_clarkeJacobian_of_locallyLipschitzAt`, and
  `convex_clarkeJacobian_of_locallyLipschitzAt`: Fundamental properties of the Clarke generalized
  Jacobian $\partial_C F(\theta)$ on finite-dimensional spaces.
* `Papers.«arxiv-2512.22055».clarkeJacobianNormSup` and `HasUniformClarkeJacobianBound`:
  Transparent abbreviations for `VariationalAnalysis.clarkeJacobianNormSup` and
  `VariationalAnalysis.HasUniformClarkeJacobianBound` (`\label{ass:bounded-clarke}`,
  `\label{eq:bounded-clarke}`).
* `Papers.«arxiv-2512.22055».exists_mem_segment_clarkeJacobian_norm_sub_le`,
  `norm_sub_le_clarkeJacobianNormSup_segment`, `norm_sub_le_of_segment_subset`,
  `norm_sub_le_of_convex`, `lipschitzOnWith_of_convex`, `norm_seq_sub_le_of_convex`,
  `norm_iterate_sub_le_of_convex`, `norm_trajectory_sub_le_of_convex`,
  `tendsto_norm_iterate_sub_zero_of_convex`, and `tendsto_norm_trajectory_sub_zero_of_convex`:
  Nonsmooth contraction criterion and perturbation stability bounds
  (`\label{prop:nonsmooth-contraction}`, `\label{eq:lipschitz-T}`).
* `Papers.«arxiv-2512.22055».activeMarginRegion`, `inactiveMarginRegion`,
  `activeUpdateJacobianCLM`,
  `hasUniformClarkeJacobianBound_gradientUpdateMap_inactiveMarginRegion`, and
  `hasUniformClarkeJacobianBound_gradientUpdateMap_activeMarginRegion`: Concrete verification of
  the uniform Clarke Jacobian bound on convex ReLU activation regions separated from the boundary
  $\{w x + b = 0\}$.
* `Papers.«arxiv-2512.22055».twoDatumReluLoss`, `twoDatumActiveMarginRegion`, and
  `exists_relu_strict_contraction_witness_prop2`: Joint non-vacuity witness showing that a genuine
  2D ReLU empirical-risk gradient-descent update map satisfies Assumption 1 on a convex margin
  region with $\rho = 1/2 < 1$ and invariant trajectories satisfying Proposition 2.
* `Papers.«arxiv-2512.22055».bilateralMarginRegion`,
  `exists_reluUpdate_nonconvex_counterexample_prop2`, `symmetricTwoNeuronReluLoss`, and
  `exists_strict_contraction_nonconvex_counterexample_prop2`: Genuine ReLU gradient-update
  counterexamples on disconnected non-convex regions $\mathcal{D}$ (for both $\rho = 1$ and
  $\rho = 1/2 < 1$) showing that Proposition 2 requires $[\theta, \theta'] \subseteq \mathcal{D}$
  (such as convexity of $\mathcal{D}$).

## Source correspondence

* Section 3.4 (`\label{subsec:minimal}`, lines 321–366):
  - Line 327 (nonempty compact convex Clarke generalized Jacobian):
    `clarkeJacobian_eq_convexHull_bouligandJacobian`,
    `nonempty_clarkeJacobian_of_locallyLipschitzAt`,
    `isCompact_clarkeJacobian_of_locallyLipschitzAt`,
    `convex_clarkeJacobian_of_locallyLipschitzAt`.
  - Assumption 1 (`\label{ass:bounded-clarke}`, Equation (3.5) `\label{eq:bounded-clarke}`,
    lines 328–335): `clarkeJacobianNormSup`, `HasUniformClarkeJacobianBound`.
  - Interpretation on ReLU regions away from activation boundaries (lines 336–337):
    `activeMarginRegion`, `inactiveMarginRegion`,
    `hasUniformClarkeJacobianBound_gradientUpdateMap_inactiveMarginRegion`,
    `hasUniformClarkeJacobianBound_gradientUpdateMap_activeMarginRegion`,
    `exists_relu_strict_contraction_witness_prop2`.
  - Proposition 2 (`\label{prop:nonsmooth-contraction}`, Equation (3.6) `\label{eq:lipschitz-T}`,
    lines 340–362): `exists_mem_segment_clarkeJacobian_norm_sub_le`,
    `norm_sub_le_clarkeJacobianNormSup_segment`, `norm_sub_le_of_segment_subset`,
    `norm_sub_le_of_convex`, `lipschitzOnWith_of_convex`, `norm_seq_sub_le_of_convex`,
    `norm_iterate_sub_le_of_convex`, `norm_trajectory_sub_le_of_convex`,
    `tendsto_norm_iterate_sub_zero_of_convex`, `tendsto_norm_trajectory_sub_zero_of_convex`.
-/

public section

open Filter InnerProductSpace Metric Real Set VariationalAnalysis
open scoped Gradient NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2512_22055

/-! ### Clarke Generalized Jacobian Properties and Assumption 1 / Proposition 2 Recalls -/

/-- The Clarke generalized Jacobian $\partial_C F(\theta)$ is the convex hull of the Bouligand
limiting Jacobian $\partial_B F(\theta)$. -/
theorem clarkeJacobian_eq_convexHull_bouligandJacobian {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (θ : E) :
    clarkeJacobian T θ = convexHull ℝ (bouligandJacobian T θ) :=
  clarkeJacobian_def T θ

/-- For a locally Lipschitz map $T : E \to F$ between finite-dimensional real normed spaces,
$\partial_C T(\theta)$ is nonempty. -/
theorem nonempty_clarkeJacobian_of_locallyLipschitzAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {θ : E} (hT : LocallyLipschitzAt T θ) :
    (clarkeJacobian T θ).Nonempty :=
  hT.nonempty_clarkeJacobian

/-- For a locally Lipschitz map $T : E \to F$ between finite-dimensional real normed spaces,
$\partial_C T(\theta)$ is compact. -/
theorem isCompact_clarkeJacobian_of_locallyLipschitzAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {θ : E} (hT : LocallyLipschitzAt T θ) :
    IsCompact (clarkeJacobian T θ) :=
  hT.isCompact_clarkeJacobian

/-- For any map $T : E \to F$ between real normed spaces, $\partial_C T(\theta)$ is convex. -/
theorem convex_clarkeJacobian_of_locallyLipschitzAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (θ : E) :
    Convex ℝ (clarkeJacobian T θ) :=
  convex_clarkeJacobian T θ

/-- Paper-level abbreviation for `VariationalAnalysis.clarkeJacobianNormSup`:
$\sup_{\theta \in \mathcal{D}} \sup_{A \in \partial_C T(\theta)} \|A\|$. -/
noncomputable abbrev clarkeJacobianNormSup {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (D : Set E) : ℝ :=
  VariationalAnalysis.clarkeJacobianNormSup T D

/-- Paper-level abbreviation for `VariationalAnalysis.HasUniformClarkeJacobianBound`
(Assumption 1, Equation (3.5)). -/
abbrev HasUniformClarkeJacobianBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (D : Set E) (ρ : ℝ) : Prop :=
  VariationalAnalysis.HasUniformClarkeJacobianBound T D ρ

/-- Pointwise vector-valued Clarke mean value inequality along a line segment $[\theta, \theta']$.
Recalled from `VariationalAnalysis.exists_mem_segment_clarkeJacobian_norm_sub_le`. -/
theorem exists_mem_segment_clarkeJacobian_norm_sub_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {θ θ' : E}
    (hT : ∀ z ∈ segment ℝ θ θ', LocallyLipschitzAt T z) :
    ∃ z ∈ segment ℝ θ θ', ∃ A ∈ clarkeJacobian T z,
      ‖T θ - T θ'‖ ≤ ‖A (θ - θ')‖ ∧ ‖A (θ - θ')‖ ≤ ‖A‖ * ‖θ - θ'‖ :=
  VariationalAnalysis.exists_mem_segment_clarkeJacobian_norm_sub_le hT

/-- Clarke's mean value inequality in supremum form on $[\theta, \theta']$.
Recalled from `VariationalAnalysis.norm_sub_le_clarkeJacobianNormSup_segment`. -/
theorem norm_sub_le_clarkeJacobianNormSup_segment {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {θ θ' : E}
    (hT : ∀ z ∈ segment ℝ θ θ', LocallyLipschitzAt T z) :
    ‖T θ - T θ'‖ ≤ clarkeJacobianNormSup T (segment ℝ θ θ') * ‖θ - θ'‖ :=
  VariationalAnalysis.norm_sub_le_clarkeJacobianNormSup_segment hT

/-- **Proposition 2 (segmentwise form, Equation (3.6))**: if `HasUniformClarkeJacobianBound T D ρ`
holds and $[\theta, \theta'] \subseteq \mathcal{D}$, then
$\|T(\theta) - T(\theta')\| \le \rho \|\theta - \theta'\|$. -/
theorem norm_sub_le_of_segment_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) {θ θ' : E}
    (hseg : segment ℝ θ θ' ⊆ D) :
    ‖T θ - T θ'‖ ≤ ρ * ‖θ - θ'‖ :=
  h.norm_sub_le_of_segment_subset hseg

/-- **Proposition 2 (convex-region form, Equation (3.6))**: if $\mathcal{D}$ is convex and
`HasUniformClarkeJacobianBound T D ρ` holds, then
$\|T(\theta) - T(\theta')\| \le \rho \|\theta - \theta'\|$ for all
$\theta, \theta' \in \mathcal{D}$. -/
theorem norm_sub_le_of_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D)
    {θ θ' : E} (hθ : θ ∈ D) (hθ' : θ' ∈ D) :
    ‖T θ - T θ'‖ ≤ ρ * ‖θ - θ'‖ :=
  h.norm_sub_le_of_convex hD hθ hθ'

/-- On a convex region $\mathcal{D}$, `HasUniformClarkeJacobianBound T D ρ` implies
`LipschitzOnWith ρ.toNNReal T D`. -/
theorem lipschitzOnWith_of_convex {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {T : E → F} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D) :
    LipschitzOnWith ρ.toNNReal T D :=
  h.lipschitzOnWith_of_convex hD

/-- Multi-step perturbation bound for general iterate sequences on a convex region $\mathcal{D}$. -/
theorem norm_seq_sub_le_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E → E} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D)
    {θ_seq θ'_seq : ℕ → E} {t : ℕ}
    (hθ_step : ∀ k < t, θ_seq (k + 1) = T (θ_seq k))
    (hθ'_step : ∀ k < t, θ'_seq (k + 1) = T (θ'_seq k))
    (hmem : ∀ k < t, θ_seq k ∈ D ∧ θ'_seq k ∈ D) :
    ‖θ_seq t - θ'_seq t‖ ≤ ρ ^ t * ‖θ_seq 0 - θ'_seq 0‖ :=
  h.norm_seq_sub_le_of_convex hD hθ_step hθ'_step hmem

/-- Multi-step perturbation bound for functional iterates $T^{[t]}(\theta_0)$ and
$T^{[t]}(\theta'_0)$ on a convex region $\mathcal{D}$. -/
theorem norm_iterate_sub_le_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E → E} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D)
    {θ₀ θ₀' : E} {t : ℕ}
    (hmem : ∀ k < t, T^[k] θ₀ ∈ D ∧ T^[k] θ₀' ∈ D) :
    ‖T^[t] θ₀ - T^[t] θ₀'‖ ≤ ρ ^ t * ‖θ₀ - θ₀'‖ :=
  h.norm_iterate_sub_le_of_convex hD hmem

/-- **Proposition 2 (gradient-descent trajectory bound)**: for gradient-descent trajectories
$\theta_t = \mathrm{gradientTrajectory}\,\mathcal{L}\,\eta\,\theta_0\,t$ remaining in a convex
region $\mathcal{D}$ up to step $t$, `HasUniformClarkeJacobianBound` implies
$\|\theta_t - \theta'_t\| \le \rho^t \|\theta_0 - \theta'_0\|$. -/
theorem norm_trajectory_sub_le_of_convex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {loss : E → ℝ} {η : ℝ} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound (gradientUpdateMap loss η) D ρ) (hD : Convex ℝ D)
    {θ₀ θ₀' : E} {t : ℕ}
    (hmem : ∀ k < t,
      gradientTrajectory loss η θ₀ k ∈ D ∧ gradientTrajectory loss η θ₀' k ∈ D) :
    ‖gradientTrajectory loss η θ₀ t - gradientTrajectory loss η θ₀' t‖ ≤
      ρ ^ t * ‖θ₀ - θ₀'‖ := by
  simp_rw [gradientTrajectory_def] at hmem ⊢
  exact h.norm_iterate_sub_le_of_convex hD hmem

/-- Exponential decay of functional iterate perturbations on a convex region when $\rho < 1$. -/
theorem tendsto_norm_iterate_sub_zero_of_convex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E → E} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound T D ρ) (hD : Convex ℝ D) (hρ : ρ < 1)
    {θ₀ θ₀' : E} (hmem : ∀ t : ℕ, T^[t] θ₀ ∈ D ∧ T^[t] θ₀' ∈ D) :
    Tendsto (fun t : ℕ ↦ ‖T^[t] θ₀ - T^[t] θ₀'‖) atTop (𝓝 0) :=
  h.tendsto_norm_iterate_sub_zero_of_convex hD hρ hmem

/-- **Proposition 2 (asymptotic perturbation contraction for gradient trajectories)**: when
$\rho < 1$ on a convex region $\mathcal{D}$ containing both trajectories for all $t \in \mathbb{N}$,
$\|\theta_t - \theta'_t\| \to 0$ as $t \to \infty$. -/
theorem tendsto_norm_trajectory_sub_zero_of_convex {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {loss : E → ℝ} {η : ℝ} {D : Set E} {ρ : ℝ}
    (h : HasUniformClarkeJacobianBound (gradientUpdateMap loss η) D ρ)
    (hD : Convex ℝ D) (hρ : ρ < 1) {θ₀ θ₀' : E}
    (hmem : ∀ t : ℕ,
      gradientTrajectory loss η θ₀ t ∈ D ∧ gradientTrajectory loss η θ₀' t ∈ D) :
    Tendsto
      (fun t : ℕ ↦ ‖gradientTrajectory loss η θ₀ t - gradientTrajectory loss η θ₀' t‖)
      atTop (𝓝 0) := by
  simp_rw [gradientTrajectory_def] at hmem ⊢
  exact h.tendsto_norm_iterate_sub_zero_of_convex hD hρ hmem

/-! ### Concrete Verification on Convex ReLU Activation Margin Regions -/

/-- The positive-margin active region $\{\theta \in \mathbb{R}^2 \mid w x + b \ge \delta\}$
separated from the activation boundary $\{w x + b = 0\}$ when $\delta > 0$. -/
def activeMarginRegion (x δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | δ ≤ preActivation x θ}

/-- Unfolding lemma for `activeMarginRegion`. -/
theorem activeMarginRegion_def (x δ : ℝ) :
    activeMarginRegion x δ = {θ | δ ≤ preActivation x θ} := by rfl

/-- Membership characterization for `activeMarginRegion`. -/
@[simp, grind =]
theorem mem_activeMarginRegion_iff {x δ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ activeMarginRegion x δ ↔ δ ≤ preActivation x θ := Iff.rfl

/-- The positive-margin inactive region $\{\theta \in \mathbb{R}^2 \mid w x + b \le -\delta\}$
separated from the activation boundary $\{w x + b = 0\}$ when $\delta > 0$. -/
def inactiveMarginRegion (x δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | preActivation x θ ≤ -δ}

/-- Unfolding lemma for `inactiveMarginRegion`. -/
theorem inactiveMarginRegion_def (x δ : ℝ) :
    inactiveMarginRegion x δ = {θ | preActivation x θ ≤ -δ} := by rfl

/-- Membership characterization for `inactiveMarginRegion`. -/
@[simp, grind =]
theorem mem_inactiveMarginRegion_iff {x δ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ inactiveMarginRegion x δ ↔ preActivation x θ ≤ -δ := Iff.rfl

/-- `activeMarginRegion x δ` is a closed half-space in $\mathbb{R}^2$. -/
theorem isClosed_activeMarginRegion (x δ : ℝ) : IsClosed (activeMarginRegion x δ) :=
  isClosed_le continuous_const (continuous_preActivation x)

/-- `inactiveMarginRegion x δ` is a closed half-space in $\mathbb{R}^2$. -/
theorem isClosed_inactiveMarginRegion (x δ : ℝ) : IsClosed (inactiveMarginRegion x δ) :=
  isClosed_le (continuous_preActivation x) continuous_const

/-- `activeMarginRegion x δ` is convex for every $x, \delta \in \mathbb{R}$. -/
theorem convex_activeMarginRegion (x δ : ℝ) : Convex ℝ (activeMarginRegion x δ) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  simp only [mem_activeMarginRegion_iff] at hθ₁ hθ₂ ⊢
  rw [preActivation_add, preActivation_smul, preActivation_smul]
  calc
    δ = (a + b) * δ := by rw [hab, one_mul]
    _ = a * δ + b * δ := by ring
    _ ≤ a * preActivation x θ₁ + b * preActivation x θ₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hθ₁ ha) (mul_le_mul_of_nonneg_left hθ₂ hb)

/-- `inactiveMarginRegion x δ` is convex for every $x, \delta \in \mathbb{R}$. -/
theorem convex_inactiveMarginRegion (x δ : ℝ) : Convex ℝ (inactiveMarginRegion x δ) := by
  intro θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab
  simp only [mem_inactiveMarginRegion_iff] at hθ₁ hθ₂ ⊢
  rw [preActivation_add, preActivation_smul, preActivation_smul]
  calc
    a * preActivation x θ₁ + b * preActivation x θ₂
      ≤ a * (-δ) + b * (-δ) :=
        add_le_add (mul_le_mul_of_nonneg_left hθ₁ ha) (mul_le_mul_of_nonneg_left hθ₂ hb)
    _ = (a + b) * (-δ) := by ring
    _ = -δ := by rw [hab, one_mul]

/-- The parameter vector `(0, δ)` belongs to `activeMarginRegion x δ`. -/
theorem param2D_zero_mem_activeMarginRegion (x δ : ℝ) :
    param2D 0 δ ∈ activeMarginRegion x δ := by
  simp [activeMarginRegion]

/-- `activeMarginRegion x δ` is nonempty for all $x, \delta \in \mathbb{R}$. -/
theorem nonempty_activeMarginRegion (x δ : ℝ) : (activeMarginRegion x δ).Nonempty :=
  ⟨param2D 0 δ, param2D_zero_mem_activeMarginRegion x δ⟩

/-- The parameter vector `(0, -δ)` belongs to `inactiveMarginRegion x δ`. -/
theorem param2D_zero_mem_inactiveMarginRegion (x δ : ℝ) :
    param2D 0 (-δ) ∈ inactiveMarginRegion x δ := by
  simp [inactiveMarginRegion]

/-- `inactiveMarginRegion x δ` is nonempty for all $x, \delta \in \mathbb{R}$. -/
theorem nonempty_inactiveMarginRegion (x δ : ℝ) : (inactiveMarginRegion x δ).Nonempty :=
  ⟨param2D 0 (-δ), param2D_zero_mem_inactiveMarginRegion x δ⟩

/-- For $\delta > 0$, `activeMarginRegion x δ` is contained in `activeRegion x`. -/
theorem activeMarginRegion_subset_activeRegion {x δ : ℝ} (hδ : 0 < δ) :
    activeMarginRegion x δ ⊆ activeRegion x := by
  intro θ hθ
  rw [mem_activeRegion_iff]
  exact lt_of_lt_of_le hδ (mem_activeMarginRegion_iff.mp hθ)

/-- For $\delta > 0$, `inactiveMarginRegion x δ` is contained in `inactiveRegion x`. -/
theorem inactiveMarginRegion_subset_inactiveRegion {x δ : ℝ} (hδ : 0 < δ) :
    inactiveMarginRegion x δ ⊆ inactiveRegion x := by
  intro θ hθ
  rw [mem_inactiveRegion_iff]
  exact lt_of_le_of_lt (mem_inactiveMarginRegion_iff.mp hθ) (neg_lt_zero.mpr hδ)

/-- For $\delta > 0$, `activeMarginRegion x δ` is disjoint from the activation boundary. -/
theorem disjoint_activeMarginRegion_activationBoundary {x δ : ℝ} (hδ : 0 < δ) :
    Disjoint (activeMarginRegion x δ) (activationBoundary x) := by
  rw [Set.disjoint_iff]
  intro θ ⟨h₁, h₂⟩
  simp only [mem_activeMarginRegion_iff, mem_activationBoundary_iff] at h₁ h₂
  linarith

/-- For $\delta > 0$, `inactiveMarginRegion x δ` is disjoint from the activation boundary. -/
theorem disjoint_inactiveMarginRegion_activationBoundary {x δ : ℝ} (hδ : 0 < δ) :
    Disjoint (inactiveMarginRegion x δ) (activationBoundary x) := by
  rw [Set.disjoint_iff]
  intro θ ⟨h₁, h₂⟩
  simp only [mem_inactiveMarginRegion_iff, mem_activationBoundary_iff] at h₁ h₂
  linarith

/-- On the inactive half-space $\{w x + b < 0\}$, the one-step gradient update map for the ReLU
loss is the identity: $T(\theta) = \theta$. -/
theorem gradientUpdateMap_reluLoss_of_neg {x y η : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : preActivation x θ < 0) :
    gradientUpdateMap (reluLoss x y) η θ = θ := by
  rw [gradientUpdateMap_apply, gradient_reluLoss_of_neg hθ, smul_zero, sub_zero]

/-- At any inactive parameter $\theta$, the ReLU gradient update map coincides locally with `id`. -/
theorem eventuallyEq_gradientUpdateMap_reluLoss_of_neg {x y η : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : preActivation x θ < 0) :
    gradientUpdateMap (reluLoss x y) η =ᶠ[𝓝 θ] id := by
  filter_upwards [(isOpen_inactiveRegion x).mem_nhds (mem_inactiveRegion_iff.mpr hθ)] with θ' hθ'
  exact gradientUpdateMap_reluLoss_of_neg (mem_inactiveRegion_iff.mp hθ')

/-- At any inactive parameter $\theta$, the Clarke generalized Jacobian of the ReLU gradient update
map is the singleton $\{I\}$. -/
theorem clarkeJacobian_gradientUpdateMap_reluLoss_of_neg {x y η : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : preActivation x θ < 0) :
    clarkeJacobian (gradientUpdateMap (reluLoss x y) η) θ =
      {ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))} := by
  rw [clarkeJacobian_congr (eventuallyEq_gradientUpdateMap_reluLoss_of_neg hθ), clarkeJacobian_id]

/-- The ReLU gradient update map satisfies `HasUniformClarkeJacobianBound` on `inactiveRegion x`
with constant $\rho = 1$. -/
theorem hasUniformClarkeJacobianBound_gradientUpdateMap_inactiveRegion (x y η : ℝ) :
    HasUniformClarkeJacobianBound (gradientUpdateMap (reluLoss x y) η)
      (inactiveRegion x) 1 where
  rho_nonneg := zero_le_one
  locallyLipschitzOn θ hθ :=
    (hasStrictFDerivAt_id θ).locallyLipschitzAt.congr
      (eventuallyEq_gradientUpdateMap_reluLoss_of_neg (mem_inactiveRegion_iff.mp hθ)).symm
  norm_le θ hθ A hA := by
    rw [clarkeJacobian_gradientUpdateMap_reluLoss_of_neg (mem_inactiveRegion_iff.mp hθ),
      mem_singleton_iff] at hA
    subst hA
    exact ContinuousLinearMap.norm_id_le

/-- For $\delta > 0$, the ReLU gradient update map satisfies `HasUniformClarkeJacobianBound` on the
convex region `inactiveMarginRegion x δ` with constant $\rho = 1$. -/
theorem hasUniformClarkeJacobianBound_gradientUpdateMap_inactiveMarginRegion
    {x y η δ : ℝ} (hδ : 0 < δ) :
    HasUniformClarkeJacobianBound (gradientUpdateMap (reluLoss x y) η)
      (inactiveMarginRegion x δ) 1 :=
  (hasUniformClarkeJacobianBound_gradientUpdateMap_inactiveRegion x y η).mono_set
    (inactiveMarginRegion_subset_inactiveRegion hδ)

/-- The constant Fréchet Jacobian $I - \eta (x, 1)(x, 1)^\top$ of the ReLU gradient update map on
the active half-space $\{w x + b > 0\}$, built from Mathlib's canonical
`InnerProductSpace.rankOne`. -/
noncomputable def activeUpdateJacobianCLM (x η : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
    η • InnerProductSpace.rankOne ℝ (featureVec x) (featureVec x)

/-- Unfolding lemma for `activeUpdateJacobianCLM`. -/
theorem activeUpdateJacobianCLM_def (x η : ℝ) :
    activeUpdateJacobianCLM x η =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        η • InnerProductSpace.rankOne ℝ (featureVec x) (featureVec x) := by rfl

/-- Evaluation of `activeUpdateJacobianCLM x η` on a vector $v \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem activeUpdateJacobianCLM_apply (x η : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    activeUpdateJacobianCLM x η v = v - (η * ⟪featureVec x, v⟫) • featureVec x := by
  simp [activeUpdateJacobianCLM, InnerProductSpace.rankOne_apply, smul_smul]

/-- Exact quadratic norm identity for the active update Jacobian operator:
$\|(I - \eta u u^\top) v\|^2 = \|v\|^2 - \eta (2 - \eta \|u\|^2) \langle u, v \rangle^2$
where $u = (x, 1)$. -/
theorem norm_activeUpdateJacobianCLM_apply_sq (x η : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖activeUpdateJacobianCLM x η v‖ ^ 2 =
      ‖v‖ ^ 2 - η * (2 - η * ‖featureVec x‖ ^ 2) * ⟪featureVec x, v⟫ ^ 2 := by
  rw [activeUpdateJacobianCLM_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, real_inner_smul_right, real_inner_comm v (featureVec x)]
  ring

/-- When $0 \le \eta$ and $\eta \|(x, 1)\|^2 \le 2$, the active update Jacobian operator
$I - \eta (x, 1)(x, 1)^\top$ is non-expansive ($\|I - \eta (x, 1)(x, 1)^\top\| \le 1$). -/
theorem norm_activeUpdateJacobianCLM_le_one {x η : ℝ}
    (hη_nonneg : 0 ≤ η) (hη_le : η * ‖featureVec x‖ ^ 2 ≤ 2) :
    ‖activeUpdateJacobianCLM x η‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  have h_sq : ‖activeUpdateJacobianCLM x η v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_activeUpdateJacobianCLM_apply_sq]
    have h_term : 0 ≤ η * (2 - η * ‖featureVec x‖ ^ 2) * ⟪featureVec x, v⟫ ^ 2 :=
      mul_nonneg (mul_nonneg hη_nonneg (sub_nonneg.mpr hη_le)) (sq_nonneg _)
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg v) (by simpa [sq] using h_sq)

/-- On the active half-space $\{w x + b > 0\}$, the ReLU gradient update map agrees with the
affine transformation $\theta \mapsto (I - \eta (x, 1)(x, 1)^\top)\theta + \eta y (x, 1)$. -/
theorem gradientUpdateMap_reluLoss_of_pos {x y η : ℝ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hθ : 0 < preActivation x θ) :
    gradientUpdateMap (reluLoss x y) η θ =
      activeUpdateJacobianCLM x η θ + (η * y) • featureVec x := by
  rw [gradientUpdateMap_apply, gradient_reluLoss_of_pos hθ, activeUpdateJacobianCLM_apply,
    ← preActivation_eq_inner_left]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- At any active parameter $\theta$, the ReLU gradient update map coincides locally with the
affine map $\theta' \mapsto \mathrm{activeUpdateJacobianCLM}\,x\,\eta\,\theta' + \eta y (x, 1)$. -/
theorem eventuallyEq_gradientUpdateMap_reluLoss_of_pos {x y η : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < preActivation x θ) :
    gradientUpdateMap (reluLoss x y) η =ᶠ[𝓝 θ]
      fun θ' ↦ activeUpdateJacobianCLM x η θ' + (η * y) • featureVec x := by
  filter_upwards [(isOpen_activeRegion x).mem_nhds (mem_activeRegion_iff.mpr hθ)] with θ' hθ'
  exact gradientUpdateMap_reluLoss_of_pos (mem_activeRegion_iff.mp hθ')

/-- At any active parameter $\theta$, the Clarke generalized Jacobian of the ReLU gradient update
map is the singleton $\{\mathrm{activeUpdateJacobianCLM}\,x\,\eta\}$. -/
theorem clarkeJacobian_gradientUpdateMap_reluLoss_of_pos {x y η : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < preActivation x θ) :
    clarkeJacobian (gradientUpdateMap (reluLoss x y) η) θ =
      {activeUpdateJacobianCLM x η} := by
  have h_strict :
      HasStrictFDerivAt
        (fun θ' ↦ activeUpdateJacobianCLM x η θ' + (η * y) • featureVec x)
        (activeUpdateJacobianCLM x η) θ :=
    (activeUpdateJacobianCLM x η).hasStrictFDerivAt.add_const ((η * y) • featureVec x)
  rw [clarkeJacobian_congr (eventuallyEq_gradientUpdateMap_reluLoss_of_pos hθ),
    h_strict.clarkeJacobian_eq_singleton]

/-- When $0 \le \eta$ and $\eta \|(x, 1)\|^2 \le 2$, the ReLU gradient update map satisfies
`HasUniformClarkeJacobianBound` on `activeRegion x` with constant $\rho = 1$. -/
theorem hasUniformClarkeJacobianBound_gradientUpdateMap_activeRegion
    {x y η : ℝ} (hη_nonneg : 0 ≤ η) (hη_le : η * ‖featureVec x‖ ^ 2 ≤ 2) :
    HasUniformClarkeJacobianBound (gradientUpdateMap (reluLoss x y) η)
      (activeRegion x) 1 where
  rho_nonneg := zero_le_one
  locallyLipschitzOn θ hθ :=
    (((activeUpdateJacobianCLM x η).hasStrictFDerivAt (x := θ)).add_const
      ((η * y) • featureVec x)).locallyLipschitzAt.congr
      (eventuallyEq_gradientUpdateMap_reluLoss_of_pos (mem_activeRegion_iff.mp hθ)).symm
  norm_le θ hθ A hA := by
    rw [clarkeJacobian_gradientUpdateMap_reluLoss_of_pos (mem_activeRegion_iff.mp hθ),
      mem_singleton_iff] at hA
    subst hA
    exact norm_activeUpdateJacobianCLM_le_one hη_nonneg hη_le

/-- For $\delta > 0$, $0 \le \eta$, and $\eta \|(x, 1)\|^2 \le 1$, the ReLU gradient update map
satisfies `HasUniformClarkeJacobianBound` on the convex active margin region
`activeMarginRegion x δ` with constant $\rho = 1$. -/
theorem hasUniformClarkeJacobianBound_gradientUpdateMap_activeMarginRegion
    {x y η δ : ℝ} (hδ : 0 < δ) (hη_nonneg : 0 ≤ η)
    (hη_le : η * ‖featureVec x‖ ^ 2 ≤ 1) :
    HasUniformClarkeJacobianBound (gradientUpdateMap (reluLoss x y) η)
      (activeMarginRegion x δ) 1 :=
  (hasUniformClarkeJacobianBound_gradientUpdateMap_activeRegion (y := y) hη_nonneg
    (by linarith)).mono_set (activeMarginRegion_subset_activeRegion hδ)

/-! ### Joint Non-Vacuity Witness for Proposition 2 ($\rho < 1$ on a ReLU Gradient Update Map) -/

/-- Two-datum empirical ReLU squared-error loss on $\mathbb{R}^2$:
$\mathcal{L}_{\mathrm{emp}}(\theta) = \frac{1}{2}(\sigma(w + b) - 4)^2 +
\frac{1}{2}(\sigma(-w + b) - 4)^2$. Because $(1, 1)$ and $(-1, 1)$ span $\mathbb{R}^2$, its
Hessian on the jointly active region $\{w + b > 0, -w + b > 0\}$ is $2 I$, making the gradient
descent map at $\eta = 1/4$ a genuine strict contraction with $\rho = 1/2 < 1$. -/
noncomputable def twoDatumReluLoss (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  reluLoss 1 4 θ + reluLoss (-1) 4 θ

/-- Unfolding lemma for `twoDatumReluLoss`. -/
theorem twoDatumReluLoss_def (θ : EuclideanSpace ℝ (Fin 2)) :
    twoDatumReluLoss θ = reluLoss 1 4 θ + reluLoss (-1) 4 θ := by rfl

/-- The convex jointly active margin region
$\mathcal{D} = \{\theta \in \mathbb{R}^2 \mid w + b \ge 1 \text{ and } -w + b \ge 1\}$
for `twoDatumReluLoss`. -/
def twoDatumActiveMarginRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  activeMarginRegion 1 1 ∩ activeMarginRegion (-1) 1

/-- Unfolding lemma for `twoDatumActiveMarginRegion`. -/
theorem twoDatumActiveMarginRegion_def :
    twoDatumActiveMarginRegion = activeMarginRegion 1 1 ∩ activeMarginRegion (-1) 1 := by rfl

/-- `twoDatumActiveMarginRegion` is convex. -/
theorem convex_twoDatumActiveMarginRegion : Convex ℝ twoDatumActiveMarginRegion :=
  (convex_activeMarginRegion 1 1).inter (convex_activeMarginRegion (-1) 1)

/-- Helper: on the open jointly active region $\{w + b > 0\} \cap \{-w + b > 0\}$, the gradient
of `twoDatumReluLoss` equals $2(\theta - (0, 4))$. -/
private theorem gradient_twoDatumReluLoss_of_pos {θ : EuclideanSpace ℝ (Fin 2)}
    (h1 : 0 < preActivation 1 θ) (h2 : 0 < preActivation (-1) θ) :
    gradient twoDatumReluLoss θ = (2 : ℝ) • (θ - param2D 0 4) := by
  have hg1 := hasGradientAt_reluLoss_of_pos (y := 4) h1
  have hg2 := hasGradientAt_reluLoss_of_pos (y := 4) h2
  have hsum : HasGradientAt twoDatumReluLoss
      ((preActivation 1 θ - 4) • featureVec 1 +
        (preActivation (-1) θ - 4) • featureVec (-1)) θ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    have hf1 : HasFDerivAt (reluLoss 1 4)
        (toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((preActivation 1 θ - 4) • featureVec 1)) θ := hg1
    have hf2 : HasFDerivAt (reluLoss (-1) 4)
        (toDual ℝ (EuclideanSpace ℝ (Fin 2))
          ((preActivation (-1) θ - 4) • featureVec (-1))) θ := hg2
    exact hf1.add hf2
  rw [hsum.gradient]
  ext i
  fin_cases i
  · simp [preActivation_def, featureVec_zero, param2D_zero]
    ring
  · simp [preActivation_def, featureVec_one, param2D_one]
    ring

/-- Helper: on the open jointly active region, `gradientUpdateMap twoDatumReluLoss (1 / 4)` equals
the strict affine contraction $\theta \mapsto \frac{1}{2}\theta + (0, 2)$. -/
private theorem gradientUpdateMap_twoDatumReluLoss_of_pos {θ : EuclideanSpace ℝ (Fin 2)}
    (h1 : 0 < preActivation 1 θ) (h2 : 0 < preActivation (-1) θ) :
    gradientUpdateMap twoDatumReluLoss (1 / 4) θ = (1 / 2 : ℝ) • θ + param2D 0 2 := by
  rw [gradientUpdateMap_apply, gradient_twoDatumReluLoss_of_pos h1 h2]
  ext i
  fin_cases i
  · simp [param2D_zero]
    ring
  · simp [param2D_one]
    ring

/-- **Joint non-vacuity witness for Proposition 2 with $\rho = 1/2 < 1$**: on the convex region
$\mathcal{D} = \{w + b \ge 1, -w + b \ge 1\} \subset \mathbb{R}^2$, the gradient-descent update
map $T(\theta) = \theta - \frac{1}{4}\nabla \mathcal{L}_{\mathrm{emp}}(\theta)$ of
`twoDatumReluLoss` satisfies `HasUniformClarkeJacobianBound T D (1 / 2)` with $\rho = 1/2 < 1$,
leaves $\mathcal{D}$ positively invariant, and drives distinct trajectories from
$\theta_0 = (1, 3) \in \mathcal{D}$ and $\theta'_0 = (-1, 3) \in \mathcal{D}$ together at the
exponential rate $\|\theta_t - \theta'_t\| \le (1/2)^t \|\theta_0 - \theta'_0\| \to 0$. -/
theorem exists_relu_strict_contraction_witness_prop2 :
    let T := gradientUpdateMap twoDatumReluLoss (1 / 4)
    let D := twoDatumActiveMarginRegion
    let ρ : ℝ := 1 / 2
    let θ₀ := param2D 1 3
    let θ₀' := param2D (-1) 3
    Convex ℝ D ∧ ρ < 1 ∧ θ₀ ≠ θ₀' ∧
      HasUniformClarkeJacobianBound T D ρ ∧
      (∀ t : ℕ, gradientTrajectory twoDatumReluLoss (1 / 4) θ₀ t ∈ D ∧
        gradientTrajectory twoDatumReluLoss (1 / 4) θ₀' t ∈ D) ∧
      (∀ t : ℕ,
        ‖gradientTrajectory twoDatumReluLoss (1 / 4) θ₀ t -
          gradientTrajectory twoDatumReluLoss (1 / 4) θ₀' t‖ ≤ ρ ^ t * ‖θ₀ - θ₀'‖) ∧
      Tendsto (fun t : ℕ ↦
        ‖gradientTrajectory twoDatumReluLoss (1 / 4) θ₀ t -
          gradientTrajectory twoDatumReluLoss (1 / 4) θ₀' t‖) atTop (𝓝 0) := by
  dsimp only
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hA_norm : ‖A‖ ≤ (1 / 2 : ℝ) := by
    dsimp [A]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have h_ev : ∀ θ ∈ twoDatumActiveMarginRegion,
      gradientUpdateMap twoDatumReluLoss (1 / 4) =ᶠ[𝓝 θ]
        fun θ' ↦ A θ' + param2D 0 2 := by
    intro θ hθ
    have h1 : θ ∈ activeRegion 1 := activeMarginRegion_subset_activeRegion zero_lt_one hθ.1
    have h2 : θ ∈ activeRegion (-1) := activeMarginRegion_subset_activeRegion zero_lt_one hθ.2
    have hopen : IsOpen (activeRegion 1 ∩ activeRegion (-1)) :=
      (isOpen_activeRegion 1).inter (isOpen_activeRegion (-1))
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with θ' hθ'
    exact gradientUpdateMap_twoDatumReluLoss_of_pos
      (mem_activeRegion_iff.mp hθ'.1) (mem_activeRegion_iff.mp hθ'.2)
  have h_strict (θ : EuclideanSpace ℝ (Fin 2)) :
      HasStrictFDerivAt (fun θ' ↦ A θ' + param2D 0 2) A θ :=
    A.hasStrictFDerivAt.add_const (param2D 0 2)
  have h_bound :
      HasUniformClarkeJacobianBound (gradientUpdateMap twoDatumReluLoss (1 / 4))
        twoDatumActiveMarginRegion (1 / 2) := by
    refine ⟨by norm_num, fun θ hθ ↦ ?_, fun θ hθ M hM ↦ ?_⟩
    · exact (h_strict θ).locallyLipschitzAt.congr (h_ev θ hθ).symm
    · rw [clarkeJacobian_congr (h_ev θ hθ), (h_strict θ).clarkeJacobian_eq_singleton,
        mem_singleton_iff] at hM
      subst hM
      exact hA_norm
  have h_inv : ∀ θ ∈ twoDatumActiveMarginRegion,
      gradientUpdateMap twoDatumReluLoss (1 / 4) θ ∈ twoDatumActiveMarginRegion := by
    intro θ hθ
    have h1 : 1 ≤ preActivation 1 θ := mem_activeMarginRegion_iff.mp hθ.1
    have h2 : 1 ≤ preActivation (-1) θ := mem_activeMarginRegion_iff.mp hθ.2
    rw [gradientUpdateMap_twoDatumReluLoss_of_pos (by linarith) (by linarith)]
    refine ⟨?_, ?_⟩
    · rw [mem_activeMarginRegion_iff, preActivation_add, preActivation_smul, preActivation_param2D]
      linarith
    · rw [mem_activeMarginRegion_iff, preActivation_add, preActivation_smul, preActivation_param2D]
      linarith
  have hθ₀_mem : param2D 1 3 ∈ twoDatumActiveMarginRegion := by
    refine ⟨?_, ?_⟩
    · simp [preActivation_param2D]
    · simp [preActivation_param2D]; norm_num
  have hθ₀'_mem : param2D (-1) 3 ∈ twoDatumActiveMarginRegion := by
    refine ⟨?_, ?_⟩
    · simp [preActivation_param2D]; norm_num
    · simp [preActivation_param2D]
  have h_mem_all : ∀ t : ℕ,
      gradientTrajectory twoDatumReluLoss (1 / 4) (param2D 1 3) t ∈ twoDatumActiveMarginRegion ∧
        gradientTrajectory twoDatumReluLoss (1 / 4) (param2D (-1) 3) t ∈
          twoDatumActiveMarginRegion := by
    intro t
    induction t with
    | zero => simpa [gradientTrajectory_zero] using ⟨hθ₀_mem, hθ₀'_mem⟩
    | succ t ih =>
      rw [gradientTrajectory_succ, gradientTrajectory_succ]
      exact ⟨h_inv _ ih.1, h_inv _ ih.2⟩
  have h_ne : param2D 1 3 ≠ param2D (-1) 3 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [param2D_zero] at h0
    norm_num at h0
  refine ⟨convex_twoDatumActiveMarginRegion, by norm_num, h_ne, h_bound, h_mem_all, fun t ↦ ?_, ?_⟩
  · exact norm_trajectory_sub_le_of_convex h_bound convex_twoDatumActiveMarginRegion
      (fun k _ ↦ h_mem_all k)
  · exact tendsto_norm_trajectory_sub_zero_of_convex h_bound convex_twoDatumActiveMarginRegion
      (by norm_num) h_mem_all

/-! ### Non-Convex Region Counterexamples When the Segment Crosses the Boundary -/

/-- The two-component bilateral margin region
$\mathcal{D} = \{\theta \in \mathbb{R}^2 \mid |w x + b| \ge \delta\}$, which stays at positive
distance from the activation boundary $\{w x + b = 0\}$ for $\delta > 0$ but is disconnected and
non-convex. -/
def bilateralMarginRegion (x δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | δ ≤ |preActivation x θ|}

/-- Unfolding lemma for `bilateralMarginRegion`. -/
theorem bilateralMarginRegion_def (x δ : ℝ) :
    bilateralMarginRegion x δ = {θ | δ ≤ |preActivation x θ|} := by rfl

/-- Membership characterization for `bilateralMarginRegion`. -/
@[simp, grind =]
theorem mem_bilateralMarginRegion_iff {x δ : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ bilateralMarginRegion x δ ↔ δ ≤ |preActivation x θ| := Iff.rfl

/-- `bilateralMarginRegion x δ` is the union of `activeMarginRegion x δ` and
`inactiveMarginRegion x δ`. -/
theorem bilateralMarginRegion_eq_union (x δ : ℝ) :
    bilateralMarginRegion x δ = activeMarginRegion x δ ∪ inactiveMarginRegion x δ := by
  ext θ
  simp only [mem_bilateralMarginRegion_iff, mem_union, mem_activeMarginRegion_iff,
    mem_inactiveMarginRegion_iff, le_abs, le_neg]

/-- For $\delta > 0$, `bilateralMarginRegion x δ` is disjoint from the activation boundary
$\{w x + b = 0\}$. -/
theorem disjoint_bilateralMarginRegion_activationBoundary {x δ : ℝ} (hδ : 0 < δ) :
    Disjoint (bilateralMarginRegion x δ) (activationBoundary x) := by
  rw [bilateralMarginRegion_eq_union]
  exact (disjoint_activeMarginRegion_activationBoundary hδ).union_left
    (disjoint_inactiveMarginRegion_activationBoundary hδ)

/-- For $\delta > 0$, $0 \le \eta$, and $\eta \|(x, 1)\|^2 \le 2$, the ReLU gradient update map
satisfies `HasUniformClarkeJacobianBound` on `bilateralMarginRegion x δ` with constant
$\rho = 1$. -/
theorem hasUniformClarkeJacobianBound_gradientUpdateMap_bilateralMarginRegion
    {x y η δ : ℝ} (hδ : 0 < δ) (hη_nonneg : 0 ≤ η)
    (hη_le : η * ‖featureVec x‖ ^ 2 ≤ 2) :
    HasUniformClarkeJacobianBound (gradientUpdateMap (reluLoss x y) η)
      (bilateralMarginRegion x δ) 1 := by
  have h_act :=
    (hasUniformClarkeJacobianBound_gradientUpdateMap_activeRegion (y := y) hη_nonneg hη_le).mono_set
      (activeMarginRegion_subset_activeRegion hδ)
  have h_inact :=
    hasUniformClarkeJacobianBound_gradientUpdateMap_inactiveMarginRegion (x := x) (y := y)
      (η := η) hδ
  refine ⟨zero_le_one, fun θ hθ ↦ ?_, fun θ hθ A hA ↦ ?_⟩
  · rw [bilateralMarginRegion_eq_union] at hθ
    exact hθ.elim (h_act.locallyLipschitzOn θ) (h_inact.locallyLipschitzOn θ)
  · rw [bilateralMarginRegion_eq_union] at hθ
    exact hθ.elim (fun h1 ↦ h_act.norm_le θ h1 A hA) (fun h2 ↦ h_inact.norm_le θ h2 A hA)

/-- Without convexity of $\mathcal{D}$ (or $[\theta, \theta'] \subseteq \mathcal{D}$), the
one-neuron ReLU gradient update map $T$ for $x = 1$, $y = -4$, $\eta = 1/2$ on the bilateral margin
region $\mathcal{D} = \{|w + b| \ge 1\}$ satisfies `HasUniformClarkeJacobianBound T D 1`, yet
violates $\|T(\theta) - T(\theta')\| \le 1 \cdot \|\theta - \theta'\|$ at
$\theta = (1, 0) \in \mathcal{D}$ and $\theta' = (-1, 0) \in \mathcal{D}$. -/
theorem exists_reluUpdate_nonconvex_counterexample_prop2 :
    let T := gradientUpdateMap (reluLoss 1 (-4)) (1 / 2)
    let D := bilateralMarginRegion 1 1
    let θ := param2D 1 0
    let θ' := param2D (-1) 0
    Disjoint D (activationBoundary 1) ∧
      HasUniformClarkeJacobianBound T D 1 ∧
      θ ∈ D ∧ θ' ∈ D ∧
      1 * ‖θ - θ'‖ < ‖T θ - T θ'‖ := by
  dsimp only
  have h_disj : Disjoint (bilateralMarginRegion 1 1) (activationBoundary 1) :=
    disjoint_bilateralMarginRegion_activationBoundary zero_lt_one
  have h_bound :
      HasUniformClarkeJacobianBound (gradientUpdateMap (reluLoss 1 (-4)) (1 / 2))
        (bilateralMarginRegion 1 1) 1 := by
    refine hasUniformClarkeJacobianBound_gradientUpdateMap_bilateralMarginRegion
      zero_lt_one (by norm_num) ?_
    rw [norm_featureVec_sq]
    norm_num
  have hθ_mem : param2D 1 0 ∈ bilateralMarginRegion 1 1 := by
    simp [bilateralMarginRegion]
  have hθ'_mem : param2D (-1) 0 ∈ bilateralMarginRegion 1 1 := by
    simp [bilateralMarginRegion]
  have hθ_pos : 0 < preActivation 1 (param2D 1 0) := by
    simp [preActivation_param2D]
  have hθ'_neg : preActivation 1 (param2D (-1) 0) < 0 := by
    simp [preActivation_param2D]
  have hTθ :
      gradientUpdateMap (reluLoss 1 (-4)) (1 / 2) (param2D 1 0) =
        param2D (-3 / 2) (-5 / 2) := by
    rw [gradientUpdateMap_apply, gradient_reluLoss_of_pos hθ_pos, preActivation_param2D,
      featureVec_def, ← param2D_smul, ← param2D_smul, ← param2D_sub]
    ring_nf
  have hTθ' :
      gradientUpdateMap (reluLoss 1 (-4)) (1 / 2) (param2D (-1) 0) =
        param2D (-1) 0 :=
    gradientUpdateMap_reluLoss_of_neg hθ'_neg
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_diff_θ : ‖param2D 1 0 - param2D (-1) 0‖ = 2 := by
    rw [← param2D_sub, norm_param2D]
    norm_num
    exact h4
  have h_diff_T :
      ‖gradientUpdateMap (reluLoss 1 (-4)) (1 / 2) (param2D 1 0) -
        gradientUpdateMap (reluLoss 1 (-4)) (1 / 2) (param2D (-1) 0)‖ = √(13 / 2) := by
    rw [hTθ, hTθ', ← param2D_sub, norm_param2D]
    norm_num
  refine ⟨h_disj, h_bound, hθ_mem, hθ'_mem, ?_⟩
  rw [h_diff_θ, h_diff_T, one_mul]
  conv_lhs => rw [← h4]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Symmetric 1D two-neuron ReLU squared-error loss
$\mathcal{L}_{\mathrm{sym}}(\theta) = \frac{1}{2}(\sigma(\theta) - 3)^2 +
\frac{1}{2}(\sigma(-\theta) - 3)^2$, whose gradient-descent update map at step size $\eta = 1/2$
is strictly contractive ($\rho = 1/2 < 1$) on each connected component of
$\mathcal{D} = (-\infty, -1] \cup [1, \infty)$ yet fixes both $\theta_0 = 3$ and $\theta'_0 = -3$.
-/
noncomputable def symmetricTwoNeuronReluLoss (θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (relu θ - 3) ^ 2 + (1 / 2 : ℝ) * (relu (-θ) - 3) ^ 2

/-- Unfolding lemma for `symmetricTwoNeuronReluLoss`. -/
theorem symmetricTwoNeuronReluLoss_def (θ : ℝ) :
    symmetricTwoNeuronReluLoss θ =
      (1 / 2 : ℝ) * (relu θ - 3) ^ 2 + (1 / 2 : ℝ) * (relu (-θ) - 3) ^ 2 := by rfl

/-- Helper: on $(0, \infty)$, `gradient symmetricTwoNeuronReluLoss θ = θ - 3`. -/
private theorem gradient_symmetricTwoNeuronReluLoss_of_pos {θ : ℝ} (hθ : 0 < θ) :
    gradient symmetricTwoNeuronReluLoss θ = θ - 3 := by
  have h_eq : symmetricTwoNeuronReluLoss =ᶠ[𝓝 θ]
      fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 3) ^ 2 + (9 / 2 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hθ] with z hz
    rw [symmetricTwoNeuronReluLoss_def, relu_of_pos hz, relu_of_neg (neg_lt_zero.mpr hz)]
    ring
  have hd : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 3) ^ 2 + (9 / 2 : ℝ)) (θ - 3) θ := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z - 3) 1 θ := (hasDerivAt_id θ).sub_const 3
    have h2 : HasDerivAt (fun z : ℝ ↦ (z - 3) ^ 2) (2 * (θ - 3)) θ := by
      convert h1.mul h1 using 1
      · ext z; simp only [Pi.mul_apply]; ring
      · ring
    have h3 := (h2.const_mul (1 / 2 : ℝ)).add_const (9 / 2 : ℝ)
    convert h3 using 1
    ring
  have hg : HasGradientAt symmetricTwoNeuronReluLoss (θ - 3) θ := by
    refine HasGradientAt.congr_of_eventuallyEq ?_ h_eq
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd.hasFDerivAt using 1
    ext
    simp [toDual_apply_apply, mul_comm]
  exact hg.gradient

/-- Helper: on $(-\infty, 0)$, `gradient symmetricTwoNeuronReluLoss θ = θ + 3`. -/
private theorem gradient_symmetricTwoNeuronReluLoss_of_neg {θ : ℝ} (hθ : θ < 0) :
    gradient symmetricTwoNeuronReluLoss θ = θ + 3 := by
  have h_eq : symmetricTwoNeuronReluLoss =ᶠ[𝓝 θ]
      fun z : ℝ ↦ (9 / 2 : ℝ) + (1 / 2 : ℝ) * (z + 3) ^ 2 := by
    filter_upwards [isOpen_Iio.mem_nhds hθ] with z hz
    rw [symmetricTwoNeuronReluLoss_def, relu_of_neg hz, relu_of_pos (neg_pos.mpr hz)]
    ring
  have hd : HasDerivAt (fun z : ℝ ↦ (9 / 2 : ℝ) + (1 / 2 : ℝ) * (z + 3) ^ 2) (θ + 3) θ := by
    have h1 : HasDerivAt (fun z : ℝ ↦ z + 3) 1 θ := (hasDerivAt_id θ).add_const 3
    have h2 : HasDerivAt (fun z : ℝ ↦ (z + 3) ^ 2) (2 * (θ + 3)) θ := by
      convert h1.mul h1 using 1
      · ext z; simp only [Pi.mul_apply]; ring
      · ring
    have h3 := (h2.const_mul (1 / 2 : ℝ)).const_add (9 / 2 : ℝ)
    convert h3 using 1
    ring
  have hg : HasGradientAt symmetricTwoNeuronReluLoss (θ + 3) θ := by
    refine HasGradientAt.congr_of_eventuallyEq ?_ h_eq
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hd.hasFDerivAt using 1
    ext
    simp [toDual_apply_apply, mul_comm]
  exact hg.gradient

/-- Helper: on $(0, \infty)$, the gradient update map at $\eta = 1/2$ is
$\theta \mapsto \frac{1}{2}\theta + \frac{3}{2}$. -/
private theorem gradientUpdateMap_symmetricTwoNeuronReluLoss_of_pos {θ : ℝ} (hθ : 0 < θ) :
    gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2) θ = (1 / 2 : ℝ) * θ + 3 / 2 := by
  rw [gradientUpdateMap_apply, gradient_symmetricTwoNeuronReluLoss_of_pos hθ, smul_eq_mul]
  ring

/-- Helper: on $(-\infty, 0)$, the gradient update map at $\eta = 1/2$ is
$\theta \mapsto \frac{1}{2}\theta - \frac{3}{2}$. -/
private theorem gradientUpdateMap_symmetricTwoNeuronReluLoss_of_neg {θ : ℝ} (hθ : θ < 0) :
    gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2) θ = (1 / 2 : ℝ) * θ - 3 / 2 := by
  rw [gradientUpdateMap_apply, gradient_symmetricTwoNeuronReluLoss_of_neg hθ, smul_eq_mul]
  ring

/-- Helper: the operator norm of $\frac{1}{2} I : \mathbb{R} \toL[\mathbb{R}] \mathbb{R}$ is
at most $1/2$. -/
private theorem norm_half_id_clm_le :
    ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ (1 / 2 : ℝ) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le

/-- **Strict-contraction ($\rho = 1/2 < 1$) ReLU gradient-update counterexample on a non-convex
region**: on $\mathcal{D} = (-\infty, -1] \cup [1, \infty) \subset \mathbb{R}$, the genuine ReLU
gradient-descent update map `gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2)` satisfies
`HasUniformClarkeJacobianBound` on $\mathcal{D}$ with $\rho = 1/2 < 1$, and its trajectories
`gradientTrajectory symmetricTwoNeuronReluLoss (1 / 2)` initialized at
$\theta_0 = 3 \in \mathcal{D}$ and $\theta'_0 = -3 \in \mathcal{D}$ remain in $\mathcal{D}$ for
all $t \in \mathbb{N}$, yet $\|\theta_t - \theta'_t\| = 6 > (1/2)^t \|\theta_0 - \theta'_0\|$
for every $t \ge 1$. -/
theorem exists_strict_contraction_nonconvex_counterexample_prop2 :
    let T := gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2)
    let D : Set ℝ := Iic (-1) ∪ Ici 1
    let ρ : ℝ := 1 / 2
    let θ₀ : ℝ := 3
    let θ₀' : ℝ := -3
    ρ < 1 ∧
      HasUniformClarkeJacobianBound T D ρ ∧
      (∀ t : ℕ, gradientTrajectory symmetricTwoNeuronReluLoss (1 / 2) θ₀ t ∈ D ∧
        gradientTrajectory symmetricTwoNeuronReluLoss (1 / 2) θ₀' t ∈ D) ∧
      (∀ t ≥ 1,
        ρ ^ t * ‖θ₀ - θ₀'‖ <
          ‖gradientTrajectory symmetricTwoNeuronReluLoss (1 / 2) θ₀ t -
            gradientTrajectory symmetricTwoNeuronReluLoss (1 / 2) θ₀' t‖) := by
  dsimp only
  have h_pos_strict (θ : ℝ) :
      HasStrictFDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z + 3 / 2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) θ := by
    simpa [smul_eq_mul] using
      ((ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt (x := θ)).const_smul (1 / 2 : ℝ) |>.add_const
        (3 / 2 : ℝ)
  have h_neg_strict (θ : ℝ) :
      HasStrictFDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z - 3 / 2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) θ := by
    simpa [smul_eq_mul, sub_eq_add_neg] using
      ((ContinuousLinearMap.id ℝ ℝ).hasStrictFDerivAt (x := θ)).const_smul (1 / 2 : ℝ) |>.add_const
        (-3 / 2 : ℝ)
  have h_ev_pos {θ : ℝ} (hθ : 1 ≤ θ) :
      gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2) =ᶠ[𝓝 θ]
        fun z : ℝ ↦ (1 / 2 : ℝ) * z + 3 / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (0 : ℝ) < θ)] with z hz
    exact gradientUpdateMap_symmetricTwoNeuronReluLoss_of_pos hz
  have h_ev_neg {θ : ℝ} (hθ : θ ≤ -1) :
      gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2) =ᶠ[𝓝 θ]
        fun z : ℝ ↦ (1 / 2 : ℝ) * z - 3 / 2 := by
    filter_upwards [isOpen_Iio.mem_nhds (by linarith : θ < 0)] with z hz
    exact gradientUpdateMap_symmetricTwoNeuronReluLoss_of_neg hz
  have h_bound :
      HasUniformClarkeJacobianBound (gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2))
        (Iic (-1) ∪ Ici 1) (1 / 2) := by
    refine ⟨by norm_num, fun θ hθ ↦ ?_, fun θ hθ A hA ↦ ?_⟩
    · rcases hθ with h_le | h_ge
      · exact (h_neg_strict θ).locallyLipschitzAt.congr (h_ev_neg h_le).symm
      · exact (h_pos_strict θ).locallyLipschitzAt.congr (h_ev_pos h_ge).symm
    · rcases hθ with h_le | h_ge
      · rw [clarkeJacobian_congr (h_ev_neg h_le), (h_neg_strict θ).clarkeJacobian_eq_singleton,
          mem_singleton_iff] at hA
        subst hA
        exact norm_half_id_clm_le
      · rw [clarkeJacobian_congr (h_ev_pos h_ge), (h_pos_strict θ).clarkeJacobian_eq_singleton,
          mem_singleton_iff] at hA
        subst hA
        exact norm_half_id_clm_le
  have h_fix_pos :
      Function.IsFixedPt (gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2)) 3 := by
    change gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2) 3 = 3
    rw [gradientUpdateMap_symmetricTwoNeuronReluLoss_of_pos (by norm_num)]
    norm_num
  have h_fix_neg :
      Function.IsFixedPt (gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2)) (-3) := by
    change gradientUpdateMap symmetricTwoNeuronReluLoss (1 / 2) (-3) = -3
    rw [gradientUpdateMap_symmetricTwoNeuronReluLoss_of_neg (by norm_num)]
    norm_num
  refine ⟨by norm_num, h_bound, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [gradientTrajectory_def, gradientTrajectory_def, h_fix_pos.iterate t, h_fix_neg.iterate t]
    exact ⟨Or.inr (by norm_num), Or.inl (by norm_num)⟩
  · rw [gradientTrajectory_def, gradientTrajectory_def, h_fix_pos.iterate t, h_fix_neg.iterate t]
    have h_norm : ‖(3 : ℝ) - (-3 : ℝ)‖ = 6 := by
      rw [Real.norm_eq_abs]
      norm_num
    rw [h_norm]
    have h_pow_le : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    linarith

end Papers.arxiv_2512_22055
