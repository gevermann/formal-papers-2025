module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Blondeel, Lorenzo Pareschi, and Giovanni Samaey, "Collective Annealing by Switching
Temperatures: a Boltzmann-type framework", arXiv:2512.13522, https://arxiv.org/abs/2512.13522.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.ConsensusBased.Benchmarks
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2512_13522.ParticleDynamics

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Implementation Aspects and Numerical Benchmarks for Collective Annealing

This module formalizes Section 4 and Section 5 of Blondeel, Pareschi, and Samaey
(*Collective Annealing by Switching Temperatures: a Boltzmann-type framework*,
`arXiv:2512.13522`):

1. **Best particle, admissible ensemble average, and error metrics**: the canonical best particle
   position `Papers.«arxiv-2512.13522».bestParticle` and its temperature
   `Papers.«arxiv-2512.13522».bestParticleTemp` (built on `bestParticleIdx`), the
   unit hypercube admissible index set `Papers.«arxiv-2512.13522».admissibleIndices` and
   admissible particle mean `Papers.«arxiv-2512.13522».admissibleMean` with hypercube invariance,
   the coordinatewise mean squared error `Papers.«arxiv-2512.13522».meanSquaredError` and its
   Euclidean norm characterization, and the empirical run average
   `Papers.«arxiv-2512.13522».monteCarloMean`.
2. **Stochastic integer rounding**: the probability mass function
   `Papers.«arxiv-2512.13522».iroundPMF` on `ℕ` implementing unbiased stochastic rounding of any
   nonnegative real number `x`, together with support bounds, exact reduction to `PMF.pure` on
   natural numbers, unbiasedness (exact expectation `x`), exact variance
   `(x - ⌊x⌋₊)(⌊x⌋₊ + 1 - x)`, the sharp variance bound `≤ 1 / 4`, and the interaction-scaled
   collision-count distribution `Papers.«arxiv-2512.13522».scaledCollisionCountPMF`.
3. **Nanbu–Babovsky discrete ensemble update and invariants**: the finite particle ensemble
   `Papers.«arxiv-2512.13522».Ensemble`, disjoint pair matchings
   `Papers.«arxiv-2512.13522».IsDisjointMatching` and existence of size-`k` disjoint matchings
   `Papers.«arxiv-2512.13522».exists_isDisjointMatching_card`, the temperature interaction step
   `Papers.«arxiv-2512.13522».nanbuTempStep` and full exploration–interaction step
   `Papers.«arxiv-2512.13522».nanbuStep`, pointwise evaluation on left, right, and unselected
   particles, preservation of nonnegative temperatures (`nanbuTempStep_nonneg_of_bound` and
   `nanbuStep_temp_nonneg`), exact total-temperature dissipation in the noise-free regime,
   conservation at `λ = μ`, and monotone cooling when `μ ≤ λ`.
4. **Multiplicative temperature noise and uniform temperature initialization**: the linear
   multiplicative noise intensity `Papers.«arxiv-2512.13522».multTempNoise`, sharp nonnegativity
   of both post-interaction temperatures under `a ≤ 1 - λ` and `μ ≤ λ`, the scaled noise support
   `Papers.«arxiv-2512.13522».noiseScaledSupport`, and the variance-parametrized uniform initial
   temperature grid `Papers.«arxiv-2512.13522».uniformTempGrid` with strict monotonicity and exact
   arithmetic mean `Tbar`.
5. **Multimodal benchmark objectives and marginalized hyperparameter metrics**: the
   $d$-dimensional Ackley (`Papers.«arxiv-2512.13522».ackley`) and Rastrigin
   (`Papers.«arxiv-2512.13522».rastrigin`) test functions with continuity, global minimization at
   the origin, quadratic coercivity of Rastrigin, 1D basin derivative and strict monotonicity/
   antitonicity on `[-1/2, 1/2]`, the two-parameter marginalized grid average
   `Papers.«arxiv-2512.13522».marginalizedMetric`, and a concrete 2-dimensional, 2-particle
   benchmark ensemble instantiation connecting Rastrigin, `uniformTempGrid`, `bestParticle`,
   `admissibleMean`, `multTempNoise`, and `nanbuTempStep`.

## Main declarations

* `Papers.«arxiv-2512.13522».bestParticle`, `Papers.«arxiv-2512.13522».bestParticleTemp`,
  `Papers.«arxiv-2512.13522».obj_bestParticle_le`,
  `Papers.«arxiv-2512.13522».obj_bestParticle_eq_inf'`.
* `Papers.«arxiv-2512.13522».admissibleIndices`, `Papers.«arxiv-2512.13522».admissibleMean`,
  `Papers.«arxiv-2512.13522».admissibleMean_mem_unitCube`,
  `Papers.«arxiv-2512.13522».meanSquaredError`,
  `Papers.«arxiv-2512.13522».meanSquaredError_eq_norm_sq_div`,
  `Papers.«arxiv-2512.13522».meanSquaredError_eq_zero_iff`,
  `Papers.«arxiv-2512.13522».meanSquaredError_admissibleMean_le_four`,
  `Papers.«arxiv-2512.13522».monteCarloMean`.
* `Papers.«arxiv-2512.13522».iroundPMF`, `Papers.«arxiv-2512.13522».iroundPMF_natCast`,
  `Papers.«arxiv-2512.13522».expectation_iroundPMF_eq`,
  `Papers.«arxiv-2512.13522».variance_iroundPMF_eq`,
  `Papers.«arxiv-2512.13522».variance_iroundPMF_le`,
  `Papers.«arxiv-2512.13522».scaledCollisionCountPMF`.
* `Papers.«arxiv-2512.13522».Ensemble`, `Papers.«arxiv-2512.13522».IsDisjointMatching`,
  `Papers.«arxiv-2512.13522».exists_isDisjointMatching_card`,
  `Papers.«arxiv-2512.13522».nanbuTempStep`, `Papers.«arxiv-2512.13522».nanbuStep`,
  `Papers.«arxiv-2512.13522».nanbuTempStep_nonneg_of_bound`,
  `Papers.«arxiv-2512.13522».nanbuStep_temp_nonneg`,
  `Papers.«arxiv-2512.13522».sum_nanbuTempStep_sub_eq`,
  `Papers.«arxiv-2512.13522».sum_nanbuTempStep_eq_of_eq`,
  `Papers.«arxiv-2512.13522».sum_nanbuTempStep_le`.
* `Papers.«arxiv-2512.13522».multTempNoise`,
  `Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_sigma_eq_temp`,
  `Papers.«arxiv-2512.13522».noiseScaledSupport`,
  `Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_kappa_le_one`,
  `Papers.«arxiv-2512.13522».tempLow`, `Papers.«arxiv-2512.13522».tempHigh`,
  `Papers.«arxiv-2512.13522».tempLow_lt_Tbar_lt_tempHigh`,
  `Papers.«arxiv-2512.13522».uniformTempGrid`,
  `Papers.«arxiv-2512.13522».uniformTempGrid_strictMono`,
  `Papers.«arxiv-2512.13522».mean_uniformTempGrid_eq`.
* `Papers.«arxiv-2512.13522».ackley`, `Papers.«arxiv-2512.13522».ackley_pos_of_ne_zero`,
  `Papers.«arxiv-2512.13522».ackley_eq_zero_iff`, `Papers.«arxiv-2512.13522».rastrigin`,
  `Papers.«arxiv-2512.13522».norm_sq_le_rastrigin`,
  `Papers.«arxiv-2512.13522».rastrigin_pos_of_ne_zero`,
  `Papers.«arxiv-2512.13522».rastrigin_eq_zero_iff`,
  `Papers.«arxiv-2512.13522».hasDerivAt_rastrigin_coord`,
  `Papers.«arxiv-2512.13522».strictMonoOn_rastrigin_coord_Icc`,
  `Papers.«arxiv-2512.13522».strictAntiOn_rastrigin_coord_Icc`,
  `Papers.«arxiv-2512.13522».marginalizedMetric`,
  `Papers.«arxiv-2512.13522».benchmarkEnsemble2D`,
  `Papers.«arxiv-2512.13522».benchmarkEnsemble2D_properties`.

## Source correspondence

* `main.tex` (`arXiv:2512.13522v2`, Sections 4–5):
  * Section 4, Eq. (4.1): `Papers.«arxiv-2512.13522».bestParticle`,
    `Papers.«arxiv-2512.13522».bestParticleTemp`, `Papers.«arxiv-2512.13522».obj_bestParticle_le`,
    `Papers.«arxiv-2512.13522».obj_bestParticle_eq_inf'`.
  * Eqs. (4.2)–(4.4): `Papers.«arxiv-2512.13522».admissibleIndices`,
    `Papers.«arxiv-2512.13522».admissibleMean`,
    `Papers.«arxiv-2512.13522».admissibleMean_mem_unitCube`,
    `Papers.«arxiv-2512.13522».meanSquaredError`, `Papers.«arxiv-2512.13522».monteCarloMean`.
  * Algorithm 1 (`CAST`): `Papers.«arxiv-2512.13522».iroundPMF`,
    `Papers.«arxiv-2512.13522».expectation_iroundPMF_eq`,
    `Papers.«arxiv-2512.13522».variance_iroundPMF_eq`,
    `Papers.«arxiv-2512.13522».Ensemble`, `Papers.«arxiv-2512.13522».IsDisjointMatching`,
    `Papers.«arxiv-2512.13522».exists_isDisjointMatching_card`,
    `Papers.«arxiv-2512.13522».nanbuTempStep`, `Papers.«arxiv-2512.13522».nanbuStep`,
    `Papers.«arxiv-2512.13522».nanbuStep_temp_nonneg`.
  * Section 4.2 (Eqs. (4.5)–(4.8)): `Papers.«arxiv-2512.13522».multTempNoise`,
    `Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_sigma_eq_temp`,
    `Papers.«arxiv-2512.13522».noiseScaledSupport`,
    `Papers.«arxiv-2512.13522».tempUpdate_nonneg_of_kappa_le_one`.
  * Section 4.3 (Eqs. (4.9)–(4.10)):
    `Papers.«arxiv-2512.13522».scaledCollisionCountPMF`, `Papers.«arxiv-2512.13522».tempLow`,
    `Papers.«arxiv-2512.13522».tempHigh`,
    `Papers.«arxiv-2512.13522».tempLow_lt_Tbar_lt_tempHigh`,
    `Papers.«arxiv-2512.13522».uniformTempGrid`,
    `Papers.«arxiv-2512.13522».uniformTempGrid_strictMono`,
    `Papers.«arxiv-2512.13522».mean_uniformTempGrid_eq`.
  * Section 5 (Eqs. (5.1)–(5.2)):
    `Papers.«arxiv-2512.13522».ackley`, `Papers.«arxiv-2512.13522».rastrigin`,
    `Papers.«arxiv-2512.13522».hasDerivAt_rastrigin_coord`,
    `Papers.«arxiv-2512.13522».strictMonoOn_rastrigin_coord_Icc`,
    `Papers.«arxiv-2512.13522».strictAntiOn_rastrigin_coord_Icc`,
    `Papers.«arxiv-2512.13522».marginalizedMetric`,
    `Papers.«arxiv-2512.13522».benchmarkEnsemble2D`.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_13522

/-! ### Best particle, admissible ensemble average, and error metrics -/

section DiagnosticsAndMetrics

/-- Canonical index of a particle minimizing $\mathcal{F}(X_i)$ over $i \in \mathrm{Fin}\,N$. -/
noncomputable def bestParticleIdx {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Fin N :=
  Classical.choose (Finset.exists_min_image Finset.univ (fun i ↦ F (X i)) Finset.univ_nonempty)

private lemma f_bestParticleIdx_le {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    F (X (bestParticleIdx F X)) ≤ F (X i) :=
  (Classical.choose_spec
    (Finset.exists_min_image Finset.univ (fun j ↦ F (X j)) Finset.univ_nonempty)).2
    i (Finset.mem_univ i)

private lemma f_bestParticleIdx_eq_inf' {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    F (X (bestParticleIdx F X)) = Finset.univ.inf' Finset.univ_nonempty (F ∘ X) := by
  refine le_antisymm ?_ ?_
  · exact Finset.le_inf' Finset.univ_nonempty (F ∘ X) fun i _ ↦ f_bestParticleIdx_le F X i
  · exact Finset.inf'_le (F ∘ X) (Finset.mem_univ (bestParticleIdx F X))

private lemma bestParticleIdx_eq_of_lt {d N : ℕ} [NeZero N] {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N}
    (h : (∀ j : Fin N, F (X i) ≤ F (X j)) ∧ (∀ j : Fin N, j ≠ i → F (X i) < F (X j))) :
    bestParticleIdx F X = i := by
  by_contra hne
  have hle := f_bestParticleIdx_le F X i
  have hlt := h.2 (bestParticleIdx F X) hne
  linarith

/-- Best particle position $\widehat{X} = X_{i^*}$ in a nonempty $N$-particle ensemble
$X : \mathrm{Fin}\,N \to \mathbb{R}^d$, where $i^*$ is `bestParticleIdx F X`. -/
noncomputable def bestParticle {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  X (bestParticleIdx F X)
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».bestParticle`. -/
theorem bestParticle_def {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    bestParticle F X = X (bestParticleIdx F X) := rfl

/-- Temperature $\widehat{T} = T_{i^*}$ of the canonical best particle in a nonempty ensemble. -/
noncomputable def bestParticleTemp {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (T : Fin N → ℝ) : ℝ :=
  T (bestParticleIdx F X)
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».bestParticleTemp`. -/
theorem bestParticleTemp_def {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (T : Fin N → ℝ) :
    bestParticleTemp F X T = T (bestParticleIdx F X) := rfl

/-- The objective value at `Papers.«arxiv-2512.13522».bestParticle F X` is at most
$\mathcal{F}(X_i)$ for every particle $i$. -/
theorem obj_bestParticle_le {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    F (bestParticle F X) ≤ F (X i) :=
  f_bestParticleIdx_le F X i
/-- `Papers.«arxiv-2512.13522».bestParticle F X` attains the finite ensemble minimum of
$\mathcal{F} \circ X$. -/
theorem obj_bestParticle_eq_inf' {d N : ℕ} [NeZero N] (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    F (bestParticle F X) = Finset.univ.inf' Finset.univ_nonempty (F ∘ X) :=
  f_bestParticleIdx_eq_inf' F X

/-- Set of admissible particle indices whose positions lie inside $[-1, 1]^d$. -/
noncomputable def admissibleIndices {d N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : Finset (Fin N) := by
  classical exact Finset.univ.filter fun i ↦ ∀ j : Fin d, |X i j| ≤ 1
/-- Membership in `Papers.«arxiv-2512.13522».admissibleIndices X` holds iff $|X_{i,j}| \le 1$
for all $j$. -/
@[simp, grind =] theorem mem_admissibleIndices_iff {d N : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {i : Fin N} :
    i ∈ admissibleIndices X ↔ ∀ j : Fin d, |X i j| ≤ 1 := by
  classical simp [admissibleIndices]

/-- Average position $\widetilde{X} = |\mathrm{Adm}|^{-1}\sum_{i \in \mathrm{Adm}} X_i$ of all
admissible particles in $[-1, 1]^d$. -/
noncomputable def admissibleMean {d N : ℕ}
    (X : Fin N → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((admissibleIndices X).card : ℝ)⁻¹ • ∑ i ∈ admissibleIndices X, X i
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».admissibleMean`. -/
theorem admissibleMean_def {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    admissibleMean X = ((admissibleIndices X).card : ℝ)⁻¹ • ∑ i ∈ admissibleIndices X, X i := rfl
/-- Coordinatewise evaluation of `Papers.«arxiv-2512.13522».admissibleMean`. -/
theorem admissibleMean_apply {d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    admissibleMean X j =
      ((admissibleIndices X).card : ℝ)⁻¹ * ∑ i ∈ admissibleIndices X, X i j := by
  rw [admissibleMean_def, PiLp.smul_apply, smul_eq_mul]; congr 1; classical
  refine Finset.induction_on (admissibleIndices X) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Whenever at least one particle lies in $[-1, 1]^d$,
`Papers.«arxiv-2512.13522».admissibleMean X` also lies in $[-1, 1]^d$. -/
theorem admissibleMean_mem_unitCube {d N : ℕ} {X : Fin N → EuclideanSpace ℝ (Fin d)}
    (hAdm : (admissibleIndices X).Nonempty) (j : Fin d) :
    |admissibleMean X j| ≤ 1 := by
  have hcard_pos : (0 : ℝ) < (admissibleIndices X).card := Nat.cast_pos.mpr hAdm.card_pos
  rw [admissibleMean_apply, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
  calc ((admissibleIndices X).card : ℝ)⁻¹ * |∑ i ∈ admissibleIndices X, X i j|
      ≤ ((admissibleIndices X).card : ℝ)⁻¹ * ∑ i ∈ admissibleIndices X, |X i j| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ((admissibleIndices X).card : ℝ)⁻¹ * ∑ _i ∈ admissibleIndices X, (1 : ℝ) := by
        gcongr with i hi; exact (mem_admissibleIndices_iff.mp hi) j
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos.ne']

/-- Coordinatewise mean squared error
$\mathrm{MSE}(Y, x^*) = \frac{1}{d}\sum_{j=1}^d (Y_j - x^*_j)^2$ on $\mathbb{R}^d$. -/
def meanSquaredError {d : ℕ} (Y xStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (d : ℝ)⁻¹ * ∑ j : Fin d, (Y j - xStar j) ^ 2
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».meanSquaredError`. -/
theorem meanSquaredError_def {d : ℕ} (Y xStar : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError Y xStar = (d : ℝ)⁻¹ * ∑ j : Fin d, (Y j - xStar j) ^ 2 := rfl
/-- Identification of `Papers.«arxiv-2512.13522».meanSquaredError` with $\|Y - x^*\|^2 / d$. -/
theorem meanSquaredError_eq_norm_sq_div {d : ℕ} (Y xStar : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError Y xStar = ‖Y - xStar‖ ^ 2 / (d : ℝ) := by
  rw [meanSquaredError_def, EuclideanSpace.norm_sq_eq, div_eq_inv_mul]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
/-- `Papers.«arxiv-2512.13522».meanSquaredError` vanishes on identical vectors. -/
@[simp, grind =] theorem meanSquaredError_self {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError xStar xStar = 0 := by simp [meanSquaredError_def]
/-- Symmetry of `Papers.«arxiv-2512.13522».meanSquaredError`. -/
theorem meanSquaredError_comm {d : ℕ} (Y xStar : EuclideanSpace ℝ (Fin d)) :
    meanSquaredError Y xStar = meanSquaredError xStar Y := by
  rw [meanSquaredError_eq_norm_sq_div, meanSquaredError_eq_norm_sq_div, norm_sub_rev]
/-- `Papers.«arxiv-2512.13522».meanSquaredError` is nonnegative everywhere. -/
theorem meanSquaredError_nonneg {d : ℕ} (Y xStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ meanSquaredError Y xStar := by rw [meanSquaredError_eq_norm_sq_div]; positivity
/-- For $d \ge 1$, `Papers.«arxiv-2512.13522».meanSquaredError Y xStar = 0` iff $Y = x^*$. -/
theorem meanSquaredError_eq_zero_iff {d : ℕ} [NeZero d] {Y xStar : EuclideanSpace ℝ (Fin d)} :
    meanSquaredError Y xStar = 0 ↔ Y = xStar := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [meanSquaredError_eq_norm_sq_div, div_eq_zero_iff, or_iff_left hd, sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero]

/-- Whenever the admissible set is nonempty and $x^* \in [-1, 1]^d$, the mean squared error of
`Papers.«arxiv-2512.13522».admissibleMean X` relative to $x^*$ is at most $4$. -/
theorem meanSquaredError_admissibleMean_le_four {d N : ℕ}
    {X : Fin N → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin d)}
    (hAdm : (admissibleIndices X).Nonempty) (hxStar : ∀ j : Fin d, |xStar j| ≤ 1) :
    meanSquaredError (admissibleMean X) xStar ≤ 4 := by
  by_cases hd : d = 0
  · subst hd; simp [meanSquaredError_def]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    rw [meanSquaredError_def]
    calc (d : ℝ)⁻¹ * ∑ j : Fin d, (admissibleMean X j - xStar j) ^ 2
        ≤ (d : ℝ)⁻¹ * ∑ _j : Fin d, (4 : ℝ) := by
          gcongr with j
          have h1 : |admissibleMean X j| ≤ 1 := admissibleMean_mem_unitCube hAdm j
          have h2 : |xStar j| ≤ 1 := hxStar j
          have hdiff : |admissibleMean X j - xStar j| ≤ 2 := (abs_sub _ _).trans (by linarith)
          have hsq : |admissibleMean X j - xStar j| ^ 2 ≤ 2 ^ 2 :=
            sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
          linarith [sq_abs (admissibleMean X j - xStar j)]
      _ = 4 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hd_pos.ne', one_mul]

/-- Empirical Monte Carlo sample average $\frac{1}{N}\sum_{i=0}^{N-1} Z_i$ across $N$ runs. -/
def monteCarloMean {N : ℕ} (Z : Fin N → ℝ) : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, Z i
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».monteCarloMean`. -/
theorem monteCarloMean_def {N : ℕ} (Z : Fin N → ℝ) :
    monteCarloMean Z = (N : ℝ)⁻¹ * ∑ i : Fin N, Z i := rfl
/-- On a nonempty sample ($N \ge 1$), the Monte Carlo mean of a constant equals that constant. -/
@[simp] theorem monteCarloMean_const {N : ℕ} [NeZero N] (c : ℝ) :
    monteCarloMean (fun _ : Fin N ↦ c) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [monteCarloMean_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN, one_mul]
/-- If every sample $Z_i$ lies in $[a, b]$ and $N \ge 1$, then `monteCarloMean Z` lies in
$[a, b]$. -/
theorem monteCarloMean_mem_Icc {N : ℕ} [NeZero N] {Z : Fin N → ℝ} {a b : ℝ}
    (hZ : ∀ i : Fin N, Z i ∈ Set.Icc a b) :
    monteCarloMean Z ∈ Set.Icc a b := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [monteCarloMean_def]; refine ⟨?_, ?_⟩
  · calc a = (N : ℝ)⁻¹ * ∑ _i : Fin N, a := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN.ne', one_mul]
      _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, Z i := by gcongr with i; exact (hZ i).1
  · calc (N : ℝ)⁻¹ * ∑ i : Fin N, Z i ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, b := by
          gcongr with i; exact (hZ i).2
      _ = b := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN.ne', one_mul]

end DiagnosticsAndMetrics

/-! ### Unbiased stochastic integer rounding `Iround` -/

section StochasticRounding

/-- Probability mass function on $\mathbb{N}$ for stochastic integer rounding $\mathrm{Iround}(x)$
of $x \ge 0$: assigns probability $\lfloor x \rfloor + 1 - x$ to $\lfloor x \rfloor$, probability
$x - \lfloor x \rfloor$ to $\lfloor x \rfloor + 1$, and $0$ elsewhere. -/
noncomputable def iroundPMF (x : ℝ) (hx : 0 ≤ x) : PMF ℕ :=
  ⟨fun n ↦
    if n = ⌊x⌋₊ then ENNReal.ofReal ((⌊x⌋₊ : ℝ) + 1 - x)
    else if n = ⌊x⌋₊ + 1 then ENNReal.ofReal (x - (⌊x⌋₊ : ℝ))
    else 0, by
    have hlo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
    have hhi : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hne : ⌊x⌋₊ ≠ ⌊x⌋₊ + 1 := (Nat.lt_succ_self _).ne
    have hsum : (∑ n ∈ ({⌊x⌋₊, ⌊x⌋₊ + 1} : Finset ℕ),
        if n = ⌊x⌋₊ then ENNReal.ofReal ((⌊x⌋₊ : ℝ) + 1 - x)
        else if n = ⌊x⌋₊ + 1 then ENNReal.ofReal (x - (⌊x⌋₊ : ℝ))
        else 0) = 1 := by
      rw [Finset.sum_pair hne]
      simp only [↓reduceIte, hne.symm,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
      ring_nf; exact ENNReal.ofReal_one
    rw [← hsum]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [hn.1, hn.2]⟩

/-- Mass assigned by `Papers.«arxiv-2512.13522».iroundPMF` to $\lfloor x \rfloor$. -/
@[simp, grind =] theorem iroundPMF_apply_floor (x : ℝ) (hx : 0 ≤ x) :
    iroundPMF x hx ⌊x⌋₊ = ENNReal.ofReal ((⌊x⌋₊ : ℝ) + 1 - x) := by
  change (if ⌊x⌋₊ = ⌊x⌋₊ then ENNReal.ofReal ((⌊x⌋₊ : ℝ) + 1 - x)
    else if ⌊x⌋₊ = ⌊x⌋₊ + 1 then ENNReal.ofReal (x - (⌊x⌋₊ : ℝ)) else 0) = _
  simp
/-- Mass assigned by `Papers.«arxiv-2512.13522».iroundPMF` to $\lfloor x \rfloor + 1$. -/
@[simp, grind =] theorem iroundPMF_apply_floor_succ (x : ℝ) (hx : 0 ≤ x) :
    iroundPMF x hx (⌊x⌋₊ + 1) = ENNReal.ofReal (x - (⌊x⌋₊ : ℝ)) := by
  change (if ⌊x⌋₊ + 1 = ⌊x⌋₊ then ENNReal.ofReal ((⌊x⌋₊ : ℝ) + 1 - x)
    else if ⌊x⌋₊ + 1 = ⌊x⌋₊ + 1 then ENNReal.ofReal (x - (⌊x⌋₊ : ℝ)) else 0) = _
  simp
/-- `Papers.«arxiv-2512.13522».iroundPMF` assigns zero probability outside $\{\lfloor x \rfloor,
\lfloor x \rfloor + 1\}$. -/
@[simp, grind =] theorem iroundPMF_apply_of_ne (x : ℝ) (hx : 0 ≤ x) {n : ℕ}
    (h₀ : n ≠ ⌊x⌋₊) (h₁ : n ≠ ⌊x⌋₊ + 1) :
    iroundPMF x hx n = 0 := by
  change (if n = ⌊x⌋₊ then ENNReal.ofReal ((⌊x⌋₊ : ℝ) + 1 - x)
    else if n = ⌊x⌋₊ + 1 then ENNReal.ofReal (x - (⌊x⌋₊ : ℝ)) else 0) = 0
  simp [h₀, h₁]

/-- The support of `Papers.«arxiv-2512.13522».iroundPMF x hx` is contained in
$\{\lfloor x \rfloor, \lfloor x \rfloor + 1\}$. -/
theorem iroundPMF_support_subset (x : ℝ) (hx : 0 ≤ x) :
    (iroundPMF x hx).support ⊆ {⌊x⌋₊, ⌊x⌋₊ + 1} := by
  intro n hn; rw [PMF.mem_support_iff] at hn; by_contra hmem
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
  exact hn (iroundPMF_apply_of_ne x hx hmem.1 hmem.2)

/-- On any natural number $m \in \mathbb{N}$, `Papers.«arxiv-2512.13522».iroundPMF` collapses to
the Dirac point mass `PMF.pure m`. -/
@[simp, grind =] theorem iroundPMF_natCast (m : ℕ) (hm : 0 ≤ (m : ℝ)) :
    iroundPMF (m : ℝ) hm = PMF.pure m := by
  ext n
  have hfl : ⌊(m : ℝ)⌋₊ = m := Nat.floor_natCast m
  by_cases hn0 : n = m
  · subst hn0; have h := iroundPMF_apply_floor (n : ℝ) hm; rw [hfl] at h; rw [h]; simp
  · by_cases hn1 : n = m + 1
    · subst hn1; have h := iroundPMF_apply_floor_succ (m : ℝ) hm; rw [hfl] at h; rw [h]; simp
    · rw [iroundPMF_apply_of_ne (m : ℝ) hm (by rwa [hfl]) (by rwa [hfl])]; simp [hn0]

/-- Summability of the first-moment series of `Papers.«arxiv-2512.13522».iroundPMF x hx`. -/
theorem summable_iroundPMF_expectation (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ (n : ℝ) * (iroundPMF x hx n).toReal) := by
  refine summable_of_ne_finset_zero (s := {⌊x⌋₊, ⌊x⌋₊ + 1}) fun n hn ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  simp [iroundPMF_apply_of_ne x hx hn.1 hn.2]

/-- Stochastic integer rounding `Papers.«arxiv-2512.13522».iroundPMF` is unbiased: its expected
value equals $x$. -/
theorem expectation_iroundPMF_eq (x : ℝ) (hx : 0 ≤ x) :
    (∑' n : ℕ, (n : ℝ) * (iroundPMF x hx n).toReal) = x := by
  have hlo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hhi : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hne : ⌊x⌋₊ ≠ ⌊x⌋₊ + 1 := (Nat.lt_succ_self _).ne
  rw [tsum_eq_sum (s := {⌊x⌋₊, ⌊x⌋₊ + 1}) fun n hn ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [iroundPMF_apply_of_ne x hx hn.1 hn.2]]
  rw [Finset.sum_pair hne, iroundPMF_apply_floor, iroundPMF_apply_floor_succ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hhi), ENNReal.toReal_ofReal (sub_nonneg.mpr hlo)]
  push_cast; ring

/-- Summability of the centered second-moment series of
`Papers.«arxiv-2512.13522».iroundPMF x hx`. -/
theorem summable_iroundPMF_variance (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun n : ℕ ↦ ((n : ℝ) - x) ^ 2 * (iroundPMF x hx n).toReal) := by
  refine summable_of_ne_finset_zero (s := {⌊x⌋₊, ⌊x⌋₊ + 1}) fun n hn ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  simp [iroundPMF_apply_of_ne x hx hn.1 hn.2]

/-- Exact variance formula for `Papers.«arxiv-2512.13522».iroundPMF x hx`:
$\sum_{n \in \mathbb{N}} (n - x)^2 \mathbb{P}(\mathrm{Iround}(x) = n)
= (x - \lfloor x \rfloor)(\lfloor x \rfloor + 1 - x)$. -/
theorem variance_iroundPMF_eq (x : ℝ) (hx : 0 ≤ x) :
    (∑' n : ℕ, ((n : ℝ) - x) ^ 2 * (iroundPMF x hx n).toReal) =
      (x - (⌊x⌋₊ : ℝ)) * ((⌊x⌋₊ : ℝ) + 1 - x) := by
  have hlo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hhi : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  have hne : ⌊x⌋₊ ≠ ⌊x⌋₊ + 1 := (Nat.lt_succ_self _).ne
  rw [tsum_eq_sum (s := {⌊x⌋₊, ⌊x⌋₊ + 1}) fun n hn ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [iroundPMF_apply_of_ne x hx hn.1 hn.2]]
  rw [Finset.sum_pair hne, iroundPMF_apply_floor, iroundPMF_apply_floor_succ,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hhi), ENNReal.toReal_ofReal (sub_nonneg.mpr hlo)]
  push_cast; ring

/-- Sharp Popoviciu-type bound: the variance of `Papers.«arxiv-2512.13522».iroundPMF x hx` is at
most $1 / 4$. -/
theorem variance_iroundPMF_le (x : ℝ) (hx : 0 ≤ x) :
    (∑' n : ℕ, ((n : ℝ) - x) ^ 2 * (iroundPMF x hx n).toReal) ≤ 1 / 4 := by
  rw [variance_iroundPMF_eq x hx]; nlinarith [sq_nonneg (x - (⌊x⌋₊ : ℝ) - 1 / 2)]

/-- Collision-pair count law $\mathrm{Iround}(\gamma N / 2)$ for an $N$-particle ensemble at
nonnegative interaction strength $\gamma \ge 0$. -/
noncomputable def scaledCollisionCountPMF (gamma : ℝ) (N : ℕ) (hgamma : 0 ≤ gamma) : PMF ℕ :=
  iroundPMF (gamma * (N : ℝ) / 2) (by positivity)
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».scaledCollisionCountPMF`. -/
theorem scaledCollisionCountPMF_def (gamma : ℝ) (N : ℕ) (hgamma : 0 ≤ gamma) :
    scaledCollisionCountPMF gamma N hgamma =
      iroundPMF (gamma * (N : ℝ) / 2) (by positivity) := rfl
/-- Expected collision-pair count under `Papers.«arxiv-2512.13522».scaledCollisionCountPMF`:
equals $\gamma N / 2$. -/
theorem expectation_scaledCollisionCountPMF_eq (gamma : ℝ) (N : ℕ) (hgamma : 0 ≤ gamma) :
    (∑' n : ℕ, (n : ℝ) * (scaledCollisionCountPMF gamma N hgamma n).toReal) =
      gamma * (N : ℝ) / 2 :=
  expectation_iroundPMF_eq _ _

end StochasticRounding

/-! ### Nanbu–Babovsky discrete ensemble update and temperature invariants -/

section NanbuEnsemble

/-- Instantaneous $N$-particle state in $\mathbb{R}^d$ pairing particle positions `pos` with
scalar particle temperatures `temp`. -/
@[ext] structure Ensemble (d N : ℕ) where
  /-- Spatial position $X_i \in \mathbb{R}^d$ of each particle $i \in \mathrm{Fin}\,N$. -/
  pos : Fin N → EuclideanSpace ℝ (Fin d)
  /-- Scalar temperature $T_i \in \mathbb{R}$ of each particle $i \in \mathrm{Fin}\,N$. -/
  temp : Fin N → ℝ

/-- A finite set of ordered particle pairs $M \subseteq \mathrm{Fin}\,N \times \mathrm{Fin}\,N$ is
a disjoint matching if no pair is a self-loop and distinct pairs share no particle indices. -/
def IsDisjointMatching {N : ℕ} (M : Finset (Fin N × Fin N)) : Prop :=
  (∀ p ∈ M, p.1 ≠ p.2) ∧
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».IsDisjointMatching`. -/
theorem isDisjointMatching_def {N : ℕ} (M : Finset (Fin N × Fin N)) :
    IsDisjointMatching M =
      ((∀ p ∈ M, p.1 ≠ p.2) ∧
        ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) := rfl
/-- Logical characterization of `Papers.«arxiv-2512.13522».IsDisjointMatching`. -/
@[grind =] theorem isDisjointMatching_iff {N : ℕ} {M : Finset (Fin N × Fin N)} :
    IsDisjointMatching M ↔
      (∀ p ∈ M, p.1 ≠ p.2) ∧
        ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := Iff.rfl
/-- The empty pair set is always a disjoint matching. -/
@[simp] theorem isDisjointMatching_empty {N : ℕ} :
    IsDisjointMatching (∅ : Finset (Fin N × Fin N)) := ⟨by simp, by simp⟩
/-- A singleton pair $\{(i, j)\}$ forms a disjoint matching if and only if $i \ne j$. -/
@[simp, grind =] theorem isDisjointMatching_singleton {N : ℕ} {i j : Fin N} :
    IsDisjointMatching ({(i, j)} : Finset (Fin N × Fin N)) ↔ i ≠ j := by
  rw [isDisjointMatching_iff]
  refine ⟨fun h ↦ h.1 (i, j) (Finset.mem_singleton_self _), fun hij ↦ ⟨?_, ?_⟩⟩
  · intro p hp; rw [Finset.mem_singleton] at hp; subst hp; exact hij
  · intro p hp q hq hpq
    rw [Finset.mem_singleton] at hp hq; exact absurd (hp.trans hq.symm) hpq

/-- Realizability of collision-pair sampling without replacement: whenever $2k \le N$, there
exists a disjoint matching $M \subseteq \mathrm{Fin}\,N \times \mathrm{Fin}\,N$ of cardinality
$k$. -/
theorem exists_isDisjointMatching_card {k N : ℕ} (hk : 2 * k ≤ N) :
    ∃ M : Finset (Fin N × Fin N), IsDisjointMatching M ∧ M.card = k := by
  let pairOf : Fin k → Fin N × Fin N :=
    fun m ↦ (⟨2 * m.1, by omega⟩, ⟨2 * m.1 + 1, by omega⟩)
  have hinj : Function.Injective pairOf := by
    intro m₁ m₂ h
    have hval := congrArg (fun p : Fin N × Fin N ↦ p.1.1) h
    dsimp [pairOf] at hval
    exact Fin.ext (by omega)
  refine ⟨Finset.univ.image pairOf, ?_, ?_⟩
  · rw [isDisjointMatching_iff]
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨m, _, rfl⟩
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp [pairOf] at hval
      omega
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨m₁, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨m₂, _, rfl⟩
      have hm : m₁.1 ≠ m₂.1 := fun hval ↦ hpq (congrArg pairOf (Fin.ext hval))
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (intro hEq; have hval := congrArg Fin.val hEq; dsimp [pairOf] at hval; omega)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Single Nanbu–Babovsky binary temperature-exchange step over a pair set $M$: updates $i$ by
`tempUpdateLeft` and $j$ by `tempUpdateRight` for $(i, j) \in M$, leaving unselected particles
unchanged. -/
def nanbuTempStep {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (M : Finset (Fin N × Fin N)) (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) (k : Fin N) : ℝ :=
  E.temp k + ∑ p ∈ M,
    ((if k = p.1 then
        tempUpdateLeft F lam mu σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) (ξ₁ p) -
          E.temp p.1
      else 0) +
     (if k = p.2 then
        tempUpdateRight F lam mu σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) (ξ₂ p) -
          E.temp p.2
      else 0))
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».nanbuTempStep`. -/
theorem nanbuTempStep_def {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (M : Finset (Fin N × Fin N)) (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) (k : Fin N) :
    nanbuTempStep F lam mu σ M ξ₁ ξ₂ E k =
      E.temp k + ∑ p ∈ M,
        ((if k = p.1 then
            tempUpdateLeft F lam mu σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) (ξ₁ p) -
              E.temp p.1
          else 0) +
         (if k = p.2 then
            tempUpdateRight F lam mu σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) (ξ₂ p) -
              E.temp p.2
          else 0)) := rfl
/-- When no pairs are selected ($M = \emptyset$), `nanbuTempStep` leaves temperatures
unchanged. -/
@[simp, grind =] theorem nanbuTempStep_empty {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) (k : Fin N) :
    nanbuTempStep F lam mu σ ∅ ξ₁ ξ₂ E k = E.temp k := by simp [nanbuTempStep_def]

/-- Under `IsDisjointMatching M`, the first particle $i$ of any $(i, j) \in M$ receives
`Papers.«arxiv-2512.13522».tempUpdateLeft`. -/
theorem nanbuTempStep_apply_left {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    {M : Finset (Fin N × Fin N)} (hM : IsDisjointMatching M)
    (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) {i j : Fin N} (hij : (i, j) ∈ M) :
    nanbuTempStep F lam mu σ M ξ₁ ξ₂ E i =
      tempUpdateLeft F lam mu σ (E.pos i) (E.pos j) (E.temp i) (E.temp j) (ξ₁ (i, j)) := by
  rw [nanbuTempStep_def, Finset.sum_eq_single (i, j)]
  · simp [hM.1 (i, j) hij]
  · intro q hq hne; have hdisj := hM.2 (i, j) hij q hq hne.symm; simp [hdisj.1, hdisj.2.1]
  · exact fun hnot ↦ absurd hij hnot

/-- Under `IsDisjointMatching M`, the second particle $j$ of any $(i, j) \in M$ receives
`Papers.«arxiv-2512.13522».tempUpdateRight`. -/
theorem nanbuTempStep_apply_right {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    {M : Finset (Fin N × Fin N)} (hM : IsDisjointMatching M)
    (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) {i j : Fin N} (hij : (i, j) ∈ M) :
    nanbuTempStep F lam mu σ M ξ₁ ξ₂ E j =
      tempUpdateRight F lam mu σ (E.pos i) (E.pos j) (E.temp i) (E.temp j) (ξ₂ (i, j)) := by
  rw [nanbuTempStep_def, Finset.sum_eq_single (i, j)]
  · simp [(hM.1 (i, j) hij).symm]
  · intro q hq hne; have hdisj := hM.2 (i, j) hij q hq hne.symm; simp [hdisj.2.2.1, hdisj.2.2.2]
  · exact fun hnot ↦ absurd hij hnot

/-- Any particle $k$ absent from all pairs in $M$ retains its pre-interaction temperature. -/
theorem nanbuTempStep_apply_unselected {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (M : Finset (Fin N × Fin N)) (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N)
    {k : Fin N} (hk : ∀ p ∈ M, k ≠ p.1 ∧ k ≠ p.2) :
    nanbuTempStep F lam mu σ M ξ₁ ξ₂ E k = E.temp k := by
  rw [nanbuTempStep_def, Finset.sum_eq_zero, add_zero]
  intro p hp; obtain ⟨h1, h2⟩ := hk p hp; simp [h1, h2]

/-- Preservation of temperature nonnegativity across `Papers.«arxiv-2512.13522».nanbuTempStep`
under a disjoint matching $M$ and the uniform three-branch noise bound on every active pair. -/
theorem nanbuTempStep_nonneg_of_bound {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {lam mu a : ℝ} (hlam : lam ∈ Set.Icc 0 1) (hmu : mu ∈ Set.Icc 0 1) (ha : 0 < a)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {M : Finset (Fin N × Fin N)} (hM : IsDisjointMatching M)
    {ξ₁ ξ₂ : Fin N × Fin N → ℝ} {E : Ensemble d N}
    (hTemp : ∀ k : Fin N, 0 ≤ E.temp k)
    (hξ₁ : ∀ p ∈ M, ξ₁ p ∈ Set.Icc (-a) a) (hξ₂ : ∀ p ∈ M, ξ₂ p ∈ Set.Icc (-a) a)
    (hσ : ∀ p ∈ M,
      |σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2)| ≤
        (1 / a) * min (E.temp p.1)
          (min (E.temp p.1 * (1 - lam) + lam * E.temp p.2)
               (E.temp p.1 * (1 - mu) + mu * E.temp p.2)))
    (hσ' : ∀ p ∈ M,
      |σ (E.pos p.2) (E.pos p.1) (E.temp p.2) (E.temp p.1)| ≤
        (1 / a) * min (E.temp p.2)
          (min (E.temp p.2 * (1 - lam) + lam * E.temp p.1)
               (E.temp p.2 * (1 - mu) + mu * E.temp p.1)))
    (k : Fin N) :
    0 ≤ nanbuTempStep F lam mu σ M ξ₁ ξ₂ E k := by
  by_cases hsel : ∃ p ∈ M, k = p.1 ∨ k = p.2
  · obtain ⟨⟨i, j⟩, hij, rfl | rfl⟩ := hsel
    · rw [nanbuTempStep_apply_left F lam mu σ hM ξ₁ ξ₂ E hij]
      exact (tempUpdate_nonneg_of_bound F hlam hmu ha (hTemp _) (hTemp _)
        (hξ₁ _ hij) (hξ₂ _ hij) (hσ _ hij) (hσ' _ hij)).1
    · rw [nanbuTempStep_apply_right F lam mu σ hM ξ₁ ξ₂ E hij]
      exact (tempUpdate_nonneg_of_bound F hlam hmu ha (hTemp _) (hTemp _)
        (hξ₁ _ hij) (hξ₂ _ hij) (hσ _ hij) (hσ' _ hij)).2
  · push Not at hsel
    rw [nanbuTempStep_apply_unselected F lam mu σ M ξ₁ ξ₂ E hsel]; exact hTemp k

/-- Exact ensemble-sum identity: the net change in total temperature across `nanbuTempStep` equals
the sum of pairwise net temperature changes across $M$. -/
theorem sum_nanbuTempStep_sub_eq_sum_pairs {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (M : Finset (Fin N × Fin N)) (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) :
    (∑ k : Fin N, nanbuTempStep F lam mu σ M ξ₁ ξ₂ E k) - (∑ k : Fin N, E.temp k) =
      ∑ p ∈ M,
        ((tempUpdateLeft F lam mu σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) (ξ₁ p) +
          tempUpdateRight F lam mu σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) (ξ₂ p)) -
          (E.temp p.1 + E.temp p.2)) := by
  simp_rw [nanbuTempStep_def]
  rw [Finset.sum_add_distrib, add_sub_cancel_left, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ p.1,
    Finset.sum_ite_eq' Finset.univ p.2]
  simp only [Finset.mem_univ, ↓reduceIte]; ring

/-- Exact noise-free total-temperature dissipation across `nanbuTempStep`: when $\sigma = 0$ on
$M$, total temperature changes by $-(\lambda - \mu)\sum_{(i,j)\in M}\bigl((T_i - T_j)
\chi_{\mathcal{F}}(X_i, X_j, T_i, T_j) +
(T_j - T_i)\chi_{\mathcal{F}}(X_j, X_i, T_j, T_i)\bigr)$. -/
theorem sum_nanbuTempStep_sub_eq {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam mu : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (M : Finset (Fin N × Fin N)) (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N)
    (hσ : ∀ p ∈ M, σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) = 0 ∧
      σ (E.pos p.2) (E.pos p.1) (E.temp p.2) (E.temp p.1) = 0) :
    (∑ k : Fin N, nanbuTempStep F lam mu σ M ξ₁ ξ₂ E k) - (∑ k : Fin N, E.temp k) =
      -(lam - mu) * ∑ p ∈ M,
        ((E.temp p.1 - E.temp p.2) *
            castChi F (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) +
         (E.temp p.2 - E.temp p.1) *
            castChi F (E.pos p.2) (E.pos p.1) (E.temp p.2) (E.temp p.1)) := by
  rw [sum_nanbuTempStep_sub_eq_sum_pairs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  obtain ⟨h1, h2⟩ := hσ p hp
  rw [tempUpdateLeft_def, tempUpdateRight_def, h1, h2]; ring

/-- Exact conservation of total ensemble temperature when $\lambda = \mu$ and noise vanishes on
$M$. -/
theorem sum_nanbuTempStep_eq_of_eq {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (M : Finset (Fin N × Fin N)) (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N)
    (hσ : ∀ p ∈ M, σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) = 0 ∧
      σ (E.pos p.2) (E.pos p.1) (E.temp p.2) (E.temp p.1) = 0) :
    ∑ k : Fin N, nanbuTempStep F lam lam σ M ξ₁ ξ₂ E k = ∑ k : Fin N, E.temp k := by
  have h := sum_nanbuTempStep_sub_eq F lam lam M ξ₁ ξ₂ E hσ
  linarith [show -(lam - lam) = 0 by ring]

private lemma sub_mul_castChi_nonneg {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    0 ≤ (T - T') * castChi F x x' T T' := by
  by_cases h : F x < F x' ∧ T' < T
  · rw [castChi_of_lt h.1 h.2, mul_one]; linarith [h.2]
  · rw [castChi_of_not h, mul_zero]

/-- Monotone ensemble cooling in the noise-free regime: whenever $\mu \le \lambda$ and
$\sigma = 0$ on $M$, `Papers.«arxiv-2512.13522».nanbuTempStep` does not increase total ensemble
temperature. -/
theorem sum_nanbuTempStep_le {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) {lam mu : ℝ}
    (hmulam : mu ≤ lam)
    {σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    (M : Finset (Fin N × Fin N)) (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N)
    (hσ : ∀ p ∈ M, σ (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) = 0 ∧
      σ (E.pos p.2) (E.pos p.1) (E.temp p.2) (E.temp p.1) = 0) :
    ∑ k : Fin N, nanbuTempStep F lam mu σ M ξ₁ ξ₂ E k ≤ ∑ k : Fin N, E.temp k := by
  have hdiff := sum_nanbuTempStep_sub_eq F lam mu M ξ₁ ξ₂ E hσ
  have hsum_nonneg : 0 ≤ ∑ p ∈ M,
      ((E.temp p.1 - E.temp p.2) *
          castChi F (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) +
       (E.temp p.2 - E.temp p.1) *
          castChi F (E.pos p.2) (E.pos p.1) (E.temp p.2) (E.temp p.1)) :=
    Finset.sum_nonneg fun p _ ↦ add_nonneg
      (sub_mul_castChi_nonneg F _ _ _ _) (sub_mul_castChi_nonneg F _ _ _ _)
  have hnonpos : -(lam - mu) * ∑ p ∈ M,
      ((E.temp p.1 - E.temp p.2) *
          castChi F (E.pos p.1) (E.pos p.2) (E.temp p.1) (E.temp p.2) +
       (E.temp p.2 - E.temp p.1) *
          castChi F (E.pos p.2) (E.pos p.1) (E.temp p.2) (E.temp p.1)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum_nonneg
  linarith

/-- Full discrete Nanbu–Babovsky ensemble transition step combining Boltzmann–Gibbs exploration
acceptance (`castExplorationStep`) on positions with `nanbuTempStep` across updated positions. -/
def nanbuStep {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ) (lam mu : ℝ)
    (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (M : Finset (Fin N × Fin N)) (ζ : Fin N → EuclideanSpace ℝ (Fin d) × ℝ)
    (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) : Ensemble d N :=
  let X' : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ castExplorationStep F (E.temp i) η (E.pos i) (ζ i)
  { pos := X', temp := nanbuTempStep F lam mu σ M ξ₁ ξ₂ ⟨X', E.temp⟩ }
/-- Particle position component after one `Papers.«arxiv-2512.13522».nanbuStep`. -/
@[simp, grind =] theorem nanbuStep_pos {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (M : Finset (Fin N × Fin N)) (ζ : Fin N → EuclideanSpace ℝ (Fin d) × ℝ)
    (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) (i : Fin N) :
    (nanbuStep F η lam mu σ M ζ ξ₁ ξ₂ E).pos i =
      castExplorationStep F (E.temp i) η (E.pos i) (ζ i) := rfl
/-- Particle temperature component after one `Papers.«arxiv-2512.13522».nanbuStep`. -/
@[simp, grind =] theorem nanbuStep_temp {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (lam mu : ℝ) (σ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (M : Finset (Fin N × Fin N)) (ζ : Fin N → EuclideanSpace ℝ (Fin d) × ℝ)
    (ξ₁ ξ₂ : Fin N × Fin N → ℝ) (E : Ensemble d N) :
    (nanbuStep F η lam mu σ M ζ ξ₁ ξ₂ E).temp =
      nanbuTempStep F lam mu σ M ξ₁ ξ₂
        ⟨fun i ↦ castExplorationStep F (E.temp i) η (E.pos i) (ζ i), E.temp⟩ := rfl

end NanbuEnsemble

/-! ### Multiplicative temperature noise and uniform temperature initialization -/

section MultiplicativeNoiseAndInit

/-- Multiplicative temperature-interaction noise intensity $\sigma(x, x', T, T') = T$. -/
def multTempNoise {d : ℕ} (_x _x' : EuclideanSpace ℝ (Fin d)) (T _T' : ℝ) : ℝ := T
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».multTempNoise`. -/
theorem multTempNoise_def {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    multTempNoise x x' T T' = T := rfl
/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».multTempNoise`. -/
@[simp, grind =]
theorem multTempNoise_apply {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) (T T' : ℝ) :
    multTempNoise x x' T T' = T := rfl

private lemma multTempNoise_le_three_branch_min {lam mu a S S' : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) (hmu : mu ∈ Set.Icc 0 1) (hmulam : mu ≤ lam)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1 - lam) (hS : 0 ≤ S) (hS' : 0 ≤ S') :
    |S| ≤ (1 / a) * min S (min (S * (1 - lam) + lam * S') (S * (1 - mu) + mu * S')) := by
  rw [abs_of_nonneg hS, one_div_mul_eq_div, le_div_iff₀' ha₀]
  have ha_le_one : a ≤ 1 := ha₁.trans (by linarith [hlam.1])
  have ha_le_mu : a ≤ 1 - mu := ha₁.trans (by linarith)
  refine le_min (by nlinarith) (le_min ?_ ?_)
  · linarith [show a * S ≤ S * (1 - lam) by nlinarith, mul_nonneg hlam.1 hS']
  · linarith [show a * S ≤ S * (1 - mu) by nlinarith, mul_nonneg hmu.1 hS']

/-- Under linear multiplicative noise $\sigma(x, x', T, T') = T$, whenever
$\lambda, \mu \in [0, 1]$, $\mu \le \lambda$, $0 < a \le 1 - \lambda$, $\xi, \xi' \in [-a, a]$,
and $T, T' \ge 0$, both `tempUpdateLeft` and `tempUpdateRight` are nonnegative across all
regimes. -/
theorem tempUpdate_nonneg_of_sigma_eq_temp {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {lam mu a : ℝ} (hlam : lam ∈ Set.Icc 0 1) (hmu : mu ∈ Set.Icc 0 1) (hmulam : mu ≤ lam)
    (ha₀ : 0 < a) (ha₁ : a ≤ 1 - lam)
    (x x' : EuclideanSpace ℝ (Fin d)) {T T' ξ ξ' : ℝ}
    (hT : 0 ≤ T) (hT' : 0 ≤ T') (hξ : ξ ∈ Set.Icc (-a) a) (hξ' : ξ' ∈ Set.Icc (-a) a) :
    0 ≤ tempUpdateLeft F lam mu multTempNoise x x' T T' ξ ∧
      0 ≤ tempUpdateRight F lam mu multTempNoise x x' T T' ξ' := by
  refine tempUpdate_nonneg_of_bound F hlam hmu ha₀ hT hT' hξ hξ' ?_ ?_
  · rw [multTempNoise_apply]
    exact multTempNoise_le_three_branch_min hlam hmu hmulam ha₀ ha₁ hT hT'
  · rw [multTempNoise_apply]
    exact multTempNoise_le_three_branch_min hlam hmu hmulam ha₀ ha₁ hT' hT

/-- Equivalence between $a \le 1 - \lambda$ and uniform validity of the three-branch positivity
bound for $\sigma(x, x', T, T') = T$ over all $T' \ge 0$ when $T > 0$, $a > 0$, and
$0 \le \mu \le \lambda \le 1$. -/
theorem sigma_eq_temp_bound_iff {lam mu a T : ℝ}
    (hlam : lam ∈ Set.Icc 0 1) (hmu : mu ∈ Set.Icc 0 1) (hmulam : mu ≤ lam)
    (ha : 0 < a) (hT : 0 < T) :
    (∀ T' : ℝ, 0 ≤ T' →
      T ≤ (1 / a) * min T (min (T * (1 - lam) + lam * T') (T * (1 - mu) + mu * T'))) ↔
      a ≤ 1 - lam := by
  refine ⟨fun h ↦ ?_, fun ha₁ T' hT' ↦ ?_⟩
  · have h0 := h 0 le_rfl
    rw [mul_zero, add_zero, mul_zero, add_zero] at h0
    have hmin_le : min T (min (T * (1 - lam)) (T * (1 - mu))) ≤ T * (1 - lam) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h1 : T ≤ (1 / a) * (T * (1 - lam)) :=
      h0.trans (mul_le_mul_of_nonneg_left hmin_le (by positivity))
    have h2 : a * T ≤ T * (1 - lam) := by
      have := mul_le_mul_of_nonneg_left h1 ha.le
      rwa [← mul_assoc, mul_one_div_cancel ha.ne', one_mul] at this
    nlinarith
  · have h := multTempNoise_le_three_branch_min hlam hmu hmulam ha ha₁ hT.le hT'
    rwa [abs_of_pos hT] at h

/-- Scaled uniform noise half-width $a(\kappa, \lambda) = \kappa(1 - \lambda)$. -/
def noiseScaledSupport (kappa lam : ℝ) : ℝ := kappa * (1 - lam)
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».noiseScaledSupport`. -/
theorem noiseScaledSupport_def (kappa lam : ℝ) :
    noiseScaledSupport kappa lam = kappa * (1 - lam) := rfl
/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».noiseScaledSupport`. -/
@[simp, grind =] theorem noiseScaledSupport_apply (kappa lam : ℝ) :
    noiseScaledSupport kappa lam = kappa * (1 - lam) := rfl
/-- For $\kappa > 0$ and $\lambda < 1$, `noiseScaledSupport` is strictly positive. -/
theorem noiseScaledSupport_pos {kappa lam : ℝ} (hkappa : 0 < kappa) (hlam : lam < 1) :
    0 < noiseScaledSupport kappa lam := mul_pos hkappa (sub_pos.mpr hlam)
/-- For $\kappa \le 1$ and $\lambda \le 1$, `noiseScaledSupport kappa lam ≤ 1 - lam`. -/
theorem noiseScaledSupport_le_one_sub {kappa lam : ℝ} (hkappa : kappa ≤ 1) (hlam : lam ≤ 1) :
    noiseScaledSupport kappa lam ≤ 1 - lam := by rw [noiseScaledSupport_def]; nlinarith

/-- Nonnegativity of both post-interaction temperatures under `multTempNoise` and scaled support
$a = \kappa(1 - \lambda)$ for $\kappa \in (0, 1]$ and $0 \le \mu \le \lambda < 1$. -/
theorem tempUpdate_nonneg_of_kappa_le_one {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {kappa lam mu : ℝ} (hkappa : kappa ∈ Set.Ioc 0 1)
    (hmu₀ : 0 ≤ mu) (hmulam : mu ≤ lam) (hlam₁ : lam < 1)
    (x x' : EuclideanSpace ℝ (Fin d)) {T T' ξ ξ' : ℝ} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (hξ : ξ ∈ Set.Icc (-noiseScaledSupport kappa lam) (noiseScaledSupport kappa lam))
    (hξ' : ξ' ∈ Set.Icc (-noiseScaledSupport kappa lam) (noiseScaledSupport kappa lam)) :
    0 ≤ tempUpdateLeft F lam mu multTempNoise x x' T T' ξ ∧
      0 ≤ tempUpdateRight F lam mu multTempNoise x x' T T' ξ' :=
  tempUpdate_nonneg_of_sigma_eq_temp F ⟨hmu₀.trans hmulam, hlam₁.le⟩
    ⟨hmu₀, hmulam.trans hlam₁.le⟩ hmulam (noiseScaledSupport_pos hkappa.1 hlam₁)
    (noiseScaledSupport_le_one_sub hkappa.2 hlam₁.le) x x' hT hT' hξ hξ'

/-- Ensemble-level temperature nonnegativity preservation for `nanbuTempStep` with `multTempNoise`
and `noiseScaledSupport`. -/
theorem nanbuTempStep_multTempNoise_nonneg {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {kappa lam mu : ℝ} (hkappa : kappa ∈ Set.Ioc 0 1)
    (hmu₀ : 0 ≤ mu) (hmulam : mu ≤ lam) (hlam₁ : lam < 1)
    {M : Finset (Fin N × Fin N)} (hM : IsDisjointMatching M)
    {ξ₁ ξ₂ : Fin N × Fin N → ℝ} {E : Ensemble d N} (hTemp : ∀ k : Fin N, 0 ≤ E.temp k)
    (hξ₁ : ∀ p ∈ M, ξ₁ p ∈ Set.Icc (-noiseScaledSupport kappa lam) (noiseScaledSupport kappa lam))
    (hξ₂ : ∀ p ∈ M, ξ₂ p ∈ Set.Icc (-noiseScaledSupport kappa lam) (noiseScaledSupport kappa lam))
    (k : Fin N) :
    0 ≤ nanbuTempStep F lam mu multTempNoise M ξ₁ ξ₂ E k := by
  have hlam : lam ∈ Set.Icc 0 1 := ⟨hmu₀.trans hmulam, hlam₁.le⟩
  have hmu : mu ∈ Set.Icc 0 1 := ⟨hmu₀, hmulam.trans hlam₁.le⟩
  have ha₀ : 0 < noiseScaledSupport kappa lam := noiseScaledSupport_pos hkappa.1 hlam₁
  have ha₁ : noiseScaledSupport kappa lam ≤ 1 - lam :=
    noiseScaledSupport_le_one_sub hkappa.2 hlam₁.le
  refine nanbuTempStep_nonneg_of_bound F hlam hmu ha₀ hM hTemp hξ₁ hξ₂
    (fun p _ ↦ ?_) (fun p _ ↦ ?_) k
  · rw [multTempNoise_apply]
    exact multTempNoise_le_three_branch_min hlam hmu hmulam ha₀ ha₁ (hTemp _) (hTemp _)
  · rw [multTempNoise_apply]
    exact multTempNoise_le_three_branch_min hlam hmu hmulam ha₀ ha₁ (hTemp _) (hTemp _)

/-- Full discrete Nanbu–Babovsky step `nanbuStep` with multiplicative noise `multTempNoise` and
scaled support `noiseScaledSupport` preserves nonnegativity of every particle's temperature. -/
theorem nanbuStep_temp_nonneg {d N : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    {kappa lam mu : ℝ} (hkappa : kappa ∈ Set.Ioc 0 1)
    (hmu₀ : 0 ≤ mu) (hmulam : mu ≤ lam) (hlam₁ : lam < 1)
    {M : Finset (Fin N × Fin N)} (hM : IsDisjointMatching M)
    (ζ : Fin N → EuclideanSpace ℝ (Fin d) × ℝ)
    {ξ₁ ξ₂ : Fin N × Fin N → ℝ} {E : Ensemble d N} (hTemp : ∀ k : Fin N, 0 ≤ E.temp k)
    (hξ₁ : ∀ p ∈ M, ξ₁ p ∈ Set.Icc (-noiseScaledSupport kappa lam) (noiseScaledSupport kappa lam))
    (hξ₂ : ∀ p ∈ M, ξ₂ p ∈ Set.Icc (-noiseScaledSupport kappa lam) (noiseScaledSupport kappa lam))
    (k : Fin N) :
    0 ≤ (nanbuStep F η lam mu multTempNoise M ζ ξ₁ ξ₂ E).temp k := by
  rw [nanbuStep_temp]
  exact nanbuTempStep_multTempNoise_nonneg F hkappa hmu₀ hmulam hlam₁ hM
    (E := ⟨fun i ↦ castExplorationStep F (E.temp i) η (E.pos i) (ζ i), E.temp⟩)
    hTemp hξ₁ hξ₂ k

/-- Lower endpoint $T_l' = T_{\mathrm{var}}$ of the initial temperature interval. -/
def tempLow (Tvar : ℝ) : ℝ := Tvar
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempLow`. -/
theorem tempLow_def (Tvar : ℝ) : tempLow Tvar = Tvar := rfl
/-- Upper endpoint $T_h' = 2\bar{T} - T_{\mathrm{var}}$ of the initial temperature interval. -/
def tempHigh (Tbar Tvar : ℝ) : ℝ := 2 * Tbar - Tvar
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».tempHigh`. -/
theorem tempHigh_def (Tbar Tvar : ℝ) : tempHigh Tbar Tvar = 2 * Tbar - Tvar := rfl
/-- When $T_{\mathrm{var}} < \bar{T}$, the mean temperature $\bar{T}$ lies strictly between
`tempLow Tvar` and `tempHigh Tbar Tvar`. -/
theorem tempLow_lt_Tbar_lt_tempHigh {Tbar Tvar : ℝ} (h : Tvar < Tbar) :
    tempLow Tvar < Tbar ∧ Tbar < tempHigh Tbar Tvar := by
  rw [tempLow_def, tempHigh_def]; exact ⟨h, by linarith⟩
/-- Midpoint identity: `(tempLow Tvar + tempHigh Tbar Tvar) / 2 = Tbar`. -/
@[simp, grind =] theorem tempLow_add_tempHigh_div_two (Tbar Tvar : ℝ) :
    (tempLow Tvar + tempHigh Tbar Tvar) / 2 = Tbar := by rw [tempLow_def, tempHigh_def]; ring

/-- Uniformly spaced $N$-particle initial temperature grid spanning
`[tempLow Tvar, tempHigh Tbar Tvar]` for $N \ge 2$:
$T_k^0 = T_l' + \frac{k}{N - 1}(T_h' - T_l')$. -/
def uniformTempGrid (N : ℕ) (Tbar Tvar : ℝ) (k : Fin N) : ℝ :=
  tempLow Tvar + ((k : ℕ) : ℝ) / ((N : ℝ) - 1) * (tempHigh Tbar Tvar - tempLow Tvar)
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».uniformTempGrid`. -/
theorem uniformTempGrid_def (N : ℕ) (Tbar Tvar : ℝ) (k : Fin N) :
    uniformTempGrid N Tbar Tvar k =
      tempLow Tvar + ((k : ℕ) : ℝ) / ((N : ℝ) - 1) * (tempHigh Tbar Tvar - tempLow Tvar) := rfl
/-- At index $k = 0$, `uniformTempGrid` equals `tempLow`. -/
@[simp, grind =] theorem uniformTempGrid_zero {N : ℕ} [NeZero N] (Tbar Tvar : ℝ) :
    uniformTempGrid N Tbar Tvar 0 = tempLow Tvar := by simp [uniformTempGrid_def]

/-- Whenever $N \ge 2$ and $T_{\mathrm{var}} \le \bar{T}$, every grid temperature lies in
`[tempLow Tvar, tempHigh Tbar Tvar]`. -/
theorem uniformTempGrid_mem_Icc {N : ℕ} (hN : 2 ≤ N) {Tbar Tvar : ℝ} (h : Tvar ≤ Tbar)
    (k : Fin N) :
    uniformTempGrid N Tbar Tvar k ∈ Set.Icc (tempLow Tvar) (tempHigh Tbar Tvar) := by
  have hN_cast : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hdenom : 0 < (N : ℝ) - 1 := by linarith
  have hk_le : ((k : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
    have hk1' : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
    linarith
  have hgap : 0 ≤ tempHigh Tbar Tvar - tempLow Tvar := by rw [tempLow_def, tempHigh_def]; linarith
  have hfrac₀ : 0 ≤ ((k : ℕ) : ℝ) / ((N : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hdenom.le
  have hfrac₁ : ((k : ℕ) : ℝ) / ((N : ℝ) - 1) ≤ 1 := (div_le_one hdenom).mpr hk_le
  rw [uniformTempGrid_def]
  refine ⟨by nlinarith, ?_⟩
  linarith [mul_le_mul_of_nonneg_right hfrac₁ hgap]

/-- Strict monotonicity of the initial temperature grid $k \mapsto T_k^0$ for $N \ge 2$ whenever
$T_{\mathrm{var}} < \bar{T}$. -/
theorem uniformTempGrid_strictMono {N : ℕ} (hN : 2 ≤ N) {Tbar Tvar : ℝ} (h : Tvar < Tbar) :
    StrictMono (uniformTempGrid N Tbar Tvar) := by
  intro i j hij
  have hN_cast : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hdenom : 0 < (N : ℝ) - 1 := by linarith
  have hgap : 0 < tempHigh Tbar Tvar - tempLow Tvar := by
    rw [tempLow_def, tempHigh_def]; linarith
  have hij_real : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.mpr hij
  rw [uniformTempGrid_def, uniformTempGrid_def]
  gcongr

/-- Reversal symmetry of `uniformTempGrid`: for $N \ge 2$, pairing $k$ with `k.rev` gives
$2\bar{T}$. -/
theorem uniformTempGrid_add_rev {N : ℕ} (hN : 2 ≤ N) (Tbar Tvar : ℝ) (k : Fin N) :
    uniformTempGrid N Tbar Tvar k + uniformTempGrid N Tbar Tvar k.rev = 2 * Tbar := by
  have hN_cast : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hdenom : (N : ℝ) - 1 ≠ 0 := by linarith
  have hsum_nat : (k : ℕ) + (k.rev : ℕ) + 1 = N := by rw [Fin.val_rev]; omega
  have hsum_real : ((k : ℕ) : ℝ) + ((k.rev : ℕ) : ℝ) = (N : ℝ) - 1 := by
    have hcast : ((k : ℕ) : ℝ) + ((k.rev : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsum_nat
    linarith
  rw [uniformTempGrid_def, uniformTempGrid_def, tempLow_def, tempHigh_def]
  calc Tvar + ((k : ℕ) : ℝ) / ((N : ℝ) - 1) * (2 * Tbar - Tvar - Tvar) +
        (Tvar + ((k.rev : ℕ) : ℝ) / ((N : ℝ) - 1) * (2 * Tbar - Tvar - Tvar))
      = 2 * Tvar + (((k : ℕ) : ℝ) + ((k.rev : ℕ) : ℝ)) / ((N : ℝ) - 1) *
          (2 * Tbar - 2 * Tvar) := by ring
    _ = 2 * Tvar + 1 * (2 * Tbar - 2 * Tvar) := by rw [hsum_real, div_self hdenom]
    _ = 2 * Tbar := by ring

/-- Exact mean-temperature preservation: for $N \ge 2$, the arithmetic mean of `uniformTempGrid`
equals $\bar{T}$. -/
theorem mean_uniformTempGrid_eq {N : ℕ} (hN : 2 ≤ N) (Tbar Tvar : ℝ) :
    (N : ℝ)⁻¹ * ∑ k : Fin N, uniformTempGrid N Tbar Tvar k = Tbar := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hrev : (∑ k : Fin N, uniformTempGrid N Tbar Tvar k.rev) =
      ∑ k : Fin N, uniformTempGrid N Tbar Tvar k :=
    Equiv.sum_comp Fin.revPerm (uniformTempGrid N Tbar Tvar)
  have h2sum : 2 * ∑ k : Fin N, uniformTempGrid N Tbar Tvar k = (N : ℝ) * (2 * Tbar) := by
    calc 2 * ∑ k : Fin N, uniformTempGrid N Tbar Tvar k
        = (∑ k : Fin N, uniformTempGrid N Tbar Tvar k) +
            ∑ k : Fin N, uniformTempGrid N Tbar Tvar k.rev := by linarith [hrev]
      _ = ∑ k : Fin N, (uniformTempGrid N Tbar Tvar k + uniformTempGrid N Tbar Tvar k.rev) :=
          Finset.sum_add_distrib.symm
      _ = ∑ _k : Fin N, (2 * Tbar) :=
          Finset.sum_congr rfl fun k _ ↦ uniformTempGrid_add_rev hN Tbar Tvar k
      _ = (N : ℝ) * (2 * Tbar) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hsum : ∑ k : Fin N, uniformTempGrid N Tbar Tvar k = (N : ℝ) * Tbar := by linarith
  rw [hsum, inv_mul_cancel_left₀ hN_pos.ne']

end MultiplicativeNoiseAndInit

/-! ### Multimodal benchmark objectives, marginalized metrics, and concrete 2D instantiation -/

section Benchmarks

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {d : ℕ} {g : Fin d → X → ℝ}
    (hg : ∀ j : Fin d, Continuous (g j)) :
    Continuous (fun x : X ↦ ∑ j : Fin d, g j x) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin d)) continuous_const fun j s hj ih ↦ ?_
  simp_rw [Finset.sum_insert hj]; exact (hg j).add ih

/-- The $d$-dimensional Ackley benchmark function
$\mathcal{F}(x) = -20\exp\bigl(-\frac{1}{5}\sqrt{\frac{1}{d}\sum_{j=1}^d x_j^2}\bigr)
- \exp\bigl(\frac{1}{d}\sum_{j=1}^d \cos(2\pi x_j)\bigr) + 20 + e$,
reusing `Optimization.ackleyStandard` (`PaperLib.Optimization.ConsensusBased.Benchmarks`). -/
noncomputable def ackley {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Optimization.ackleyStandard x

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».ackley`. -/
theorem ackley_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ackley x =
      -20 * Real.exp (-(1 / 5 : ℝ) * Real.sqrt ((d : ℝ)⁻¹ * ∑ j : Fin d, x j ^ 2)) -
        Real.exp ((d : ℝ)⁻¹ * ∑ j : Fin d, Real.cos (2 * Real.pi * x j)) + 20 +
        Real.exp 1 := by
  rw [ackley, Optimization.ackleyStandard_def]
  norm_num [div_eq_inv_mul, mul_comm]

/-- `Papers.«arxiv-2512.13522».ackley` is continuous on $\mathbb{R}^d$. -/
@[fun_prop] theorem continuous_ackley {d : ℕ} : Continuous (ackley (d := d)) :=
  Optimization.continuous_ackleyStandard

/-- Central symmetry of `Papers.«arxiv-2512.13522».ackley`: $\mathcal{F}(-x) = \mathcal{F}(x)$. -/
theorem ackley_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ackley (-x) = ackley x :=
  Optimization.ackleyStandard_neg x

/-- In positive dimension $d \ge 1$, `Papers.«arxiv-2512.13522».ackley` vanishes at the origin. -/
@[simp, grind =] theorem ackley_zero {d : ℕ} [NeZero d] :
    ackley (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  Optimization.ackleyStandard_zero

/-- In positive dimension $d \ge 1$, `ackley` is nonnegative everywhere. -/
theorem ackley_nonneg {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ackley x :=
  Optimization.ackleyStandard_nonneg x

/-- In positive dimension $d \ge 1$, the origin is the unique root and global minimizer of
`Papers.«arxiv-2512.13522».ackley`. -/
theorem ackley_eq_zero_iff {d : ℕ} [NeZero d] {x : EuclideanSpace ℝ (Fin d)} :
    ackley x = 0 ↔ x = 0 :=
  Optimization.ackleyStandard_eq_zero_iff

/-- In positive dimension $d \ge 1$, `ackley` is strictly positive away from the origin. -/
theorem ackley_pos_of_ne_zero {d : ℕ} [NeZero d] {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < ackley x :=
  (ackley_nonneg x).lt_of_ne' (mt ackley_eq_zero_iff.mp hx)

/-- The $d$-dimensional Rastrigin benchmark function
$\mathcal{F}(x) = 10d + \sum_{j=1}^d \bigl(x_j^2 - 10\cos(2\pi x_j)\bigr)$,
built from `Optimization.rastriginCoord` (`PaperLib.Optimization.ConsensusBased.Benchmarks`). -/
noncomputable def rastrigin {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  10 * (d : ℝ) + ∑ j : Fin d, Optimization.rastriginCoord (x j)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».rastrigin`. -/
theorem rastrigin_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rastrigin x =
      10 * (d : ℝ) + ∑ j : Fin d, (x j ^ 2 - 10 * Real.cos (2 * Real.pi * x j)) := by
  simp_rw [rastrigin, Optimization.rastriginCoord_def]

/-- Separable coordinate decomposition of `rastrigin` into nonnegative summands
$x_j^2 + 10(1 - \cos(2\pi x_j)) = \mathrm{rastriginCoord}(x_j) + 10$. -/
theorem rastrigin_eq_sum {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    rastrigin x = ∑ j : Fin d, (x j ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * x j))) := by
  rw [rastrigin]
  have h10 : 10 * (d : ℝ) = ∑ _j : Fin d, (10 : ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
  rw [h10, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Optimization.rastriginCoord_def]
  ring

/-- Relation between `Papers.«arxiv-2512.13522».rastrigin` and
`Optimization.rastriginNormalized` for $d \ge 1$. -/
theorem rastrigin_eq_dim_mul_rastriginNormalized_add {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) :
    rastrigin x = (d : ℝ) * (Optimization.rastriginNormalized x + 10) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [rastrigin, Optimization.rastriginNormalized_def, mul_add, ← mul_assoc,
    mul_inv_cancel₀ hd, one_mul]
  ring

/-- `Papers.«arxiv-2512.13522».rastrigin` is continuous on $\mathbb{R}^d$. -/
@[fun_prop] theorem continuous_rastrigin {d : ℕ} : Continuous (rastrigin (d := d)) :=
  continuous_const.add <|
    continuous_sum_fin fun j ↦
      Optimization.contDiff_rastriginCoord.continuous.comp (PiLp.continuous_apply 2 _ j)

/-- Central symmetry of `Papers.«arxiv-2512.13522».rastrigin`:
$\mathcal{F}(-x) = \mathcal{F}(x)$. -/
theorem rastrigin_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : rastrigin (-x) = rastrigin x := by
  simp [rastrigin]

/-- `Papers.«arxiv-2512.13522».rastrigin` vanishes at the origin. -/
@[simp, grind =] theorem rastrigin_zero {d : ℕ} :
    rastrigin (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [rastrigin]
  ring

/-- Quadratic coercivity lower bound: $\|x\|^2 \le \mathrm{rastrigin}(x)$ on $\mathbb{R}^d$. -/
theorem norm_sq_le_rastrigin {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ^ 2 ≤ rastrigin x := by
  rw [EuclideanSpace.norm_sq_eq, rastrigin_eq_sum]
  gcongr with j; rw [Real.norm_eq_abs, sq_abs]; linarith [Real.cos_le_one (2 * Real.pi * x j)]

/-- `Papers.«arxiv-2512.13522».rastrigin` is strictly positive away from the origin. -/
theorem rastrigin_pos_of_ne_zero {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    0 < rastrigin x :=
  (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (norm_sq_le_rastrigin x)

/-- `Papers.«arxiv-2512.13522».rastrigin` is nonnegative everywhere on $\mathbb{R}^d$. -/
theorem rastrigin_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ rastrigin x :=
  (sq_nonneg ‖x‖).trans (norm_sq_le_rastrigin x)

/-- The origin is the unique root and global minimizer of
`Papers.«arxiv-2512.13522».rastrigin`. -/
theorem rastrigin_eq_zero_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    rastrigin x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by by_contra hx; exact (rastrigin_pos_of_ne_zero hx).ne' h,
   fun h ↦ by subst h; exact rastrigin_zero⟩

/-- Derivative of the one-dimensional Rastrigin coordinate profile
$t \mapsto t^2 + 10(1 - \cos(2\pi t))$ at any $t \in \mathbb{R}$. -/
theorem hasDerivAt_rastrigin_coord (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * s)))
      (2 * t + 20 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-Real.sin (2 * Real.pi * t) * (2 * Real.pi)) t :=
    (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t h2
  have h4 : HasDerivAt (fun s : ℝ ↦ 10 * (1 - Real.cos (2 * Real.pi * s)))
      (20 * Real.pi * Real.sin (2 * Real.pi * t)) t := by
    convert ((hasDerivAt_const t (1 : ℝ)).sub h3).const_mul (10 : ℝ) using 1
    ring
  exact h1.add h4

/-- One-dimensional directional derivative factor $2t + 20\pi\sin(2\pi t)$ of `rastrigin`:
strictly positive throughout the right open basin half-interval $(0, 1 / 2)$. -/
theorem rastrigin_coord_deriv_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < 2 * t + 20 * Real.pi * Real.sin (2 * Real.pi * t) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsin : 0 < Real.sin (2 * Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [ht.1]) (by nlinarith [ht.2])
  nlinarith [ht.1]

/-- One-dimensional directional derivative factor $2t + 20\pi\sin(2\pi t)$ of `rastrigin`:
strictly negative throughout the left open basin half-interval $(-1 / 2, 0)$. -/
theorem rastrigin_coord_deriv_neg_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    2 * t + 20 * Real.pi * Real.sin (2 * Real.pi * t) < 0 := by
  have hneg : -t ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hpos := rastrigin_coord_deriv_pos_of_mem_Ioo hneg
  have hsin : Real.sin (2 * Real.pi * (-t)) = -Real.sin (2 * Real.pi * t) := by
    rw [mul_neg, Real.sin_neg]
  rw [hsin] at hpos
  linarith

/-- Strict monotonicity of the one-dimensional Rastrigin coordinate profile
$t \mapsto t^2 + 10(1 - \cos(2\pi t))$ on the right basin half-interval $[0, 1 / 2]$. -/
theorem strictMonoOn_rastrigin_coord_Icc :
    StrictMonoOn (fun t : ℝ ↦ t ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * t)))
      (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) ?_ fun t ht ↦ ?_
  · fun_prop
  · rw [interior_Icc] at ht
    rw [(hasDerivAt_rastrigin_coord t).deriv]
    exact rastrigin_coord_deriv_pos_of_mem_Ioo ht

/-- Strict antitonicity of the one-dimensional Rastrigin coordinate profile
$t \mapsto t^2 + 10(1 - \cos(2\pi t))$ on the left basin half-interval $[-1 / 2, 0]$. -/
theorem strictAntiOn_rastrigin_coord_Icc :
    StrictAntiOn (fun t : ℝ ↦ t ^ 2 + 10 * (1 - Real.cos (2 * Real.pi * t)))
      (Set.Icc (-1 / 2 : ℝ) 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1 / 2) 0) ?_ fun t ht ↦ ?_
  · fun_prop
  · rw [interior_Icc] at ht
    rw [(hasDerivAt_rastrigin_coord t).deriv]
    exact rastrigin_coord_deriv_neg_of_mem_Ioo ht

/-- Marginalized hyperparameter performance metric
$M_1(t) = |\kappa|^{-1}|\gamma|^{-1}\sum_{k \in \kappa}\sum_{g \in \gamma} M(t, k, g)$. -/
def marginalizedMetric {τ κ γ : Type*} [Fintype κ] [Fintype γ]
    (M : τ → κ → γ → ℝ) (t : τ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * (Fintype.card γ : ℝ)⁻¹ * ∑ k : κ, ∑ g : γ, M t k g
/-- Definitional unfolding of `Papers.«arxiv-2512.13522».marginalizedMetric`. -/
theorem marginalizedMetric_def {τ κ γ : Type*} [Fintype κ] [Fintype γ]
    (M : τ → κ → γ → ℝ) (t : τ) :
    marginalizedMetric M t =
      (Fintype.card κ : ℝ)⁻¹ * (Fintype.card γ : ℝ)⁻¹ * ∑ k : κ, ∑ g : γ, M t k g := rfl
/-- Product-cardinality form of `Papers.«arxiv-2512.13522».marginalizedMetric`. -/
theorem marginalizedMetric_eq_inv_mul {τ κ γ : Type*} [Fintype κ] [Fintype γ]
    (M : τ → κ → γ → ℝ) (t : τ) :
    marginalizedMetric M t =
      ((Fintype.card κ : ℝ) * (Fintype.card γ : ℝ))⁻¹ * ∑ k : κ, ∑ g : γ, M t k g := by
  rw [marginalizedMetric_def, mul_inv]

/-- On nonempty hyperparameter grids, marginalizing a function independent of $(k, g)$ recovers
its value at $t$. -/
@[simp] theorem marginalizedMetric_const {τ κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ] (c : τ → ℝ) (t : τ) :
    marginalizedMetric (fun s (_ : κ) (_ : γ) ↦ c s) t = c t := by
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hγ : (Fintype.card γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [marginalizedMetric_def]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hκ, hγ]

/-- Interval preservation for `marginalizedMetric` on nonempty finite grids. -/
theorem marginalizedMetric_mem_Icc {τ κ γ : Type*} [Fintype κ] [Fintype γ]
    [Nonempty κ] [Nonempty γ] {M : τ → κ → γ → ℝ} {t : τ} {a b : ℝ}
    (hM : ∀ k : κ, ∀ g : γ, M t k g ∈ Set.Icc a b) :
    marginalizedMetric M t ∈ Set.Icc a b := by
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hγ : (0 : ℝ) < Fintype.card γ := Nat.cast_pos.mpr Fintype.card_pos
  rw [marginalizedMetric_def]; refine ⟨?_, ?_⟩
  · calc a = (Fintype.card κ : ℝ)⁻¹ * (Fintype.card γ : ℝ)⁻¹ * ∑ _k : κ, ∑ _g : γ, a := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hκ.ne', hγ.ne']
      _ ≤ (Fintype.card κ : ℝ)⁻¹ * (Fintype.card γ : ℝ)⁻¹ * ∑ k : κ, ∑ g : γ, M t k g := by
          gcongr with k _ g; exact (hM k g).1
  · calc (Fintype.card κ : ℝ)⁻¹ * (Fintype.card γ : ℝ)⁻¹ * ∑ k : κ, ∑ g : γ, M t k g
        ≤ (Fintype.card κ : ℝ)⁻¹ * (Fintype.card γ : ℝ)⁻¹ * ∑ _k : κ, ∑ _g : γ, b := by
          gcongr with k _ g; exact (hM k g).2
      _ = b := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [hκ.ne', hγ.ne']

/-- Iterated `monteCarloMean` representation of `marginalizedMetric` on `Fin`-indexed grids. -/
theorem marginalizedMetric_fin_eq_monteCarloMean {τ : Type*} {N₁ N₂ : ℕ}
    (M : τ → Fin N₁ → Fin N₂ → ℝ) (t : τ) :
    marginalizedMetric M t =
      monteCarloMean (fun k : Fin N₁ ↦ monteCarloMean (fun g : Fin N₂ ↦ M t k g)) := by
  rw [marginalizedMetric_def, monteCarloMean_def]
  simp_rw [monteCarloMean_def, ← Finset.mul_sum]; simp only [Fintype.card_fin]; ring

/-- Concrete 2-particle ensemble in $\mathbb{R}^2$ placing particle $0$ at $(1/2, 0)$ with lower
temperature $T_0 = 1/2$ and particle $1$ at the Rastrigin global minimizer $(0, 0)$ with higher
temperature $T_1 = 3/2$ drawn from `uniformTempGrid 2 1 (1 / 2)`. -/
noncomputable def benchmarkEnsemble2D : Ensemble 2 2 where
  pos | 0 => !₂[(1 / 2 : ℝ), 0] | 1 => 0
  temp := uniformTempGrid 2 1 (1 / 2)

/-- Concrete end-to-end verification on `Papers.«arxiv-2512.13522».benchmarkEnsemble2D` combining
`rastrigin`, `bestParticle`, `admissibleIndices`, `admissibleMean`, `meanSquaredError`,
`uniformTempGrid`, `multTempNoise`, and `nanbuTempStep`: `bestParticle` selects $(0, 0)$,
`admissibleMean` equals $(1 / 4, 0)$ with `meanSquaredError = 1 / 32`, `uniformTempGrid` has
mean $1$, and one `nanbuTempStep` over $\{(0, 1)\}$ warms particle $0$ ($1 / 2 \mapsto 7 / 8$)
and cools particle $1$ ($3 / 2 \mapsto 5 / 8$). -/
theorem benchmarkEnsemble2D_properties :
    bestParticle rastrigin benchmarkEnsemble2D.pos = 0 ∧
    rastrigin (benchmarkEnsemble2D.pos 0) = 81 / 4 ∧
    admissibleIndices benchmarkEnsemble2D.pos = Finset.univ ∧
    admissibleMean benchmarkEnsemble2D.pos = !₂[(1 / 4 : ℝ), 0] ∧
    meanSquaredError (admissibleMean benchmarkEnsemble2D.pos) 0 = 1 / 32 ∧
    (2 : ℝ)⁻¹ * ∑ k : Fin 2, benchmarkEnsemble2D.temp k = 1 ∧
    nanbuTempStep rastrigin (1 / 2) (1 / 4) multTempNoise {(0, 1)}
      (fun _ ↦ 1 / 4) (fun _ ↦ -1 / 4) benchmarkEnsemble2D 0 = 7 / 8 ∧
    nanbuTempStep rastrigin (1 / 2) (1 / 4) multTempNoise {(0, 1)}
      (fun _ ↦ 1 / 4) (fun _ ↦ -1 / 4) benchmarkEnsemble2D 1 = 5 / 8 := by
  have hF0 : rastrigin (benchmarkEnsemble2D.pos 0) = 81 / 4 := by
    rw [rastrigin_eq_sum, Fin.sum_univ_two]
    have h00 : benchmarkEnsemble2D.pos 0 0 = 1 / 2 := by simp [benchmarkEnsemble2D]
    have h01 : benchmarkEnsemble2D.pos 0 1 = 0 := by simp [benchmarkEnsemble2D]
    rw [h00, h01]
    have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [hpi, Real.cos_pi, mul_zero, Real.cos_zero]; norm_num
  have hF1 : rastrigin (benchmarkEnsemble2D.pos 1) = 0 := by
    change rastrigin (0 : EuclideanSpace ℝ (Fin 2)) = 0; exact rastrigin_zero
  have hbest_idx : bestParticleIdx rastrigin benchmarkEnsemble2D.pos = 1 := by
    refine bestParticleIdx_eq_of_lt ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> linarith
    · obtain rfl : j = 0 := Fin.ext (by omega); linarith
  have hbest : bestParticle rastrigin benchmarkEnsemble2D.pos = 0 := by
    rw [bestParticle_def, hbest_idx]; rfl
  have hAdm : admissibleIndices benchmarkEnsemble2D.pos = Finset.univ := by
    ext i; simp only [mem_admissibleIndices_iff, Finset.mem_univ, iff_true]; intro j
    (fin_cases i <;> fin_cases j <;> simp [benchmarkEnsemble2D]); norm_num
  have hMean : admissibleMean benchmarkEnsemble2D.pos = !₂[(1 / 4 : ℝ), 0] := by
    ext j; rw [admissibleMean_apply, hAdm, Fin.sum_univ_two]
    (fin_cases j <;> simp [benchmarkEnsemble2D]); norm_num
  have hMSE : meanSquaredError (admissibleMean benchmarkEnsemble2D.pos) 0 = 1 / 32 := by
    rw [hMean, meanSquaredError_def, Fin.sum_univ_two]; simp; norm_num
  have hGridMean : (2 : ℝ)⁻¹ * ∑ k : Fin 2, benchmarkEnsemble2D.temp k = 1 :=
    mean_uniformTempGrid_eq (by decide) 1 (1 / 2)
  have hM : IsDisjointMatching ({(0, 1)} : Finset (Fin 2 × Fin 2)) := by simp
  have hT0 : benchmarkEnsemble2D.temp 0 = 1 / 2 := by
    simp [benchmarkEnsemble2D, uniformTempGrid_def, tempLow_def, tempHigh_def]
  have hT1 : benchmarkEnsemble2D.temp 1 = 3 / 2 := by
    simp [benchmarkEnsemble2D, uniformTempGrid_def, tempLow_def, tempHigh_def]; norm_num
  have hchi01 : castChi rastrigin (benchmarkEnsemble2D.pos 0) (benchmarkEnsemble2D.pos 1)
      (benchmarkEnsemble2D.temp 0) (benchmarkEnsemble2D.temp 1) = 0 :=
    castChi_of_not fun h ↦ by linarith [h.1]
  have hchi10 : castChi rastrigin (benchmarkEnsemble2D.pos 1) (benchmarkEnsemble2D.pos 0)
      (benchmarkEnsemble2D.temp 1) (benchmarkEnsemble2D.temp 0) = 1 :=
    castChi_of_lt (by linarith) (by linarith)
  have hStep0 : nanbuTempStep rastrigin (1 / 2) (1 / 4) multTempNoise {(0, 1)}
      (fun _ ↦ 1 / 4) (fun _ ↦ -1 / 4) benchmarkEnsemble2D 0 = 7 / 8 := by
    rw [nanbuTempStep_apply_left _ _ _ _ hM _ _ _ (Finset.mem_singleton_self _),
      tempUpdateLeft_def, hchi01, hchi10, multTempNoise_apply, hT0, hT1]; norm_num
  have hStep1 : nanbuTempStep rastrigin (1 / 2) (1 / 4) multTempNoise {(0, 1)}
      (fun _ ↦ 1 / 4) (fun _ ↦ -1 / 4) benchmarkEnsemble2D 1 = 5 / 8 := by
    rw [nanbuTempStep_apply_right _ _ _ _ hM _ _ _ (Finset.mem_singleton_self _),
      tempUpdateRight_def, hchi01, hchi10, multTempNoise_apply, hT0, hT1]; norm_num
  exact ⟨hbest, hF0, hAdm, hMean, hMSE, hGridMean, hStep0, hStep1⟩

end Benchmarks

end Papers.arxiv_2512_13522

end
