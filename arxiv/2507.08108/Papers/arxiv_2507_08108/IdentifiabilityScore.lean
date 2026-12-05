module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import «Papers».arxiv_2507_08108.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Likelihood, Score Maps, and Gradient Bridges (`arXiv:2507.08108v1`)

This module formalizes the continuous parameter space, higher-order distance derivatives,
normalized empirical and population log-likelihoods, empirical and population score maps, the
auxiliary expectation map $\boldsymbol{f}_\alpha$, and the strict Fréchet derivative bridges between
the log-likelihood gradients and the rescaled score maps under standard Lean axioms:

1. **Parameter space and higher-order distance calculus**: Euclidean parameter vectors
   `mallowsParam` on `EuclideanSpace ℝ (Fin 2)`, coordinate projections `mallowsProj`, the open
   positive quadrant `mallowsParamSpace`, second $\alpha$-derivatives `mallowsSecondDerivCoordDist`
   and `mallowsSecondDerivDist`, the universal lower bound $2 \le d_\alpha(\pi, \sigma)$ for
   $\pi \ne \sigma$ and $\alpha \ge 0$ (`two_le_mallowsDist_of_ne`), and exact transposition
   evaluations (`mallowsDist_swap_one`, `mallowsDerivDist_swap_one`).
2. **Log-likelihoods, score maps, auxiliary expectation map, and gradient bridges**: normalized
   empirical and population log-likelihoods (`mallowsEmpiricalLogLik`, `mallowsPopLogLik`),
   the auxiliary expectation map $\boldsymbol{f}_\alpha$ (`mallowsAuxMap`), empirical and population
   score maps (`mallowsEmpiricalScore`, `mallowsPopScore`), strict Fréchet derivative formulas
   (`hasStrictFDerivAt_log_mallowsPartition`, `hasStrictFDerivAt_mallowsEmpiricalLogLik`,
   `hasStrictFDerivAt_mallowsPopLogLik`), and critical-point equivalence on $(0, \infty)^2$
   (`fderiv_mallowsEmpiricalLogLik_eq_zero_iff`, `fderiv_mallowsPopLogLik_eq_zero_iff`).

## Main declarations

* `Papers.arxiv_2507_08108.mallowsParam`,
  `Papers.arxiv_2507_08108.mallowsProj`,
  `Papers.arxiv_2507_08108.mallowsParamSpace`,
  `Papers.arxiv_2507_08108.mallowsSecondDerivDist`,
  `Papers.arxiv_2507_08108.two_le_mallowsDist_of_ne`,
  `Papers.arxiv_2507_08108.mallowsDist_swap_one`,
  `Papers.arxiv_2507_08108.mallowsDerivDist_swap_one`.
* `Papers.arxiv_2507_08108.mallowsEmpiricalLogLik`,
  `Papers.arxiv_2507_08108.mallowsPopLogLik`,
  `Papers.arxiv_2507_08108.mallowsAuxMap`,
  `Papers.arxiv_2507_08108.mallowsEmpiricalScore`,
  `Papers.arxiv_2507_08108.mallowsPopScore`,
  `Papers.arxiv_2507_08108.hasStrictFDerivAt_mallowsEmpiricalLogLik`,
  `Papers.arxiv_2507_08108.hasStrictFDerivAt_mallowsPopLogLik`,
  `Papers.arxiv_2507_08108.fderiv_mallowsEmpiricalLogLik_eq_zero_iff`,
  `Papers.arxiv_2507_08108.fderiv_mallowsPopLogLik_eq_zero_iff`.

## Source correspondence

Corresponds to `arXiv:2507.08108v1`:

* `text/mle.tex` (lines 4–10, 67–87): empirical log-likelihood $\mathcal{L}_m$, empirical score
  $\Psi_m$, log-partition identities, and gradient rescaling relation.
* `text/appendix.tex` (`\label{lm: identifiable}`, lines 404–485): normalized log-likelihood,
  population score $\Psi(\theta)$, and auxiliary expectation map $\boldsymbol{f}_\alpha$.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset MeasureTheory Set WithLp

/-! ### 1. Parameter Vectors, Positive Quadrant, and Distance Calculus -/

/-- Two-dimensional Euclidean parameter vector $(\alpha, \beta) \in \mathbb{R}^2$ represented in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mallowsParam (α β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![α, β]

/-- Definitional unfolding of `mallowsParam`. -/
theorem mallowsParam_def (α β : ℝ) :
    mallowsParam α β = toLp 2 ![α, β] :=
  rfl

@[simp, grind =]
theorem mallowsParam_zero (α β : ℝ) : mallowsParam α β 0 = α :=
  rfl

@[simp, grind =]
theorem mallowsParam_one (α β : ℝ) : mallowsParam α β 1 = β :=
  rfl

@[simp]
theorem mallowsParam_ofLp_zero (α β : ℝ) : (mallowsParam α β).ofLp 0 = α :=
  rfl

@[simp]
theorem mallowsParam_ofLp_one (α β : ℝ) : (mallowsParam α β).ofLp 1 = β :=
  rfl

/-- Eta-expansion of a vector in `EuclideanSpace ℝ (Fin 2)` as `mallowsParam (θ 0) (θ 1)`. -/
@[simp]
theorem mallowsParam_eta (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsParam (θ 0) (θ 1) = θ := by
  ext i
  fin_cases i <;> rfl

/-- Injectivity characterization for `mallowsParam`. -/
@[simp]
theorem mallowsParam_inj {α₁ β₁ α₂ β₂ : ℝ} :
    mallowsParam α₁ β₁ = mallowsParam α₂ β₂ ↔ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h

/-- Decomposition of `mallowsParam α β` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem mallowsParam_eq_smul_single (α β : ℝ) :
    mallowsParam α β =
      α • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        β • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [mallowsParam_def, EuclideanSpace.single]

/-- Continuous linear coordinate projection `θ ↦ θ i` on `EuclideanSpace ℝ (Fin 2)` with codomain
`ℝ`. -/
noncomputable def mallowsProj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

@[simp]
theorem mallowsProj_apply (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsProj i θ = θ i :=
  rfl

/-- The open positive parameter quadrant $(0, \infty)^2 \subseteq \mathbb{R}^2$ inside
`EuclideanSpace ℝ (Fin 2)`. -/
def mallowsParamSpace : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | 0 < θ 0 ∧ 0 < θ 1}

/-- Definitional unfolding of `mallowsParamSpace`. -/
theorem mallowsParamSpace_def :
    mallowsParamSpace = {θ : EuclideanSpace ℝ (Fin 2) | 0 < θ 0 ∧ 0 < θ 1} :=
  rfl

@[simp, grind =]
theorem mem_mallowsParamSpace_iff {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ mallowsParamSpace ↔ 0 < θ 0 ∧ 0 < θ 1 :=
  Iff.rfl

/-- Membership of `mallowsParam α β` in `mallowsParamSpace` (`0 < α ∧ 0 < β`). -/
theorem mallowsParam_mem_mallowsParamSpace {α β : ℝ} :
    mallowsParam α β ∈ mallowsParamSpace ↔ 0 < α ∧ 0 < β :=
  Iff.rfl

/-- `mallowsParamSpace` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_mallowsParamSpace : IsOpen mallowsParamSpace :=
  (isOpen_lt continuous_const (mallowsProj 0).continuous).inter
    (isOpen_lt continuous_const (mallowsProj 1).continuous)

/-- Second $\alpha$-derivative coordinate term $|a - b|^\alpha (\log |a - b|)^2$. -/
noncomputable def mallowsSecondDerivCoordDist {n : ℕ} (α : ℝ) (a b : Fin n) : ℝ :=
  (coordAbsDiff a b) ^ α * (Real.log (coordAbsDiff a b)) ^ 2

/-- Definitional unfolding of `mallowsSecondDerivCoordDist`. -/
theorem mallowsSecondDerivCoordDist_def {n : ℕ} (α : ℝ) (a b : Fin n) :
    mallowsSecondDerivCoordDist α a b =
      (coordAbsDiff a b) ^ α * (Real.log (coordAbsDiff a b)) ^ 2 :=
  rfl

@[simp, grind =]
theorem mallowsSecondDerivCoordDist_self {n : ℕ} (α : ℝ) (a : Fin n) :
    mallowsSecondDerivCoordDist α a a = 0 := by
  simp [mallowsSecondDerivCoordDist_def]

/-- Second partial derivative $\ddot{d}_\alpha(\pi, \sigma) =
\sum_{i \in \mathrm{Fin}\, n} |\pi(i) - \sigma(i)|^\alpha (\log |\pi(i) - \sigma(i)|)^2$
of $d_\alpha(\pi, \sigma)$ with respect to $\alpha$. -/
noncomputable def mallowsSecondDerivDist {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, mallowsSecondDerivCoordDist α (π i) (σ i)

/-- Definitional unfolding of `mallowsSecondDerivDist`. -/
theorem mallowsSecondDerivDist_def {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) :
    mallowsSecondDerivDist α π σ = ∑ i : Fin n, mallowsSecondDerivCoordDist α (π i) (σ i) :=
  rfl

@[simp, grind =]
theorem mallowsSecondDerivDist_self {n : ℕ} (α : ℝ) (π : Equiv.Perm (Fin n)) :
    mallowsSecondDerivDist α π π = 0 := by
  simp [mallowsSecondDerivDist_def]

@[simp]
theorem mallowsSecondDerivDist_mul_right {n : ℕ} (α : ℝ) (π σ τ : Equiv.Perm (Fin n)) :
    mallowsSecondDerivDist α (π * τ) (σ * τ) = mallowsSecondDerivDist α π σ := by
  simp only [mallowsSecondDerivDist_def, Equiv.Perm.mul_apply]
  exact Equiv.sum_comp τ fun j ↦ mallowsSecondDerivCoordDist α (π j) (σ j)

/-- Right-invariance of the expected second $\alpha$-derivative under `mallowsMeasure`. -/
theorem integral_mallowsSecondDerivDist_eq_one (n : ℕ) (α' α β : ℝ) (σ : Equiv.Perm (Fin n)) :
    ∫ π, mallowsSecondDerivDist α' π σ ∂mallowsMeasure n α β σ =
      ∫ π, mallowsSecondDerivDist α' π 1 ∂mallowsMeasure n α β 1 := by
  have h := integral_mallowsMeasure_eq_one n α β σ (fun π ↦ mallowsSecondDerivDist α' π 1)
  simpa only [← mallowsSecondDerivDist_mul_right α' _ 1 σ, inv_mul_cancel_right, one_mul] using h

/-- Strict derivative of `x ↦ mallowsCoordDist x a b` at any `α > 0`. -/
theorem hasStrictDerivAt_mallowsCoordDist {n : ℕ} {α : ℝ} (hα : 0 < α) (a b : Fin n) :
    HasStrictDerivAt (fun x ↦ mallowsCoordDist x a b) (mallowsDerivCoordDist α a b) α := by
  by_cases hab : a = b
  · subst hab
    rw [mallowsDerivCoordDist_self]
    refine (hasStrictDerivAt_const α (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hα] with x hx
    exact (mallowsCoordDist_self hx a).symm
  · have hpos : 0 < coordAbsDiff a b := (coordAbsDiff_pos_iff a b).mpr hab
    simpa only [mallowsCoordDist_def, mallowsDerivCoordDist_def] using
      Real.hasStrictDerivAt_const_rpow hpos α

/-- Strict derivative of `x ↦ mallowsDist x π σ` at any `α > 0`. -/
theorem hasStrictDerivAt_mallowsDist {n : ℕ} {α : ℝ} (hα : 0 < α) (π σ : Equiv.Perm (Fin n)) :
    HasStrictDerivAt (fun x ↦ mallowsDist x π σ) (mallowsDerivDist α π σ) α := by
  simpa only [mallowsDist_def, mallowsDerivDist_def] using
    HasStrictDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasStrictDerivAt_mallowsCoordDist hα (π i) (σ i)

/-- Strict derivative of `x ↦ mallowsDerivCoordDist x a b` at any `α : ℝ`. -/
theorem hasStrictDerivAt_mallowsDerivCoordDist {n : ℕ} (α : ℝ) (a b : Fin n) :
    HasStrictDerivAt (fun x ↦ mallowsDerivCoordDist x a b)
      (mallowsSecondDerivCoordDist α a b) α := by
  by_cases hab : a = b
  · subst hab
    rw [mallowsSecondDerivCoordDist_self]
    simpa only [mallowsDerivCoordDist_self] using hasStrictDerivAt_const α (0 : ℝ)
  · have hpos : 0 < coordAbsDiff a b := (coordAbsDiff_pos_iff a b).mpr hab
    have hmul := (Real.hasStrictDerivAt_const_rpow hpos α).mul_const (Real.log (coordAbsDiff a b))
    simpa only [mallowsDerivCoordDist_def, mallowsSecondDerivCoordDist_def, sq, mul_assoc] using
      hmul

/-- Strict derivative of `x ↦ mallowsDerivDist x π σ` at any `α : ℝ`. -/
theorem hasStrictDerivAt_mallowsDerivDist {n : ℕ} (α : ℝ) (π σ : Equiv.Perm (Fin n)) :
    HasStrictDerivAt (fun x ↦ mallowsDerivDist x π σ) (mallowsSecondDerivDist α π σ) α := by
  simpa only [mallowsDerivDist_def, mallowsSecondDerivDist_def] using
    HasStrictDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      hasStrictDerivAt_mallowsDerivCoordDist α (π i) (σ i)

/-- Universal lower bound $2 \le d_\alpha(\pi, \sigma)$ for every pair of distinct permutations
$\pi \ne \sigma$ and every nonnegative exponent $\alpha \ge 0$: any non-identity permutation moves
at least two positions, each by at least $1$. -/
theorem two_le_mallowsDist_of_ne {n : ℕ} {α : ℝ} (hα : 0 ≤ α) {π σ : Equiv.Perm (Fin n)}
    (hne : π ≠ σ) : 2 ≤ mallowsDist α π σ := by
  obtain ⟨i₁, hi₁⟩ := DFunLike.ne_iff.mp hne
  let i₂ : Fin n := π⁻¹ (σ i₁)
  have hi₁₂ : i₁ ≠ i₂ := by
    intro heq
    have h1 : π i₂ = σ i₁ := π.apply_symm_apply (σ i₁)
    rw [← heq] at h1
    exact hi₁ h1
  have hi₂ : π i₂ ≠ σ i₂ := by
    intro h2
    have h1 : π i₂ = σ i₁ := π.apply_symm_apply (σ i₁)
    exact hi₁₂ (σ.injective (h1.symm.trans h2))
  have hge_one : ∀ {j : Fin n}, π j ≠ σ j → 1 ≤ mallowsCoordDist α (π j) (σ j) := by
    intro j hj
    rcases coordAbsDiff_eq_zero_or_one_le (π j) (σ j) with h0 | h1
    · exact absurd ((coordAbsDiff_eq_zero_iff (π j) (σ j)).mp h0) hj
    · rw [mallowsCoordDist_def]
      exact Real.one_le_rpow h1 hα
  rw [mallowsDist_def]
  calc
    (2 : ℝ) = 1 + 1 := by norm_num
    _ ≤ mallowsCoordDist α (π i₁) (σ i₁) + mallowsCoordDist α (π i₂) (σ i₂) :=
      add_le_add (hge_one hi₁) (hge_one hi₂)
    _ ≤ ∑ i : Fin n, mallowsCoordDist α (π i) (σ i) :=
      Finset.add_le_sum (fun i _ ↦ mallowsCoordDist_nonneg α (π i) (σ i))
        (Finset.mem_univ i₁) (Finset.mem_univ i₂) hi₁₂

/-- Exact evaluation of $d_\alpha((i\;j), 1) = 2 |i - j|^\alpha$ for distinct `i ≠ j` and
`0 < α`. -/
theorem mallowsDist_swap_one {n : ℕ} {α : ℝ} (hα : 0 < α) {i j : Fin n} (hij : i ≠ j) :
    mallowsDist α (Equiv.swap i j) 1 = 2 * (coordAbsDiff i j) ^ α := by
  rw [mallowsDist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      mallowsCoordDist α (Equiv.swap i j k) ((1 : Equiv.Perm (Fin n)) k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj, mallowsCoordDist_self hα]
  rw [hrest, add_zero]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    mallowsCoordDist_def, coordAbsDiff_comm j i]
  ring

/-- Exact evaluation of $\dot{d}_\alpha((i\;j), 1) = 2 |i - j|^\alpha \log |i - j|$ for distinct
`i ≠ j`. -/
theorem mallowsDerivDist_swap_one {n : ℕ} (α : ℝ) {i j : Fin n} (hij : i ≠ j) :
    mallowsDerivDist α (Equiv.swap i j) 1 =
      2 * ((coordAbsDiff i j) ^ α * Real.log (coordAbsDiff i j)) := by
  rw [mallowsDerivDist_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      mallowsDerivCoordDist α (Equiv.swap i j k) ((1 : Equiv.Perm (Fin n)) k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [hrest, add_zero]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    mallowsDerivCoordDist_def, coordAbsDiff_comm j i]
  ring

/-! ### 2. Log-Likelihoods, Score Maps, Auxiliary Map, and Gradient Bridges -/

/-- Normalized empirical log-likelihood
$\mathcal{L}_m(\alpha, \beta, \sigma) = -\frac{\beta}{m} \sum_{k=0}^{m-1} d_\alpha(\pi_k, \sigma)
- \log Z_n(\alpha, \beta)$ at parameter $\theta = (\alpha, \beta)$. -/
noncomputable def mallowsEmpiricalLogLik (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -θ 1 * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k) σ) -
    Real.log (mallowsPartition n (θ 0) (θ 1) σ)

/-- Definitional unfolding of `mallowsEmpiricalLogLik`. -/
theorem mallowsEmpiricalLogLik_def (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalLogLik n m πs σ θ =
      -θ 1 * ((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k) σ) -
        Real.log (mallowsPartition n (θ 0) (θ 1) σ) :=
  rfl

/-- For sample sizes `1 ≤ m`, `mallowsEmpiricalLogLik` equals the normalized sum of single-sample
log-probabilities $\frac{1}{m} \sum_{k=0}^{m-1} \log \mathbb{P}_{\alpha, \beta, \sigma}(\pi_k)$. -/
theorem mallowsEmpiricalLogLik_eq_avg_log_pmf (n : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (πs : ℕ → Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalLogLik n m πs σ θ =
      (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m,
        Real.log ((mallowsPMF n (θ 0) (θ 1) σ (πs k)).toReal) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : ∀ k : ℕ, Real.log ((mallowsPMF n (θ 0) (θ 1) σ (πs k)).toReal) =
      -θ 1 * mallowsDist (θ 0) (πs k) σ - Real.log (mallowsPartition n (θ 0) (θ 1) σ) := by
    intro k
    rw [mallowsPMF_apply_toReal, Real.log_div (mallowsWeight_pos _ _ _ _).ne'
      (mallowsPartition_ne_zero _ _ _ _), mallowsWeight_def, Real.log_exp]
  simp_rw [hlog, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [mallowsEmpiricalLogLik_def]
  field_simp [hm_ne]

/-- Population expected log-likelihood
$\ell(\alpha, \beta) = -\beta \, \mathbb{E}_{\alpha_0, \beta_0, 1}[d_\alpha(\Pi, 1)]
- \log Z_n(\alpha, \beta)$ under true parameters $(\alpha_0, \beta_0)$. -/
noncomputable def mallowsPopLogLik (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -θ 1 * (∫ π, mallowsDist (θ 0) π 1 ∂mallowsMeasure n α₀ β₀ 1) -
    Real.log (mallowsPartition n (θ 0) (θ 1) 1)

/-- Definitional unfolding of `mallowsPopLogLik`. -/
theorem mallowsPopLogLik_def (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsPopLogLik n α₀ β₀ θ =
      -θ 1 * (∫ π, mallowsDist (θ 0) π 1 ∂mallowsMeasure n α₀ β₀ 1) -
        Real.log (mallowsPartition n (θ 0) (θ 1) 1) :=
  rfl

/-- For any central ranking $\sigma_0 \in S_n$, `mallowsPopLogLik` equals the population
expectation
$\mathbb{E}_{\alpha_0, \beta_0, \sigma_0}[\log \mathbb{P}_{\alpha, \beta, \sigma_0}(\Pi)]$. -/
theorem mallowsPopLogLik_eq_integral_log_pmf (n : ℕ) (α₀ β₀ : ℝ) (σ₀ : Equiv.Perm (Fin n))
    (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsPopLogLik n α₀ β₀ θ =
      ∫ π, Real.log ((mallowsPMF n (θ 0) (θ 1) σ₀ π).toReal) ∂mallowsMeasure n α₀ β₀ σ₀ := by
  have hlog : ∀ π : Equiv.Perm (Fin n),
      Real.log ((mallowsPMF n (θ 0) (θ 1) σ₀ π).toReal) =
        -θ 1 * mallowsDist (θ 0) π σ₀ - Real.log (mallowsPartition n (θ 0) (θ 1) σ₀) := by
    intro π
    rw [mallowsPMF_apply_toReal, Real.log_div (mallowsWeight_pos _ _ _ _).ne'
      (mallowsPartition_ne_zero _ _ _ _), mallowsWeight_def, Real.log_exp]
  simp_rw [hlog]
  rw [integral_sub (Integrable.of_finite) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_mallowsDist_eq_one,
    mallowsPartition_eq_one, mallowsPopLogLik_def]

/-- Auxiliary expectation map
$\boldsymbol{f}_\alpha(\theta) =
(\mathbb{E}_{\theta_0, \theta_1, 1}[d_\alpha(\Pi, 1)],
\mathbb{E}_{\theta_0, \theta_1, 1}[\dot{d}_\alpha(\Pi, 1)])$ for fixed exponent $\alpha$. -/
noncomputable def mallowsAuxMap (n : ℕ) (α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mallowsParam
    (∫ π, mallowsDist α π 1 ∂mallowsMeasure n (θ 0) (θ 1) 1)
    (∫ π, mallowsDerivDist α π 1 ∂mallowsMeasure n (θ 0) (θ 1) 1)

/-- Definitional unfolding of `mallowsAuxMap`. -/
theorem mallowsAuxMap_def (n : ℕ) (α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsAuxMap n α θ =
      mallowsParam
        (∫ π, mallowsDist α π 1 ∂mallowsMeasure n (θ 0) (θ 1) 1)
        (∫ π, mallowsDerivDist α π 1 ∂mallowsMeasure n (θ 0) (θ 1) 1) :=
  rfl

@[simp, grind =]
theorem mallowsAuxMap_zero (n : ℕ) (α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsAuxMap n α θ 0 = ∫ π, mallowsDist α π 1 ∂mallowsMeasure n (θ 0) (θ 1) 1 :=
  rfl

@[simp, grind =]
theorem mallowsAuxMap_one (n : ℕ) (α : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsAuxMap n α θ 1 = ∫ π, mallowsDerivDist α π 1 ∂mallowsMeasure n (θ 0) (θ 1) 1 :=
  rfl

/-- Empirical score map $\Psi_m(\theta; \sigma) =
\bigl(-\frac{1}{m} \sum_{k=0}^{m-1} d_\alpha(\pi_k, \sigma) +
\mathbb{E}_{\alpha, \beta, \sigma}[d_\alpha(\Pi, \sigma)],\;
-\frac{1}{m} \sum_{k=0}^{m-1} \dot{d}_\alpha(\pi_k, \sigma) +
\mathbb{E}_{\alpha, \beta, \sigma}[\dot{d}_\alpha(\Pi, \sigma)]\bigr)$. -/
noncomputable def mallowsEmpiricalScore (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mallowsParam
    (-((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k) σ) +
      ∫ π, mallowsDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ)
    (-((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (πs k) σ) +
      ∫ π, mallowsDerivDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ)

/-- Definitional unfolding of `mallowsEmpiricalScore`. -/
theorem mallowsEmpiricalScore_def (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalScore n m πs σ θ =
      mallowsParam
        (-((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k) σ) +
          ∫ π, mallowsDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ)
        (-((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (πs k) σ) +
          ∫ π, mallowsDerivDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ) :=
  rfl

@[simp, grind =]
theorem mallowsEmpiricalScore_zero (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalScore n m πs σ θ 0 =
      -((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (θ 0) (πs k) σ) +
        ∫ π, mallowsDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ :=
  rfl

@[simp, grind =]
theorem mallowsEmpiricalScore_one (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsEmpiricalScore n m πs σ θ 1 =
      -((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (πs k) σ) +
        ∫ π, mallowsDerivDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ :=
  rfl

/-- Population score map $\Psi(\theta) = \boldsymbol{f}_{\theta_0}(\theta) -
\boldsymbol{f}_{\theta_0}(\theta_0)$. -/
noncomputable def mallowsPopScore (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  mallowsAuxMap n (θ 0) θ - mallowsAuxMap n (θ 0) (mallowsParam α₀ β₀)

/-- Definitional unfolding of `mallowsPopScore`. -/
theorem mallowsPopScore_def (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsPopScore n α₀ β₀ θ =
      mallowsAuxMap n (θ 0) θ - mallowsAuxMap n (θ 0) (mallowsParam α₀ β₀) :=
  rfl

@[simp, grind =]
theorem mallowsPopScore_self (n : ℕ) (α₀ β₀ : ℝ) :
    mallowsPopScore n α₀ β₀ (mallowsParam α₀ β₀) = 0 := by
  simp [mallowsPopScore_def]

@[simp]
theorem mallowsPopScore_zero (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsPopScore n α₀ β₀ θ 0 =
      (∫ π, mallowsDist (θ 0) π 1 ∂mallowsMeasure n (θ 0) (θ 1) 1) -
        ∫ π, mallowsDist (θ 0) π 1 ∂mallowsMeasure n α₀ β₀ 1 :=
  rfl

@[simp]
theorem mallowsPopScore_one (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsPopScore n α₀ β₀ θ 1 =
      (∫ π, mallowsDerivDist (θ 0) π 1 ∂mallowsMeasure n (θ 0) (θ 1) 1) -
        ∫ π, mallowsDerivDist (θ 0) π 1 ∂mallowsMeasure n α₀ β₀ 1 :=
  rfl

/-- Zeros of `mallowsPopScore` correspond exactly to fixed-exponent moment matching
`mallowsAuxMap n (θ 0) θ = mallowsAuxMap n (θ 0) (mallowsParam α₀ β₀)`. -/
theorem mallowsPopScore_eq_zero_iff (n : ℕ) (α₀ β₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    mallowsPopScore n α₀ β₀ θ = 0 ↔
      mallowsAuxMap n (θ 0) θ = mallowsAuxMap n (θ 0) (mallowsParam α₀ β₀) :=
  sub_eq_zero

/-- Strict Fréchet derivative of `x ↦ f (x 0)` at `θ` from a strict scalar derivative at `θ 0`. -/
theorem hasStrictFDerivAt_comp_mallowsProj_zero {f : ℝ → ℝ} {f' : ℝ}
    {θ : EuclideanSpace ℝ (Fin 2)} (hf : HasStrictDerivAt f f' (θ 0)) :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (x 0))
      (f' • mallowsProj 0) θ := by
  have hcomp := hf.comp_hasStrictFDerivAt θ (mallowsProj 0).hasStrictFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp

/-- Strict Fréchet derivative of `x ↦ mallowsWeight (x 0) (x 1) π σ` at any `θ` with `0 < θ 0`. -/
theorem hasStrictFDerivAt_mallowsWeight_param {n : ℕ} {θ : EuclideanSpace ℝ (Fin 2)}
    (hα : 0 < θ 0) (π σ : Equiv.Perm (Fin n)) :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ mallowsWeight (x 0) (x 1) π σ)
      ((-θ 1 * mallowsDerivDist (θ 0) π σ * mallowsWeight (θ 0) (θ 1) π σ) • mallowsProj 0 +
      (-mallowsDist (θ 0) π σ * mallowsWeight (θ 0) (θ 1) π σ) • mallowsProj 1) θ := by
  have hd := hasStrictFDerivAt_comp_mallowsProj_zero (hasStrictDerivAt_mallowsDist hα π σ)
  have hprod := ((-mallowsProj 1).hasStrictFDerivAt).mul hd
  have hexp : HasStrictFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ mallowsWeight (x 0) (x 1) π σ) _ θ := hprod.exp
  refine hexp.congr_fderiv ?_
  ext v
  simp only [mallowsWeight_def, mallowsProj_apply, Pi.mul_apply, add_apply, smul_apply,
    neg_apply, smul_eq_mul]
  ring_nf

/-- Strict Fréchet derivative of the log-partition function
$\theta \mapsto \log Z_n(\theta_0, \theta_1, \sigma)$ at any $\theta$ with $0 < \theta_0$. -/
theorem hasStrictFDerivAt_log_mallowsPartition (n : ℕ) {θ : EuclideanSpace ℝ (Fin 2)}
    (hα : 0 < θ 0) (σ : Equiv.Perm (Fin n)) :
    HasStrictFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (mallowsPartition n (x 0) (x 1) σ))
      ((-θ 1 * ∫ π, mallowsDerivDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ) • mallowsProj 0 +
      (-∫ π, mallowsDist (θ 0) π σ ∂mallowsMeasure n (θ 0) (θ 1) σ) • mallowsProj 1) θ := by
  have hpart := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun π _ ↦ hasStrictFDerivAt_mallowsWeight_param hα π σ
  have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.log (mallowsPartition n (x 0) (x 1) σ)) =
      fun x ↦ Real.log (∑ π : Equiv.Perm (Fin n), mallowsWeight (x 0) (x 1) π σ) :=
    funext fun x ↦ congrArg Real.log (mallowsPartition_def n (x 0) (x 1) σ)
  rw [hfn]
  refine (hpart.log (mallowsPartition_ne_zero n (θ 0) (θ 1) σ)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, mallowsProj_apply, smul_eq_mul,
    integral_mallowsMeasure, ← mallowsPartition_def n (θ 0) (θ 1) σ, div_eq_inv_mul,
    neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun π _ ↦ by ring

/-- **Empirical log-likelihood gradient bridge**: at every $\theta$ with $\theta_0 > 0$, the
Fréchet derivative of `mallowsEmpiricalLogLik n m πs σ` is
$(\theta_1 \Psi_m(\theta; \sigma)_1) \, \mathrm{d}\alpha +
\Psi_m(\theta; \sigma)_0 \, \mathrm{d}\beta$. -/
theorem hasStrictFDerivAt_mallowsEmpiricalLogLik (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) {θ : EuclideanSpace ℝ (Fin 2)} (hα : 0 < θ 0) :
    HasStrictFDerivAt (mallowsEmpiricalLogLik n m πs σ)
      ((θ 1 * mallowsEmpiricalScore n m πs σ θ 1) • mallowsProj 0 +
      (mallowsEmpiricalScore n m πs σ θ 0) • mallowsProj 1) θ := by
  have hsum := HasStrictFDerivAt.fun_sum (u := Finset.range m) fun k _ ↦
    hasStrictFDerivAt_comp_mallowsProj_zero (hasStrictDerivAt_mallowsDist hα (πs k) σ)
  have havg : HasStrictFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDist (x 0) (πs k) σ)
      (((m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mallowsDerivDist (θ 0) (πs k) σ) • mallowsProj 0) θ := by
    refine (hsum.const_mul (m : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hterm1 := ((-mallowsProj 1).hasStrictFDerivAt).mul havg
  have hsub : HasStrictFDerivAt (mallowsEmpiricalLogLik n m πs σ) _ θ :=
    hterm1.sub (hasStrictFDerivAt_log_mallowsPartition n hα σ)
  refine hsub.congr_fderiv ?_
  ext v
  simp only [mallowsEmpiricalScore_zero, mallowsEmpiricalScore_one, mallowsProj_apply,
    add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]
  ring

/-- **Population log-likelihood gradient bridge**: at every $\theta$ with $\theta_0 > 0$, the
Fréchet derivative of `mallowsPopLogLik n α₀ β₀` is
$(\theta_1 \Psi(\theta)_1) \, \mathrm{d}\alpha + \Psi(\theta)_0 \, \mathrm{d}\beta$. -/
theorem hasStrictFDerivAt_mallowsPopLogLik (n : ℕ) (α₀ β₀ : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hα : 0 < θ 0) :
    HasStrictFDerivAt (mallowsPopLogLik n α₀ β₀)
      ((θ 1 * mallowsPopScore n α₀ β₀ θ 1) • mallowsProj 0 +
      (mallowsPopScore n α₀ β₀ θ 0) • mallowsProj 1) θ := by
  have hsum := HasStrictFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun π _ ↦ (hasStrictFDerivAt_comp_mallowsProj_zero
      (hasStrictDerivAt_mallowsDist hα π 1)).const_mul
        (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1)
  have hexp : HasStrictFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ π, mallowsDist (x 0) π 1 ∂mallowsMeasure n α₀ β₀ 1)
      ((∫ π, mallowsDerivDist (θ 0) π 1 ∂mallowsMeasure n α₀ β₀ 1) • mallowsProj 0) θ := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ∫ π, mallowsDist (x 0) π 1 ∂mallowsMeasure n α₀ β₀ 1) =
        fun x ↦ ∑ π : Equiv.Perm (Fin n),
          (mallowsWeight α₀ β₀ π 1 / mallowsPartition n α₀ β₀ 1) * mallowsDist (x 0) π 1 := by
      ext x
      exact integral_mallowsMeasure n α₀ β₀ 1 (fun π ↦ mallowsDist (x 0) π 1)
    rw [hfn]
    refine hsum.congr_fderiv ?_
    ext v
    simp [integral_mallowsMeasure, Finset.sum_mul, mul_assoc]
  have hterm1 := ((-mallowsProj 1).hasStrictFDerivAt).mul hexp
  have hsub : HasStrictFDerivAt (mallowsPopLogLik n α₀ β₀) _ θ :=
    hterm1.sub (hasStrictFDerivAt_log_mallowsPartition n hα 1)
  refine hsub.congr_fderiv ?_
  ext v
  simp only [mallowsPopScore_zero, mallowsPopScore_one, mallowsProj_apply,
    add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul]
  ring

private lemma linear_combo_mallowsProj_eq_zero_iff {a b : ℝ} :
    a • mallowsProj 0 + b • mallowsProj 1 = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  · have h0 := ContinuousLinearMap.ext_iff.mp h (mallowsParam 1 0)
    simpa using h0
  · have h1 := ContinuousLinearMap.ext_iff.mp h (mallowsParam 0 1)
    simpa using h1

/-- On the open positive quadrant $\theta \in (0, \infty)^2$, critical points of
`mallowsEmpiricalLogLik` coincide with zeros of `mallowsEmpiricalScore`. -/
theorem fderiv_mallowsEmpiricalLogLik_eq_zero_iff (n m : ℕ) (πs : ℕ → Equiv.Perm (Fin n))
    (σ : Equiv.Perm (Fin n)) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ mallowsParamSpace) :
    fderiv ℝ (mallowsEmpiricalLogLik n m πs σ) θ = 0 ↔
      mallowsEmpiricalScore n m πs σ θ = 0 := by
  rw [(hasStrictFDerivAt_mallowsEmpiricalLogLik n m πs σ hθ.1).hasFDerivAt.fderiv,
    linear_combo_mallowsProj_eq_zero_iff, mul_eq_zero]
  refine ⟨fun ⟨h1, h0⟩ ↦ ?_, fun hs ↦ ⟨Or.inr ?_, ?_⟩⟩
  · ext i
    fin_cases i
    · exact h0
    · exact h1.resolve_left hθ.2.ne'
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs

/-- On the open positive quadrant $\theta \in (0, \infty)^2$, critical points of
`mallowsPopLogLik` coincide with zeros of `mallowsPopScore`. -/
theorem fderiv_mallowsPopLogLik_eq_zero_iff (n : ℕ) (α₀ β₀ : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ mallowsParamSpace) :
    fderiv ℝ (mallowsPopLogLik n α₀ β₀) θ = 0 ↔
      mallowsPopScore n α₀ β₀ θ = 0 := by
  rw [(hasStrictFDerivAt_mallowsPopLogLik n α₀ β₀ hθ.1).hasFDerivAt.fderiv,
    linear_combo_mallowsProj_eq_zero_iff, mul_eq_zero]
  refine ⟨fun ⟨h1, h0⟩ ↦ ?_, fun hs ↦ ⟨Or.inr ?_, ?_⟩⟩
  · ext i
    fin_cases i
    · exact h0
    · exact h1.resolve_left hθ.2.ne'
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs

end Papers.arxiv_2507_08108

end
