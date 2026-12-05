module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Godrèche, Jean-Marc Luck, "The first
   positive position of a lattice random walk", arXiv:2510.17329 (v1),
   https://arxiv.org/abs/2510.17329, DOI: https://doi.org/10.1088/1742-5468/ae2ed2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.MarkovChain.RandomWalk
public import TauCeti.Probability.Process.MarkovChain
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Core Definitions for Symmetric Finite-Range Lattice Random Walks

Defines the standing step-distribution assumptions, canonical discrete probability mass functions,
path-space Markov chain laws on `ℕ → ℤ` and `ℕ → ℕ`, Laurent and polynomial generating functions,
open-unit-disk root factorizations, enhancement factor, extrapolation length, elementary symmetric
polynomials of the roots, factorial cumulants, homogeneous Wiener--Hopf solutions, survival
probabilities, first positive position observables, maximum multiplicity observables, integer
renewal observables, and concrete step-distribution families.

## Main declarations

* `Papers.«arxiv-2510.17329».IsSymmFiniteRangeStepDist`: symmetric finite-range step-distribution
  assumptions on `ℤ → ℝ`.
* `Papers.«arxiv-2510.17329».walkLaw`: path-space Markov chain measure on `ℕ → ℤ` starting at `0`.
* `Papers.«arxiv-2510.17329».RootFactorization`: factorization of the cleared characteristic
  polynomial over its `K - 1` parameters in the punctured open unit disk.
* `Papers.«arxiv-2510.17329».enhancementFactor`, `Papers.«arxiv-2510.17329».extrapolationLength`:
  enhancement factor and extrapolation length of the walk.
* `Papers.«arxiv-2510.17329».IsHomWienerHopfSol`, `Papers.«arxiv-2510.17329».homWienerHopfSeq`:
  intrinsic homogeneous Wiener--Hopf solution predicate and denominator-recurrence sequence.
* `Papers.«arxiv-2510.17329».survivalProbStep`, `Papers.«arxiv-2510.17329».survivalGreen`:
  step-indexed survival probabilities and their temporal Green sum.
* `Papers.«arxiv-2510.17329».firstPosJointProb`, `Papers.«arxiv-2510.17329».firstPosProb`,
  `Papers.«arxiv-2510.17329».firstPosMoment`, `Papers.«arxiv-2510.17329».reducedVariance`:
  joint and marginal distributions, moments, and reduced variance of the first positive position.
* `Papers.«arxiv-2510.17329».renewalLaw`, `Papers.«arxiv-2510.17329».renewalCount`,
  `Papers.«arxiv-2510.17329».backwardLength`, `Papers.«arxiv-2510.17329».forwardLength`:
  canonical path-space measure and observables for integer renewal processes.
* `Papers.«arxiv-2510.17329».simpleStepDist`, `Papers.«arxiv-2510.17329».rangeTwoStepDist`,
  `Papers.«arxiv-2510.17329».uniformStepDist`, `Papers.«arxiv-2510.17329».omegaCont`,
  `Papers.«arxiv-2510.17329».ellCont`: explicit step laws and continuous uniform scaling constants.

## Source correspondence

* `paper.tex` (`arXiv:2510.17329v1`):
  Section `\ref{intro}` (`\ref{xdef}`, `\ref{rhodef}`), Section `\ref{key}` (`\ref{hatrho}`--
  `\ref{zbres}`), Section `\ref{first}` (`\ref{keq1}`, `\ref{keq2}`), Section `\ref{uniform}`
  (`\ref{rhouni}`--`\ref{momasy}`), Section `\ref{disc}`, Appendix `\ref{appa}`, and
  Appendix `\ref{appb}`.
-/

namespace Papers.arxiv_2510_17329

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

public section

/-- Standing assumptions on an even integer step distribution `ρ : ℤ → ℝ` of exact finite range
`K ≥ 1` with unit steps allowed (`ρ 1 > 0`) and nonzero maximal-range probability (`ρ K > 0`). -/
structure IsSymmFiniteRangeStepDist (K : ℕ) (ρ : ℤ → ℝ) : Prop where
  /-- The maximal step range is at least `1`. -/
  one_le_range : 1 ≤ K
  /-- Every step probability is nonnegative. -/
  nonneg : ∀ k : ℤ, 0 ≤ ρ k
  /-- Step probabilities vanish strictly outside `[-K, K]`. -/
  support_subset : ∀ k : ℤ, (K : ℤ) < |k| → ρ k = 0
  /-- Step probabilities over `[-K, K]` sum to `1`. -/
  sum_eq_one : ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k = 1
  /-- The step distribution is symmetric (`ρ (-k) = ρ k`). -/
  symm : ∀ k : ℤ, ρ (-k) = ρ k
  /-- Unit steps occur with strictly positive probability. -/
  pos_one : 0 < ρ 1
  /-- Maximal-range steps of size `K` occur with strictly positive probability. -/
  pos_range : 0 < ρ K

/-- Positivity of the range `K` under `IsSymmFiniteRangeStepDist`. -/
theorem IsSymmFiniteRangeStepDist.range_pos {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : 0 < K :=
  Nat.succ_le_iff.mp hρ.one_le_range

/-- Upper bound `ρ k ≤ 1` for every integer step `k`. -/
theorem IsSymmFiniteRangeStepDist.le_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℤ) : ρ k ≤ 1 := by
  by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) K
  · calc
      ρ k ≤ ∑ j ∈ Finset.Icc (-(K : ℤ)) K, ρ j :=
        Finset.single_le_sum (fun j _ ↦ hρ.nonneg j) hk
      _ = 1 := hρ.sum_eq_one
  · rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    have habs : (K : ℤ) < |k| := by
      rcases hk with hlt | hgt
      · exact lt_abs.mpr (Or.inr (by omega))
      · exact lt_abs.mpr (Or.inl hgt)
    rw [hρ.support_subset k habs]
    exact zero_le_one

/-- Summability of a finite-range step distribution over `ℤ`. -/
theorem IsSymmFiniteRangeStepDist.summable {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : Summable ρ := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) K) fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  apply hρ.support_subset
  rcases hk with hlt | hgt
  · exact lt_abs.mpr (Or.inr (by omega))
  · exact lt_abs.mpr (Or.inl hgt)

/-- Total sum `∑' k : ℤ, ρ k = 1` of a finite-range step distribution. -/
theorem IsSymmFiniteRangeStepDist.tsum_eq_one {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : (∑' k : ℤ, ρ k) = 1 := by
  rw [tsum_eq_sum (s := Finset.Icc (-(K : ℤ)) K)]
  · exact hρ.sum_eq_one
  · intro k hk
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    apply hρ.support_subset
    rcases hk with hlt | hgt
    · exact lt_abs.mpr (Or.inr (by omega))
    · exact lt_abs.mpr (Or.inl hgt)

/-- Lazy dilution of a step distribution `ρ` by an extra holding weight `p₀` at `0`. -/
def diluteStepDist (p₀ : ℝ) (ρ : ℤ → ℝ) (k : ℤ) : ℝ :=
  if k = 0 then p₀ + (1 - p₀) * ρ 0 else (1 - p₀) * ρ k

theorem diluteStepDist_def (p₀ : ℝ) (ρ : ℤ → ℝ) (k : ℤ) :
    diluteStepDist p₀ ρ k =
      if k = 0 then p₀ + (1 - p₀) * ρ 0 else (1 - p₀) * ρ k := by rfl

@[simp]
theorem diluteStepDist_zero (p₀ : ℝ) (ρ : ℤ → ℝ) :
    diluteStepDist p₀ ρ 0 = p₀ + (1 - p₀) * ρ 0 := by
  simp [diluteStepDist]

@[simp]
theorem diluteStepDist_of_ne_zero (p₀ : ℝ) (ρ : ℤ → ℝ) {k : ℤ} (hk : k ≠ 0) :
    diluteStepDist p₀ ρ k = (1 - p₀) * ρ k := by
  simp [diluteStepDist, hk]

/-- The step distribution packaged as a canonical `PMF ℤ`. -/
noncomputable def stepPMF {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : PMF ℤ :=
  ⟨fun k ↦ ENNReal.ofReal (ρ k), by
    have hsub : Function.support (fun k : ℤ ↦ ENNReal.ofReal (ρ k)) ⊆
        (Finset.Icc (-(K : ℤ)) K : Set ℤ) := by
      intro k hk
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hk
      rw [Finset.mem_coe, Finset.mem_Icc]
      by_contra hnot
      rw [not_and_or, not_le, not_le] at hnot
      have habs : (K : ℤ) < |k| := by
        rcases hnot with hlt | hgt
        · exact lt_abs.mpr (Or.inr (by omega))
        · exact lt_abs.mpr (Or.inl hgt)
      linarith [hρ.support_subset k habs]
    rw [← hasSum_subtype_iff_of_support_subset hsub]
    have heq : (∑ k : Finset.Icc (-(K : ℤ)) K, ENNReal.ofReal (ρ k)) = 1 := by
      rw [Finset.sum_coe_sort (Finset.Icc (-(K : ℤ)) K) (fun k ↦ ENNReal.ofReal (ρ k)),
        ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hρ.nonneg k), hρ.sum_eq_one, ENNReal.ofReal_one]
    rw [← heq]
    exact hasSum_fintype _⟩

@[simp]
theorem stepPMF_apply {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℤ) :
    stepPMF hρ k = ENNReal.ofReal (ρ k) := by rfl

/-- Canonical path-space probability measure on `ℕ → ℤ` for the lattice random walk launched from
the origin with independent step distribution `stepPMF hρ`. -/
noncomputable def walkLaw {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : Measure (ℕ → ℤ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ)) (stepPMF hρ).toMeasure.additiveWalk

theorem walkLaw_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    walkLaw hρ =
      TauCeti.Probability.markovChainLaw (Measure.dirac (0 : ℤ))
        (stepPMF hρ).toMeasure.additiveWalk := by rfl

/-- The path-space random walk law `walkLaw hρ` is a probability measure. -/
instance instIsProbabilityMeasureWalkLaw {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : IsProbabilityMeasure (walkLaw hρ) := by
  rw [walkLaw_def]
  infer_instance

/-- Generating Laurent polynomial `∑_{k=-K}^K ρ_k T^k` in `ℝ[T; T⁻¹]`. -/
noncomputable def stepLaurentPoly (K : ℕ) (ρ : ℤ → ℝ) : LaurentPolynomial ℝ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) K, LaurentPolynomial.C (ρ k) * LaurentPolynomial.T k

theorem stepLaurentPoly_def (K : ℕ) (ρ : ℤ → ℝ) :
    stepLaurentPoly K ρ =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, LaurentPolynomial.C (ρ k) * LaurentPolynomial.T k := by rfl

/-- Complex step generating function `ẑρ(z) = ∑_{k=-K}^K ρ_k z^k`. -/
noncomputable def stepGenFun (K : ℕ) (ρ : ℤ → ℝ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (ρ k : ℂ) * z ^ k

theorem stepGenFun_def (K : ℕ) (ρ : ℤ → ℝ) (z : ℂ) :
    stepGenFun K ρ z = ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (ρ k : ℂ) * z ^ k := by rfl

/-- Characteristic Laurent function `ϕ(z) = 1 - ẑρ(z)`. -/
noncomputable def charLaurent (K : ℕ) (ρ : ℤ → ℝ) (z : ℂ) : ℂ :=
  1 - stepGenFun K ρ z

theorem charLaurent_def (K : ℕ) (ρ : ℤ → ℝ) (z : ℂ) :
    charLaurent K ρ z = 1 - stepGenFun K ρ z := by rfl

/-- Real Fourier transform `ρ̃(α) = ∑_{k=-K}^K ρ_k cos(k α)` of the step distribution. -/
noncomputable def stepFourier (K : ℕ) (ρ : ℤ → ℝ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.cos ((k : ℝ) * α)

theorem stepFourier_def (K : ℕ) (ρ : ℤ → ℝ) (α : ℝ) :
    stepFourier K ρ α =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, ρ k * Real.cos ((k : ℝ) * α) := by rfl

/-- Diffusion coefficient `D = (1 / 2) ∑_{k=-K}^K k^2 ρ_k` of the walk. -/
noncomputable def diffusionCoeff (K : ℕ) (ρ : ℤ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) ^ 2 * ρ k

theorem diffusionCoeff_def (K : ℕ) (ρ : ℤ → ℝ) :
    diffusionCoeff K ρ =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc (-(K : ℤ)) K, (k : ℝ) ^ 2 * ρ k := by rfl

/-- Cleared real characteristic polynomial `X^K ϕ(X)` of degree `2 K`. -/
noncomputable def charPoly (K : ℕ) (ρ : ℤ → ℝ) : Polynomial ℝ :=
  Polynomial.X ^ K -
    ∑ m ∈ Finset.range (2 * K + 1), Polynomial.C (ρ ((m : ℤ) - K)) * Polynomial.X ^ m

theorem charPoly_def (K : ℕ) (ρ : ℤ → ℝ) :
    charPoly K ρ = Polynomial.X ^ K -
      ∑ m ∈ Finset.range (2 * K + 1), Polynomial.C (ρ ((m : ℤ) - K)) * Polynomial.X ^ m := by rfl

/-- Factorization of `X^K ϕ(X)` over `K - 1` complex parameters `z_1, ..., z_{K-1}` in the
punctured open unit disk, representing `-ρ_K (X - 1)^2 ∏_a (X + z_a)(X + z_a⁻¹)`. -/
structure RootFactorization (K : ℕ) (ρ : ℤ → ℝ) where
  /-- The `K - 1` negated interior zeros of `ϕ`. -/
  roots : Fin (K - 1) → ℂ
  /-- Every parameter `z_a` is nonzero (`0 < ‖z_a‖`). -/
  norm_pos : ∀ a : Fin (K - 1), 0 < ‖roots a‖
  /-- Every parameter `z_a` lies strictly inside the unit circle (`‖z_a‖ < 1`). -/
  norm_lt_one : ∀ a : Fin (K - 1), ‖roots a‖ < 1
  /-- Polynomial factorization of `charPoly K ρ` over `ℂ`. -/
  poly_eq : (charPoly K ρ).map (algebraMap ℝ ℂ) =
    Polynomial.C (-ρ K : ℂ) * (Polynomial.X - 1) ^ 2 *
      ∏ a : Fin (K - 1),
        ((Polynomial.X + Polynomial.C (roots a)) * (Polynomial.X + Polynomial.C (roots a)⁻¹))

/-- Each root parameter `z_a` is nonzero. -/
theorem RootFactorization.ne_zero {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) (a : Fin (K - 1)) : rf.roots a ≠ 0 :=
  norm_ne_zero_iff.mp (ne_of_gt (rf.norm_pos a))

/-- Each shifted root parameter `1 + z_a` is nonzero since `‖z_a‖ < 1`. -/
theorem RootFactorization.one_add_ne_zero {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) (a : Fin (K - 1)) : 1 + rf.roots a ≠ 0 := by
  intro h
  have h1 : rf.roots a = -1 := eq_neg_of_add_eq_zero_right h
  have hnorm : ‖rf.roots a‖ = 1 := by simp [h1]
  linarith [rf.norm_lt_one a]

/-- Enhancement factor `exp((1 / 2) ∑_{n ≥ 1} (1 / n) ℙ(x_n = 0))` of the walk. -/
noncomputable def enhancementFactor {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : ℝ :=
  Real.exp ((1 / 2 : ℝ) *
    ∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ)) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0})

theorem enhancementFactor_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    enhancementFactor hρ = Real.exp ((1 / 2 : ℝ) *
      ∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ)) * (walkLaw hρ).real {ω : ℕ → ℤ | ω (n + 1) = 0}) := by rfl

/-- Root-product expression `√((1 / ρ_K) Re(∏_a z_a))` for the enhancement factor. -/
noncomputable def rootEnhancement {K : ℕ} (ρ : ℤ → ℝ) (rf : RootFactorization K ρ) : ℝ :=
  Real.sqrt ((1 / ρ K) * (∏ a : Fin (K - 1), rf.roots a).re)

theorem rootEnhancement_def {K : ℕ} (ρ : ℤ → ℝ) (rf : RootFactorization K ρ) :
    rootEnhancement ρ rf = Real.sqrt ((1 / ρ K) * (∏ a : Fin (K - 1), rf.roots a).re) := by rfl

/-- Extrapolation length `ℓ = 1 + ∑_a Re(z_a / (1 + z_a))`. -/
noncomputable def extrapolationLength {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) : ℝ :=
  1 + ∑ a : Fin (K - 1), (rf.roots a / (1 + rf.roots a)).re

theorem extrapolationLength_def {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) :
    extrapolationLength rf = 1 + ∑ a : Fin (K - 1), (rf.roots a / (1 + rf.roots a)).re := by rfl

/-- Elementary symmetric polynomials `S_k` of the parameters `z_1, ..., z_{K-1}`. -/
noncomputable def elemSymmZero {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) (k : ℕ) : ℝ :=
  ((Finset.univ.powersetCard k).sum fun s : Finset (Fin (K - 1)) ↦ ∏ a ∈ s, rf.roots a).re

theorem elemSymmZero_def {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) (k : ℕ) :
    elemSymmZero rf k =
      ((Finset.univ.powersetCard k).sum fun s : Finset (Fin (K - 1)) ↦
        ∏ a ∈ s, rf.roots a).re := by rfl

@[simp]
theorem elemSymmZero_zero {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) :
    elemSymmZero rf 0 = 1 := by
  simp [elemSymmZero_def]

/-- Vanishing `S_k = 0` for `k ≥ K`. -/
theorem elemSymmZero_of_range_le {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ)
    (hK : 1 ≤ K) {k : ℕ} (hk : K ≤ k) : elemSymmZero rf k = 0 := by
  have hlt : (Finset.univ : Finset (Fin (K - 1))).card < k := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  simp [elemSymmZero_def, Finset.powersetCard_eq_empty.mpr hlt]

/-- Factorial cumulant sequence `c_m = (-1)^{m-1} (m - 1)! ∑_a Re((z_a / (1 + z_a))^m)` for
`m ≥ 1` (and `0` at `m = 0`). -/
noncomputable def factorialCumulant {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) *
    ∑ a : Fin (K - 1), ((rf.roots a / (1 + rf.roots a)) ^ m).re

theorem factorialCumulant_def {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) (m : ℕ) :
    factorialCumulant rf m =
      if m = 0 then 0
      else (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) *
        ∑ a : Fin (K - 1), ((rf.roots a / (1 + rf.roots a)) ^ m).re := by rfl

@[simp]
theorem factorialCumulant_zero {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) :
    factorialCumulant rf 0 = 0 := by
  simp [factorialCumulant_def]

theorem factorialCumulant_of_pos {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) {m : ℕ} (hm : 0 < m) :
    factorialCumulant rf m = (-1 : ℝ) ^ (m - 1) * ((m - 1).factorial : ℝ) *
      ∑ a : Fin (K - 1), ((rf.roots a / (1 + rf.roots a)) ^ m).re := by
  simp [factorialCumulant_def, Nat.ne_of_gt hm]

/-- Intrinsic specification of a solution `G : ℕ → ℝ` to the homogeneous Wiener--Hopf equation
`G_k = ∑_{j ≥ 0} ρ_{k - j} G_j` normalized by `G_0 = 1` with generating series convergent on the
open unit disk. -/
structure IsHomWienerHopfSol (ρ : ℤ → ℝ) (G : ℕ → ℝ) : Prop where
  /-- Boundary normalization `G_0 = 1`. -/
  zero_eq_one : G 0 = 1
  /-- Homogeneous half-line convolution identity `G_k = ∑_{j ≥ 0} ρ_{k - j} G_j`. -/
  wienerHopf_eq : ∀ k : ℕ, G k = ∑' j : ℕ, ρ ((k : ℤ) - (j : ℤ)) * G j
  /-- Absolute convergence of `∑_{k ≥ 0} G_k z^k` on the open unit disk `‖z‖ < 1`. -/
  summable_disk : ∀ z : ℂ, ‖z‖ < 1 → Summable (fun k : ℕ ↦ (G k : ℂ) * z ^ k)

/-- Generating series `Ĝ(z) = ∑_{k ≥ 0} G_k z^k` of a sequence `G : ℕ → ℝ`. -/
noncomputable def homWienerHopfGenFun (G : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (G k : ℂ) * z ^ k

theorem homWienerHopfGenFun_def (G : ℕ → ℝ) (z : ℂ) :
    homWienerHopfGenFun G z = ∑' k : ℕ, (G k : ℂ) * z ^ k := by rfl

/-- Coefficient `q_m` of `z^m` in `(1 - z)^2 ∏_a (1 + z z_a)`. -/
noncomputable def wienerHopfDenomCoeff {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) (m : ℕ) : ℝ :=
  elemSymmZero rf m
    - (if 1 ≤ m then 2 * elemSymmZero rf (m - 1) else 0)
    + (if 2 ≤ m then elemSymmZero rf (m - 2) else 0)

theorem wienerHopfDenomCoeff_def {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) (m : ℕ) :
    wienerHopfDenomCoeff rf m =
      elemSymmZero rf m
        - (if 1 ≤ m then 2 * elemSymmZero rf (m - 1) else 0)
        + (if 2 ≤ m then elemSymmZero rf (m - 2) else 0) := by rfl

@[simp]
theorem wienerHopfDenomCoeff_zero {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) :
    wienerHopfDenomCoeff rf 0 = 1 := by
  simp [wienerHopfDenomCoeff_def]

/-- Explicit sequence `G_k` generated recursively by the reciprocal of `(1 - z)^2 ∏_a (1 + z z_a)`
with `G_0 = 1`. -/
noncomputable def homWienerHopfSeq {K : ℕ} {ρ : ℤ → ℝ}
    (rf : RootFactorization K ρ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    -∑ m ∈ Finset.range (k + 1),
      wienerHopfDenomCoeff rf (m + 1) * homWienerHopfSeq rf (k - m)
termination_by k => k

@[simp]
theorem homWienerHopfSeq_zero {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) :
    homWienerHopfSeq rf 0 = 1 := by
  simp [homWienerHopfSeq]

theorem homWienerHopfSeq_succ {K : ℕ} {ρ : ℤ → ℝ} (rf : RootFactorization K ρ) (k : ℕ) :
    homWienerHopfSeq rf (k + 1) =
      -∑ m ∈ Finset.range (k + 1),
        wienerHopfDenomCoeff rf (m + 1) * homWienerHopfSeq rf (k - m) := by
  simp [homWienerHopfSeq]

/-- Step-indexed survival probability `g_{n, k} = ℙ(x_0 ≥ 0, ..., x_n ≥ 0, x_n = k)`. -/
noncomputable def survivalProbStep {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) : ℝ :=
  (walkLaw hρ).real {ω : ℕ → ℤ | (∀ i ≤ n, 0 ≤ ω i) ∧ ω n = (k : ℤ)}

theorem survivalProbStep_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    survivalProbStep hρ n k =
      (walkLaw hρ).real {ω : ℕ → ℤ | (∀ i ≤ n, 0 ≤ ω i) ∧ ω n = (k : ℤ)} := by rfl

/-- Temporal Green sum `g_k = ∑_{n ≥ 0} g_{n, k}` of survival probabilities. -/
noncomputable def survivalGreen {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, survivalProbStep hρ n k

theorem survivalGreen_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    survivalGreen hρ k = ∑' n : ℕ, survivalProbStep hρ n k := by rfl

/-- Generating series `ĝ(z) = ∑_{k ≥ 0} g_k z^k` of the temporal survival sums. -/
noncomputable def survivalGenFun {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (survivalGreen hρ k : ℂ) * z ^ k

theorem survivalGenFun_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (z : ℂ) :
    survivalGenFun hρ z = ∑' k : ℕ, (survivalGreen hρ k : ℂ) * z ^ k := by rfl

/-- Event that a lattice trajectory visits the positive half-line `(0, ∞)` at some time `n ≥ 1`. -/
def hitsPos (ω : ℕ → ℤ) : Prop :=
  ∃ n ≥ 1, 0 < ω n

theorem hitsPos_def (ω : ℕ → ℤ) : hitsPos ω ↔ ∃ n ≥ 1, 0 < ω n := by rfl

/-- First hitting time `N(ω) = inf {n ≥ 1 : ω n > 0}` of the positive half-line. -/
noncomputable def firstPosTime (ω : ℕ → ℤ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ 0 < ω n}

theorem firstPosTime_def (ω : ℕ → ℤ) :
    firstPosTime ω = sInf {n : ℕ | 1 ≤ n ∧ 0 < ω n} := by rfl

/-- First positive position `H(ω) = ω (N(ω))` along a lattice trajectory. -/
noncomputable def firstPosVal (ω : ℕ → ℤ) : ℤ :=
  ω (firstPosTime ω)

theorem firstPosVal_def (ω : ℕ → ℤ) :
    firstPosVal ω = ω (firstPosTime ω) := by rfl

/-- Joint probability `f_{n, k} = ℙ(x_0 ≤ 0, ..., x_{n-1} ≤ 0, x_n = k)` for `n ≥ 1, k ≥ 1`
(and `0` when `n = 0` or `k = 0`). -/
noncomputable def firstPosJointProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) : ℝ :=
  if n = 0 ∨ k = 0 then 0
  else (walkLaw hρ).real {ω : ℕ → ℤ | (∀ i < n, ω i ≤ 0) ∧ ω n = (k : ℤ)}

theorem firstPosJointProb_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n k : ℕ) :
    firstPosJointProb hρ n k =
      if n = 0 ∨ k = 0 then 0
      else (walkLaw hρ).real {ω : ℕ → ℤ | (∀ i < n, ω i ≤ 0) ∧ ω n = (k : ℤ)} := by rfl

@[simp]
theorem firstPosJointProb_zero_left {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    firstPosJointProb hρ 0 k = 0 := by
  simp [firstPosJointProb_def]

@[simp]
theorem firstPosJointProb_zero_right {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (n : ℕ) :
    firstPosJointProb hρ n 0 = 0 := by
  simp [firstPosJointProb_def]

/-- Marginal probability `f_k = ∑_{n ≥ 1} f_{n, k}` of the first positive position `H`. -/
noncomputable def firstPosProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) : ℝ :=
  ∑' n : ℕ, firstPosJointProb hρ (n + 1) k

theorem firstPosProb_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (k : ℕ) :
    firstPosProb hρ k = ∑' n : ℕ, firstPosJointProb hρ (n + 1) k := by rfl

@[simp]
theorem firstPosProb_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    firstPosProb hρ 0 = 0 := by
  simp [firstPosProb_def]

/-- Generating series `f̂(z) = ∑_{k ≥ 1} f_k z^k` of the first positive position `H`. -/
noncomputable def firstPosGenFun {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (firstPosProb hρ (k + 1) : ℂ) * z ^ (k + 1)

theorem firstPosGenFun_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (z : ℂ) :
    firstPosGenFun hρ z = ∑' k : ℕ, (firstPosProb hρ (k + 1) : ℂ) * z ^ (k + 1) := by rfl

/-- Moment `⟨H^m⟩ = ∑_{k=1}^K k^m f_k` of order `m` of the first positive position `H`. -/
noncomputable def firstPosMoment {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ m * firstPosProb hρ k

theorem firstPosMoment_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (m : ℕ) :
    firstPosMoment hρ m = ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ m * firstPosProb hρ k := by rfl

/-- Reduced variance `V = ⟨H^2⟩ / ⟨H⟩^2 - 1` of the first positive position `H`. -/
noncomputable def reducedVariance {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : ℝ :=
  firstPosMoment hρ 2 / (firstPosMoment hρ 1) ^ 2 - 1

theorem reducedVariance_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    reducedVariance hρ = firstPosMoment hρ 2 / (firstPosMoment hρ 1) ^ 2 - 1 := by rfl

/-- Probability `q` that the walk returns to the origin at some positive step while remaining
nonnegative at all intermediate times. -/
noncomputable def nonnegReturnProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) : ℝ :=
  (walkLaw hρ).real {ω : ℕ → ℤ | ∃ m ≥ 1, (∀ i ≤ m, 0 ≤ ω i) ∧ ω m = 0}

theorem nonnegReturnProb_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) :
    nonnegReturnProb hρ =
      (walkLaw hρ).real {ω : ℕ → ℤ | ∃ m ≥ 1, (∀ i ≤ m, 0 ≤ ω i) ∧ ω m = 0} := by rfl

/-- Running maximum `max_{0 ≤ i ≤ n} ω i` of a walk trajectory up to step `n`. -/
def walkMaxAt (n : ℕ) (ω : ℕ → ℤ) : ℤ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ ω

theorem walkMaxAt_def (n : ℕ) (ω : ℕ → ℤ) :
    walkMaxAt n ω =
      (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ ω := by rfl

/-- Multiplicity `ν_n(ω)` of the running maximum of `ω` over steps `0, ..., n`. -/
def maxMultiplicityAt (n : ℕ) (ω : ℕ → ℤ) : ℕ :=
  ((Finset.range (n + 1)).filter fun j ↦ ω j = walkMaxAt n ω).card

theorem maxMultiplicityAt_def (n : ℕ) (ω : ℕ → ℤ) :
    maxMultiplicityAt n ω =
      ((Finset.range (n + 1)).filter fun j ↦ ω j = walkMaxAt n ω).card := by rfl

/-- Shifted geometric law `(1 - q) q^{k - 1}` for `k ≥ 1` (and `0` at `k = 0`) governing the
asymptotic multiplicity of the maximum. -/
def maxMultiplicityLaw (q : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else (1 - q) * q ^ (k - 1)

theorem maxMultiplicityLaw_def (q : ℝ) (k : ℕ) :
    maxMultiplicityLaw q k = if k = 0 then 0 else (1 - q) * q ^ (k - 1) := by rfl

@[simp]
theorem maxMultiplicityLaw_zero (q : ℝ) : maxMultiplicityLaw q 0 = 0 := by rfl

/-- Canonical path-space probability measure on `ℕ → ℕ` for an integer renewal process `X_m`
launched from `X_0 = 0` with independent increment law `p : PMF ℕ`. -/
noncomputable def renewalLaw (p : PMF ℕ) : Measure (ℕ → ℕ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac 0) p.toMeasure.additiveWalk

theorem renewalLaw_def (p : PMF ℕ) :
    renewalLaw p =
      TauCeti.Probability.markovChainLaw (Measure.dirac 0) p.toMeasure.additiveWalk := by
  rfl

/-- The integer renewal law `renewalLaw p` is a probability measure. -/
instance instIsProbabilityMeasureRenewalLaw (p : PMF ℕ) :
    IsProbabilityMeasure (renewalLaw p) := by
  rw [renewalLaw_def]
  infer_instance

/-- Renewal event count `N_x = inf {n ∈ ℕ : x < X_{n+1}}` up to lattice position `x ≥ 0`. -/
noncomputable def renewalCount (X : ℕ → ℕ) (x : ℕ) : ℕ :=
  sInf {n : ℕ | x < X (n + 1)}

theorem renewalCount_def (X : ℕ → ℕ) (x : ℕ) :
    renewalCount X x = sInf {n : ℕ | x < X (n + 1)} := by rfl

/-- Backward renewal length `B_x = x - X_{N_x}` at position `x`. -/
noncomputable def backwardLength (X : ℕ → ℕ) (x : ℕ) : ℕ :=
  x - X (renewalCount X x)

theorem backwardLength_def (X : ℕ → ℕ) (x : ℕ) :
    backwardLength X x = x - X (renewalCount X x) := by rfl

/-- Forward (excess) renewal length `E_x = X_{N_x + 1} - x` at position `x`. -/
noncomputable def forwardLength (X : ℕ → ℕ) (x : ℕ) : ℕ :=
  X (renewalCount X x + 1) - x

theorem forwardLength_def (X : ℕ → ℕ) (x : ℕ) :
    forwardLength X x = X (renewalCount X x + 1) - x := by rfl

/-- Equilibrium backward length mass function `ℙ(B = k) = S_k / (ℰ √D)` for `0 ≤ k < K`
(and `0` for `k ≥ K`). -/
noncomputable def eqBackwardProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) : ℝ :=
  elemSymmZero rf k / (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ))

theorem eqBackwardProb_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    eqBackwardProb hρ rf k =
      elemSymmZero rf k / (enhancementFactor hρ * Real.sqrt (diffusionCoeff K ρ)) := by rfl

/-- Equilibrium forward length mass function `ℙ(E = k) = S_{k - 1} / (ℰ √D)` for `1 ≤ k ≤ K`
(and `0` at `k = 0` or `k > K`). -/
noncomputable def eqForwardProb {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else eqBackwardProb hρ rf (k - 1)

theorem eqForwardProb_def {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) (k : ℕ) :
    eqForwardProb hρ rf k = if k = 0 then 0 else eqBackwardProb hρ rf (k - 1) := by rfl

@[simp]
theorem eqForwardProb_zero {K : ℕ} {ρ : ℤ → ℝ}
    (hρ : IsSymmFiniteRangeStepDist K ρ) (rf : RootFactorization K ρ) :
    eqForwardProb hρ rf 0 = 0 := by rfl

/-- Lazy simple walk step distribution of range `K = 1` with `ρ_{±1} = p` and `ρ_0 = 1 - 2 p`. -/
def simpleStepDist (p : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 1 - 2 * p else if |k| = 1 then p else 0

theorem simpleStepDist_def (p : ℝ) (k : ℤ) :
    simpleStepDist p k = if k = 0 then 1 - 2 * p else if |k| = 1 then p else 0 := by rfl

/-- Symmetric range-`2` step distribution with `ρ_0 = 0`, `ρ_{±1} = (1 - a) / 2`, and
`ρ_{±2} = a / 2`. -/
noncomputable def rangeTwoStepDist (a : ℝ) (k : ℤ) : ℝ :=
  if |k| = 1 then (1 - a) / 2 else if |k| = 2 then a / 2 else 0

theorem rangeTwoStepDist_def (a : ℝ) (k : ℤ) :
    rangeTwoStepDist a k =
      if |k| = 1 then (1 - a) / 2 else if |k| = 2 then a / 2 else 0 := by rfl

/-- Symmetric discrete uniform step distribution `ρ_k = 1 / (2 K + 1)` on `[-K, K]`. -/
noncomputable def uniformStepDist (K : ℕ) (k : ℤ) : ℝ :=
  if |k| ≤ (K : ℤ) then 1 / (2 * (K : ℝ) + 1) else 0

theorem uniformStepDist_def (K : ℕ) (k : ℤ) :
    uniformStepDist K k = if |k| ≤ (K : ℤ) then 1 / (2 * (K : ℝ) + 1) else 0 := by rfl

/-- Continuous uniform scaling constant `ω_c = lim_{T → ∞} -(1 / π) ∫_0^T ln(1 - sinc q) dq`. -/
noncomputable def omegaCont : ℝ :=
  limUnder atTop fun T : ℝ ↦ -(1 / Real.pi) * ∫ q in (0 : ℝ)..T, Real.log (1 - Real.sinc q)

theorem omegaCont_def :
    omegaCont =
      limUnder atTop fun T : ℝ ↦
        -(1 / Real.pi) * ∫ q in (0 : ℝ)..T, Real.log (1 - Real.sinc q) := by rfl

/-- Continuous uniform extrapolation constant
`ℓ_c = (1 / π) ∫_{0}^∞ (1 / q^2) ln(q^3 / (6 (q - sin q))) dq`. -/
noncomputable def ellCont : ℝ :=
  (1 / Real.pi) *
    ∫ q in Set.Ioi (0 : ℝ), (1 / q ^ 2) * Real.log (q ^ 3 / (6 * (q - Real.sin q)))

theorem ellCont_def :
    ellCont = (1 / Real.pi) *
      ∫ q in Set.Ioi (0 : ℝ), (1 / q ^ 2) * Real.log (q ^ 3 / (6 * (q - Real.sin q))) := by rfl

end

end Papers.arxiv_2510_17329
