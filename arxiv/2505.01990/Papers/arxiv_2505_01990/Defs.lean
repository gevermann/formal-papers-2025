module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansh Nagda, Prasad Raghavendra, "On optimal
   distinguishers for Planted Clique", arXiv:2505.01990, https://arxiv.org/abs/2505.01990.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Probability.MarkovChain.Spectral
public import CslibFrontier.Probability.PMF.Expect
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Order.Filter.AtTopBot.Defs
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Optimal Distinguishers for Planted Clique

Foundational definitions and basic API for the formalization of Ansh Nagda and Prasad
Raghavendra, *On optimal distinguishers for Planted Clique* (`arXiv:2505.01990`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `expectPMF`, `innerPMF`, `l1NormPMF`, `l2NormPMF`, `l4NormPMF`, `l8NormPMF`, `varPMF`,
  `lInfNorm`, `relDensity`, `relDensityLInf`: finite-space expectations, $L^p$ norms,
  inner products, variances, and relative densities (`prelims.tex:1-33`).
* `algAdv`, `testAdv`, `familyAdv`: distinguishing advantage for randomized tests and
  real-valued test function families (`intro.tex:14-60`, `prelims.tex:27-33`).
* `IsAnticoncentrated`: $(a, b)$-anticoncentration (`def:anticoncentration`, `prelims.tex:13-15`).
* `pointwiseProd`, `pointwisePow`: pointwise product of subspaces (`prelims.tex:21-23`).
* `eigenspaceGt`, `eigenspaceAbsGt`: spectral eigenspaces of Markov noise operators
  (`prelims.tex:58`).
* `HasTractableBasis`: $q$-tractable subspace with orthonormal basis and $L^\infty / L^2$
  smoothness (`def:tractable-subspace`, `t2.tex:13-20`).
* `Edge`, `GraphBits`, `graphBitsEquivSimpleGraph`, `encodeGraphBits`, `decodeGraphBits`,
  `erdosRenyi`, `bernoulliPi`, `plantedClique`, `plantedCliqueK`: graph carriers and
  binomial-$k$ Planted Clique models (`prelims.tex:88-97`).
* `vertexResample`, `permuteChain`, `permutedVertexResample`: vertex-resampling and permuted
  vertex-resampling Markov chains (`planted_clique.tex:22-26`, `anti.tex:6-17`).
* `PlantedCliqueConjecture`: the Planted Clique Hypothesis (`conj:planted`, `intro.tex:18-21`)
  stated against uniform strict PPT distinguishers (`Cslib.Probability.IsPPT`).
-/

public section

namespace Papers.arxiv_2505_01990

open Finset Filter Cslib.Probability Cslib.BitString
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Finite-Space Expectations, Inner Products, and $L^p$ Norms -/

section FiniteExpectation

variable {Ω : Type*} [Fintype Ω]

/-- Expectation of a real-valued function under a probability mass function on a finite type. -/
@[expose] noncomputable def expectPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, (μ x).toReal * f x

/-- Inner product $\langle f, g \rangle_\mu = \mathbb{E}_\mu[f \cdot g]$ on $L^2(\mu)$. -/
@[expose] noncomputable def innerPMF (μ : PMF Ω) (f g : Ω → ℝ) : ℝ :=
  expectPMF μ (fun x ↦ f x * g x)

/-- $L^1(\mu)$ norm $\|f\|_{1,\mu} = \mathbb{E}_\mu[|f|]$. -/
@[expose] noncomputable def l1NormPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  expectPMF μ (fun x ↦ |f x|)

/-- $L^2(\mu)$ norm $\|f\|_{2,\mu} = \sqrt{\mathbb{E}_\mu[f^2]}$. -/
@[expose] noncomputable def l2NormPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (expectPMF μ (fun x ↦ f x ^ 2))

/-- $L^4(\mu)$ norm $\|f\|_{4,\mu} = \mathbb{E}_\mu[f^4]^{1/4}$. -/
@[expose] noncomputable def l4NormPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  (expectPMF μ (fun x ↦ f x ^ 4)) ^ ((1 : ℝ) / 4)

/-- $L^8(\mu)$ norm $\|f\|_{8,\mu} = \mathbb{E}_\mu[f^8]^{1/8}$. -/
@[expose] noncomputable def l8NormPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  (expectPMF μ (fun x ↦ f x ^ 8)) ^ ((1 : ℝ) / 8)

/-- Variance $\mathrm{Var}_\mu(f) = \mathbb{E}_\mu[(f - \mathbb{E}_\mu[f])^2]$. -/
@[expose] noncomputable def varPMF (μ : PMF Ω) (f : Ω → ℝ) : ℝ :=
  expectPMF μ (fun x ↦ (f x - expectPMF μ f) ^ 2)

/-- Supremum norm $\|f\|_\infty = \sup_{x \in \Omega} |f(x)|$ on a finite domain. -/
@[expose] noncomputable def lInfNorm (f : Ω → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |f x|)

/-- Relative density $\frac{dP}{dN}(x) = P(x) / N(x)$ (totalized to $0$ when $N(x) = 0$). -/
@[expose] noncomputable def relDensity (P N : PMF Ω) (x : Ω) : ℝ :=
  (P x).toReal / (N x).toReal

/-- Maximum relative density $\left\|\frac{dP}{dN}\right\|_\infty$. -/
@[expose] noncomputable def relDensityLInf (P N : PMF Ω) : ℝ :=
  lInfNorm (relDensity P N)

/-- Formula for `expectPMF` as a finite weighted sum. -/
theorem expectPMF_eq_sum (μ : PMF Ω) (f : Ω → ℝ) :
    expectPMF μ f = ∑ x, (μ x).toReal * f x :=
  rfl

/-- Formula for `innerPMF` as the expectation of the pointwise product. -/
theorem innerPMF_eq_expectPMF (μ : PMF Ω) (f g : Ω → ℝ) :
    innerPMF μ f g = expectPMF μ (fun x ↦ f x * g x) :=
  rfl

/-- Formula for `l1NormPMF` as the expectation of `|f|`. -/
theorem l1NormPMF_eq_expectPMF (μ : PMF Ω) (f : Ω → ℝ) :
    l1NormPMF μ f = expectPMF μ (fun x ↦ |f x|) :=
  rfl

/-- Formula for `l2NormPMF` as the square root of the second moment. -/
theorem l2NormPMF_eq_sqrt (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f = Real.sqrt (expectPMF μ (fun x ↦ f x ^ 2)) :=
  rfl

/-- Formula for `l4NormPMF` as the fourth root of the fourth moment. -/
theorem l4NormPMF_eq_rpow (μ : PMF Ω) (f : Ω → ℝ) :
    l4NormPMF μ f = (expectPMF μ (fun x ↦ f x ^ 4)) ^ ((1 : ℝ) / 4) :=
  rfl

/-- Formula for `varPMF` as the second central moment. -/
theorem varPMF_eq_expectPMF (μ : PMF Ω) (f : Ω → ℝ) :
    varPMF μ f = expectPMF μ (fun x ↦ (f x - expectPMF μ f) ^ 2) :=
  rfl

omit [Fintype Ω] in
/-- Pointwise ratio formula for `relDensity`. -/
theorem relDensity_eq_div (P N : PMF Ω) (x : Ω) :
    relDensity P N x = (P x).toReal / (N x).toReal :=
  rfl

/-- Expectation of a constant function is that constant. -/
@[simp]
theorem expectPMF_const (μ : PMF Ω) (c : ℝ) : expectPMF μ (fun _ ↦ c) = c := by
  rw [expectPMF, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Expectation of zero is zero. -/
@[simp]
theorem expectPMF_zero (μ : PMF Ω) : expectPMF μ (0 : Ω → ℝ) = 0 :=
  expectPMF_const μ 0

/-- Expectation is additive. -/
theorem expectPMF_add (μ : PMF Ω) (f g : Ω → ℝ) :
    expectPMF μ (fun x ↦ f x + g x) = expectPMF μ f + expectPMF μ g := by
  simp only [expectPMF, mul_add, sum_add_distrib]

/-- Expectation commutes with subtraction. -/
theorem expectPMF_sub (μ : PMF Ω) (f g : Ω → ℝ) :
    expectPMF μ (fun x ↦ f x - g x) = expectPMF μ f - expectPMF μ g := by
  simp only [expectPMF, mul_sub, sum_sub_distrib]

/-- Expectation commutes with negation. -/
theorem expectPMF_neg (μ : PMF Ω) (f : Ω → ℝ) :
    expectPMF μ (fun x ↦ -f x) = -expectPMF μ f := by
  simp only [expectPMF, mul_neg, sum_neg_distrib]

/-- Expectation commutes with left scalar multiplication. -/
theorem expectPMF_const_mul (μ : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    expectPMF μ (fun x ↦ c * f x) = c * expectPMF μ f := by
  simp only [expectPMF, mul_sum, mul_left_comm]

/-- Expectation commutes with right scalar multiplication. -/
theorem expectPMF_mul_const (μ : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    expectPMF μ (fun x ↦ f x * c) = expectPMF μ f * c := by
  simp only [expectPMF, sum_mul, mul_assoc]

/-- Expectation commutes with finite sums. -/
theorem expectPMF_sum {ι : Type*} (s : Finset ι) (μ : PMF Ω) (f : ι → Ω → ℝ) :
    expectPMF μ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, expectPMF μ (f i) := by
  simp only [expectPMF, mul_sum]
  exact sum_comm

/-- Expectation of a nonnegative function is nonnegative. -/
theorem expectPMF_nonneg (μ : PMF Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ expectPMF μ f :=
  sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf x)

/-- Expectation is monotone. -/
theorem expectPMF_mono (μ : PMF Ω) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    expectPMF μ f ≤ expectPMF μ g :=
  sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) ENNReal.toReal_nonneg

/-- Expectation is bounded by a pointwise upper bound. -/
theorem expectPMF_le_of_le (μ : PMF Ω) {f : Ω → ℝ} {B : ℝ} (h : ∀ x, f x ≤ B) :
    expectPMF μ f ≤ B :=
  Cslib.Probability.PMF.sum_mul_le μ f B h

/-- Triangle inequality for finite expectations: $|\mathbb{E}_\mu[f]| \le \mathbb{E}_\mu[|f|]$. -/
theorem abs_expectPMF_le (μ : PMF Ω) (f : Ω → ℝ) :
    |expectPMF μ f| ≤ l1NormPMF μ f := by
  rw [expectPMF, l1NormPMF, expectPMF]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  refine sum_congr rfl fun x _ ↦ ?_
  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Expectation under a pushed-forward distribution `μ.map φ`. -/
theorem expectPMF_map {Ω' : Type*} [Fintype Ω'] (μ : PMF Ω) (φ : Ω → Ω') (f : Ω' → ℝ) :
    expectPMF (μ.map φ) f = expectPMF μ (fun x ↦ f (φ x)) :=
  Cslib.Probability.PMF.sum_map_mul μ φ f

/-- Iterated expectation under a bind distribution `μ.bind K`. -/
theorem expectPMF_bind {Ω' : Type*} [Fintype Ω'] (μ : PMF Ω) (K : Ω → PMF Ω') (f : Ω' → ℝ) :
    expectPMF (μ.bind K) f = expectPMF μ (fun x ↦ expectPMF (K x) f) :=
  Cslib.Probability.PMF.sum_bind_mul μ K f

/-- Expectation under `PMF.pure a` is evaluation at `a`. -/
@[simp]
theorem expectPMF_pure (a : Ω) (f : Ω → ℝ) : expectPMF (PMF.pure a) f = f a := by
  classical
  rw [expectPMF, Finset.sum_eq_single a]
  · simp
  · intro x _ hx
    simp [PMF.pure_apply_of_ne _ _ hx]
  · intro h
    exact False.elim (h (mem_univ a))

/-- Expectation under the uniform distribution equals `Finset.expect`. -/
theorem expectPMF_uniformOfFintype [Nonempty Ω] (f : Ω → ℝ) :
    expectPMF (PMF.uniformOfFintype Ω) f = 𝔼 x : Ω, f x := by
  simp only [expectPMF, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_sum]

/-- Difference of expectations of a bounded function is controlled by total variation distance. -/
theorem abs_expectPMF_sub_le_dist (P Q : PMF Ω) (f : Ω → ℝ) {B : ℝ} (hf : ∀ x, |f x| ≤ B) :
    |expectPMF P f - expectPMF Q f| ≤ 2 * B * dist P Q :=
  Cslib.Probability.PMF.abs_sum_mul_sub_le P Q f hf

/-- Expectation of an indicator equals the real probability of the event. -/
theorem expectPMF_indicator_one (μ : PMF Ω) (s : Set Ω) [DecidablePred (· ∈ s)] :
    expectPMF μ (fun x ↦ if x ∈ s then (1 : ℝ) else 0) = (μ.toOuterMeasure s).toReal := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ ↦ by
      by_cases hx : x ∈ s
      · simp [hx, μ.apply_ne_top x]
      · simp [hx])]
  rw [expectPMF]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-- Symmetry of `innerPMF`. -/
theorem innerPMF_symm (μ : PMF Ω) (f g : Ω → ℝ) :
    innerPMF μ f g = innerPMF μ g f := by
  simp only [innerPMF, mul_comm]

/-- Nonnegativity of `innerPMF μ f f`. -/
theorem innerPMF_self_nonneg (μ : PMF Ω) (f : Ω → ℝ) :
    0 ≤ innerPMF μ f f :=
  expectPMF_nonneg μ fun x ↦ mul_self_nonneg (f x)

/-- Left additivity of `innerPMF`. -/
theorem innerPMF_add_left (μ : PMF Ω) (f₁ f₂ g : Ω → ℝ) :
    innerPMF μ (fun x ↦ f₁ x + f₂ x) g = innerPMF μ f₁ g + innerPMF μ f₂ g := by
  simp only [innerPMF, add_mul, expectPMF_add]

/-- Right additivity of `innerPMF`. -/
theorem innerPMF_add_right (μ : PMF Ω) (f g₁ g₂ : Ω → ℝ) :
    innerPMF μ f (fun x ↦ g₁ x + g₂ x) = innerPMF μ f g₁ + innerPMF μ f g₂ := by
  simp only [innerPMF, mul_add, expectPMF_add]

/-- Left scalar linearity of `innerPMF`. -/
theorem innerPMF_const_mul_left (μ : PMF Ω) (c : ℝ) (f g : Ω → ℝ) :
    innerPMF μ (fun x ↦ c * f x) g = c * innerPMF μ f g := by
  simp only [innerPMF, mul_assoc, expectPMF_const_mul]

/-- Right scalar linearity of `innerPMF`. -/
theorem innerPMF_const_mul_right (μ : PMF Ω) (c : ℝ) (f g : Ω → ℝ) :
    innerPMF μ f (fun x ↦ c * g x) = c * innerPMF μ f g := by
  rw [innerPMF_symm, innerPMF_const_mul_left, innerPMF_symm]

/-- Cauchy–Schwarz inequality for `innerPMF`: $\langle f, g \rangle_\mu^2 \le \|f\|_{2,\mu}^2
\|g\|_{2,\mu}^2$. -/
theorem sq_innerPMF_le (μ : PMF Ω) (f g : Ω → ℝ) :
    innerPMF μ f g ^ 2 ≤ expectPMF μ (fun x ↦ f x ^ 2) * expectPMF μ (fun x ↦ g x ^ 2) := by
  simpa only [innerPMF, expectPMF, mul_assoc] using
    Cslib.Probability.MarkovChain.sq_sum_mul_le μ f g

/-- Cauchy–Schwarz in norm form: $|\langle f, g \rangle_\mu| \le \|f\|_{2,\mu} \|g\|_{2,\mu}$. -/
theorem abs_innerPMF_le (μ : PMF Ω) (f g : Ω → ℝ) :
    |innerPMF μ f g| ≤ l2NormPMF μ f * l2NormPMF μ g := by
  rw [l2NormPMF, l2NormPMF, ← Real.sqrt_mul (expectPMF_nonneg μ fun _ ↦ sq_nonneg _)]
  exact Real.abs_le_sqrt (sq_innerPMF_le μ f g)

/-- Nonnegativity of `l1NormPMF`. -/
theorem l1NormPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ l1NormPMF μ f :=
  expectPMF_nonneg μ fun _ ↦ abs_nonneg _

/-- Nonnegativity of `l2NormPMF`. -/
theorem l2NormPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ l2NormPMF μ f :=
  Real.sqrt_nonneg _

/-- Square of the $L^2(\mu)$ norm is the second moment. -/
theorem l2NormPMF_sq (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ^ 2 = expectPMF μ (fun x ↦ f x ^ 2) :=
  Real.sq_sqrt (expectPMF_nonneg μ fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `l4NormPMF`. -/
theorem l4NormPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ l4NormPMF μ f :=
  Real.rpow_nonneg (expectPMF_nonneg μ fun _ ↦ by positivity) _

/-- Fourth power of `l4NormPMF` is the fourth moment. -/
theorem l4NormPMF_pow_four (μ : PMF Ω) (f : Ω → ℝ) :
    l4NormPMF μ f ^ 4 = expectPMF μ (fun x ↦ f x ^ 4) := by
  rw [l4NormPMF, ← Real.rpow_natCast, ← Real.rpow_mul (expectPMF_nonneg μ fun _ ↦ by positivity)]
  norm_num

/-- Nonnegativity of `l8NormPMF`. -/
theorem l8NormPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ l8NormPMF μ f :=
  Real.rpow_nonneg (expectPMF_nonneg μ fun _ ↦ by positivity) _

/-- Eighth power of `l8NormPMF` is the eighth moment. -/
theorem l8NormPMF_pow_eight (μ : PMF Ω) (f : Ω → ℝ) :
    l8NormPMF μ f ^ 8 = expectPMF μ (fun x ↦ f x ^ 8) := by
  rw [l8NormPMF, ← Real.rpow_natCast, ← Real.rpow_mul (expectPMF_nonneg μ fun _ ↦ by positivity)]
  norm_num

/-- Jensen's inequality: $\mathbb{E}_\mu[f]^2 \le \mathbb{E}_\mu[f^2]$. -/
theorem sq_expectPMF_le_expectPMF_sq (μ : PMF Ω) (f : Ω → ℝ) :
    expectPMF μ f ^ 2 ≤ expectPMF μ (fun x ↦ f x ^ 2) := by
  have h := sq_innerPMF_le μ f (fun _ ↦ 1)
  simpa [innerPMF] using h

/-- Monotonicity of $L^p$ norms: $\|f\|_{1,\mu} \le \|f\|_{2,\mu}$. -/
theorem l1NormPMF_le_l2NormPMF (μ : PMF Ω) (f : Ω → ℝ) :
    l1NormPMF μ f ≤ l2NormPMF μ f := by
  rw [l1NormPMF, l2NormPMF]
  refine Real.le_sqrt_of_sq_le ?_
  simpa only [sq_abs] using sq_expectPMF_le_expectPMF_sq μ (fun x ↦ |f x|)

/-- Monotonicity of $L^p$ norms: $\|f\|_{2,\mu} \le \|f\|_{4,\mu}$. -/
theorem l2NormPMF_le_l4NormPMF (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ≤ l4NormPMF μ f := by
  have hsq : expectPMF μ (fun x ↦ f x ^ 2) ^ 2 ≤ expectPMF μ (fun x ↦ f x ^ 4) := by
    have := sq_expectPMF_le_expectPMF_sq μ (fun x ↦ f x ^ 2)
    simpa only [show ∀ x : Ω, (f x ^ 2) ^ 2 = f x ^ 4 from fun x ↦ by ring] using this
  have h4 : l2NormPMF μ f ^ 4 ≤ l4NormPMF μ f ^ 4 := by
    rw [show l2NormPMF μ f ^ 4 = (l2NormPMF μ f ^ 2) ^ 2 by ring, l2NormPMF_sq,
      l4NormPMF_pow_four]
    exact hsq
  exact le_of_pow_le_pow_left₀ (by decide) (l4NormPMF_nonneg μ f) h4

/-- Monotonicity of $L^p$ norms: $\|f\|_{4,\mu} \le \|f\|_{8,\mu}$. -/
theorem l4NormPMF_le_l8NormPMF (μ : PMF Ω) (f : Ω → ℝ) :
    l4NormPMF μ f ≤ l8NormPMF μ f := by
  have hsq : expectPMF μ (fun x ↦ f x ^ 4) ^ 2 ≤ expectPMF μ (fun x ↦ f x ^ 8) := by
    have := sq_expectPMF_le_expectPMF_sq μ (fun x ↦ f x ^ 4)
    simpa only [show ∀ x : Ω, (f x ^ 4) ^ 2 = f x ^ 8 from fun x ↦ by ring] using this
  have h8 : l4NormPMF μ f ^ 8 ≤ l8NormPMF μ f ^ 8 := by
    rw [show l4NormPMF μ f ^ 8 = (l4NormPMF μ f ^ 4) ^ 2 by ring, l4NormPMF_pow_four,
      l8NormPMF_pow_eight]
    exact hsq
  exact le_of_pow_le_pow_left₀ (by decide) (l8NormPMF_nonneg μ f) h8

/-- Triangle inequality for `l2NormPMF`. -/
theorem l2NormPMF_add_le (μ : PMF Ω) (f g : Ω → ℝ) :
    l2NormPMF μ (fun x ↦ f x + g x) ≤ l2NormPMF μ f + l2NormPMF μ g := by
  refine le_of_sq_le_sq ?_ (add_nonneg (l2NormPMF_nonneg μ f) (l2NormPMF_nonneg μ g))
  rw [l2NormPMF_sq, add_sq, l2NormPMF_sq, l2NormPMF_sq]
  have hexp : expectPMF μ (fun x ↦ (f x + g x) ^ 2) =
      expectPMF μ (fun x ↦ f x ^ 2) + 2 * innerPMF μ f g + expectPMF μ (fun x ↦ g x ^ 2) := by
    have hpt : (fun x ↦ (f x + g x) ^ 2) = fun x ↦ f x ^ 2 + (2 * (f x * g x) + g x ^ 2) := by
      funext x; ring
    rw [hpt, expectPMF_add, expectPMF_add, expectPMF_const_mul, innerPMF]
    ring
  have hcs := (le_abs_self _).trans (abs_innerPMF_le μ f g)
  linarith

/-- Variance identity: $\mathrm{Var}_\mu(f) = \mathbb{E}_\mu[f^2] - \mathbb{E}_\mu[f]^2$. -/
theorem varPMF_eq_sub_sq (μ : PMF Ω) (f : Ω → ℝ) :
    varPMF μ f = expectPMF μ (fun x ↦ f x ^ 2) - expectPMF μ f ^ 2 := by
  have hpt : (fun x ↦ (f x - expectPMF μ f) ^ 2) =
      fun x ↦ f x ^ 2 - 2 * expectPMF μ f * f x + expectPMF μ f ^ 2 := by
    funext x; ring
  rw [varPMF, hpt, expectPMF_add, expectPMF_sub, expectPMF_const_mul, expectPMF_const]
  ring

/-- Nonnegativity of `varPMF`. -/
theorem varPMF_nonneg (μ : PMF Ω) (f : Ω → ℝ) : 0 ≤ varPMF μ f :=
  expectPMF_nonneg μ fun _ ↦ sq_nonneg _

/-- Variance is bounded by the second moment. -/
theorem varPMF_le_expectPMF_sq (μ : PMF Ω) (f : Ω → ℝ) :
    varPMF μ f ≤ expectPMF μ (fun x ↦ f x ^ 2) := by
  rw [varPMF_eq_sub_sq]
  linarith [sq_nonneg (expectPMF μ f)]

omit [Fintype Ω] in
/-- Every pointwise value is bounded by `lInfNorm`. -/
theorem abs_le_lInfNorm [Finite Ω] (f : Ω → ℝ) (x : Ω) : |f x| ≤ lInfNorm f :=
  le_csSup (Set.finite_range _).bddAbove ⟨x, rfl⟩

omit [Fintype Ω] in
/-- Nonnegativity of `lInfNorm`. -/
theorem lInfNorm_nonneg [Finite Ω] (f : Ω → ℝ) : 0 ≤ lInfNorm f := by
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    have : Set.range (fun x : Ω ↦ |f x|) = ∅ := Set.range_eq_empty _
    simp [lInfNorm, this]
  | inr h =>
    obtain ⟨x⟩ := h
    exact (abs_nonneg (f x)).trans (abs_le_lInfNorm f x)

omit [Fintype Ω] in
/-- Upper bound characterization of `lInfNorm`. -/
theorem lInfNorm_le_iff [Finite Ω] {f : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    lInfNorm f ≤ B ↔ ∀ x, |f x| ≤ B := by
  constructor
  · intro h x
    exact (abs_le_lInfNorm f x).trans h
  · intro h
    cases isEmpty_or_nonempty Ω with
    | inl hE =>
      have : Set.range (fun x : Ω ↦ |f x|) = ∅ := Set.range_eq_empty _
      simpa [lInfNorm, this] using hB
    | inr hN =>
      exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)

/-- $L^2(\mu)$ norm is bounded by $L^\infty$ norm. -/
theorem l2NormPMF_le_lInfNorm (μ : PMF Ω) (f : Ω → ℝ) :
    l2NormPMF μ f ≤ lInfNorm f := by
  rw [l2NormPMF]
  refine Real.sqrt_le_iff.mpr ⟨lInfNorm_nonneg f, ?_⟩
  refine expectPMF_le_of_le μ fun x ↦ ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_lInfNorm f x) 2

/-- Expectation under `P` is bounded by `relDensityLInf P N` times expectation under `N`
for nonnegative functions when `P.support ⊆ N.support`. -/
theorem expectPMF_le_relDensityLInf_mul {P N : PMF Ω} (hsupp : P.support ⊆ N.support)
    {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) :
    expectPMF P f ≤ relDensityLInf P N * expectPMF N f := by
  rw [expectPMF, expectPMF, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hP : P x = 0
  · rw [hP, ENNReal.toReal_zero, zero_mul]
    exact mul_nonneg (lInfNorm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg (hf x))
  · have hN : N x ≠ 0 := by
      have hx : x ∈ P.support := (PMF.mem_support_iff P x).mpr hP
      exact (PMF.mem_support_iff N x).mp (hsupp hx)
    have hNpos : 0 < (N x).toReal := ENNReal.toReal_pos hN (N.apply_ne_top x)
    have hratio : (P x).toReal / (N x).toReal ≤ relDensityLInf P N := by
      have := abs_le_lInfNorm (relDensity P N) x
      rwa [relDensity, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        at this
    have hle : (P x).toReal ≤ relDensityLInf P N * (N x).toReal :=
      (div_le_iff₀ hNpos).mp hratio
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (hf x)

omit [Fintype Ω] in
/-- Whenever `P.support ⊆ N.support`, `1 ≤ relDensityLInf P N`. -/
theorem one_le_relDensityLInf [Finite Ω] {P N : PMF Ω} (hsupp : P.support ⊆ N.support) :
    1 ≤ relDensityLInf P N := by
  let _ := Fintype.ofFinite Ω
  have h := expectPMF_le_relDensityLInf_mul hsupp (f := fun _ ↦ 1) (fun _ ↦ zero_le_one)
  simpa using h

omit [Fintype Ω] in
/-- Characterization of `relDensityLInf P N ≤ C` when `P.support ⊆ N.support`. -/
theorem relDensityLInf_le_of_forall [Finite Ω] {P N : PMF Ω} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, (P x).toReal ≤ C * (N x).toReal) :
    relDensityLInf P N ≤ C := by
  rw [relDensityLInf, lInfNorm_le_iff hC]
  intro x
  rw [relDensity, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  by_cases hN : (N x).toReal = 0
  · rw [hN, div_zero]
    exact hC
  · have hNpos : 0 < (N x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hN)
    exact (div_le_iff₀ hNpos).mpr (h x)

/-- Markov's inequality for nonnegative real-valued functions on finite PMFs. -/
theorem markov_pmf (μ : PMF Ω) {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    (μ.toOuterMeasure {x | t ≤ f x}).toReal ≤ expectPMF μ f / t := by
  classical
  rw [le_div_iff₀ ht, ← expectPMF_indicator_one μ {x | t ≤ f x}, ← expectPMF_mul_const]
  refine expectPMF_mono μ fun x ↦ ?_
  by_cases hx : t ≤ f x
  · simp [hx]
  · simp [hx, hf x]

/-! ### Distinguishing Advantage, Anticoncentration, and Pointwise Product -/

/-- Sign convention `true ↦ +1`, `false ↦ -1` (`prelims.tex:88`, `intro.tex:14`). -/
@[expose] def signOfBool (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Branching formula for `signOfBool`. -/
theorem signOfBool_eq_ite (b : Bool) : signOfBool b = if b then 1 else -1 :=
  rfl

/-- Absolute value of `signOfBool` is `1`. -/
@[simp]
theorem abs_signOfBool (b : Bool) : |signOfBool b| = 1 := by
  cases b <;> simp [signOfBool]

/-- Square of `signOfBool` is `1`. -/
@[simp]
theorem sq_signOfBool (b : Bool) : signOfBool b ^ 2 = 1 := by
  cases b <;> simp [signOfBool]

/-- Product of `signOfBool` with itself is `1`. -/
@[simp]
theorem signOfBool_mul_self (b : Bool) : signOfBool b * signOfBool b = 1 := by
  cases b <;> simp [signOfBool]

/-- Expected $\{\pm 1\}$ output of a randomized test
$A : \Omega \to \mathrm{PMF}(\mathrm{Bool})$. -/
@[expose] noncomputable def testExpectation (A : Ω → PMF Bool) (x : Ω) : ℝ :=
  expectPMF (A x) signOfBool

omit [Fintype Ω] in
/-- Formula for `testExpectation` as expected Boolean sign. -/
theorem testExpectation_eq_expectPMF (A : Ω → PMF Bool) (x : Ω) :
    testExpectation A x = expectPMF (A x) signOfBool :=
  rfl

omit [Fintype Ω] in
/-- `testExpectation A x` equals `2 * Pr[A(x) = true] - 1`. -/
theorem testExpectation_eq (A : Ω → PMF Bool) (x : Ω) :
    testExpectation A x = 2 * (A x true).toReal - 1 := by
  rw [testExpectation, expectPMF, Fintype.sum_bool]
  have hsum : (A x true).toReal + (A x false).toReal = 1 := by
    simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal (A x)
  simp only [signOfBool, ↓reduceIte, Bool.false_eq_true]
  linarith

omit [Fintype Ω] in
/-- The expected output of a $\{\pm 1\}$-valued randomized test lies in $[-1, 1]$. -/
theorem abs_testExpectation_le_one (A : Ω → PMF Bool) (x : Ω) :
    |testExpectation A x| ≤ 1 := by
  rw [testExpectation_eq]
  have h0 : 0 ≤ (A x true).toReal := ENNReal.toReal_nonneg
  have h1 : (A x true).toReal ≤ 1 := Cslib.Probability.PMF.toReal_apply_le_one (A x) true
  rw [abs_le]
  constructor <;> linarith

/-- Distinguishing advantage $\mathrm{Adv}^{(P, N)}(A) = |\mathbb{E}_P[A] - \mathbb{E}_N[A]|$
(`intro.tex:15`). -/
@[expose] noncomputable def algAdv (P N : PMF Ω) (A : Ω → PMF Bool) : ℝ :=
  |expectPMF P (testExpectation A) - expectPMF N (testExpectation A)|

/-- Expectation-difference formula for `algAdv`. -/
theorem algAdv_eq_abs (P N : PMF Ω) (A : Ω → PMF Bool) :
    algAdv P N A = |expectPMF P (testExpectation A) - expectPMF N (testExpectation A)| :=
  rfl

/-- Equivalence with probability-difference form:
$\mathrm{Adv}^{(P, N)}(A) = 2 |\Pr_P[A = 1] - \Pr_N[A = 1]|$ (`intro.tex:15`). -/
theorem algAdv_eq_two_mul_abs_sub (P N : PMF Ω) (A : Ω → PMF Bool) :
    algAdv P N A = 2 * |((P.bind A) true).toReal - ((N.bind A) true).toReal| := by
  have hE (μ : PMF Ω) : expectPMF μ (testExpectation A) = 2 * ((μ.bind A) true).toReal - 1 := by
    have hfun : testExpectation A = fun x ↦ 2 * (A x true).toReal - 1 :=
      funext (testExpectation_eq A)
    rw [hfun, expectPMF_sub, expectPMF_const_mul, expectPMF_const, expectPMF,
      Cslib.Probability.PMF.bind_apply_toReal]
  rw [algAdv, hE P, hE N]
  have : (2 * ((P.bind A) true).toReal - 1) - (2 * ((N.bind A) true).toReal - 1) =
      2 * (((P.bind A) true).toReal - ((N.bind A) true).toReal) := by ring
  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Distinguishing advantage of a real-valued test function (`intro.tex:53`, `prelims.tex:30`):
$R^{(P, N)}(f) = (\mathbb{E}_P[f] - \mathbb{E}_N[f]) / \|f\|_{2,N}$. -/
@[expose] noncomputable def testAdv (P N : PMF Ω) (f : Ω → ℝ) : ℝ :=
  (expectPMF P f - expectPMF N f) / l2NormPMF N f

/-- Normalized expectation-gap formula for `testAdv`. -/
theorem testAdv_eq_div (P N : PMF Ω) (f : Ω → ℝ) :
    testAdv P N f = (expectPMF P f - expectPMF N f) / l2NormPMF N f :=
  rfl

/-- Optimal distinguishing advantage over a family of functions (`intro.tex:59`, `prelims.tex:32`):
$R^{(P, N)}[\mathcal{F}] = \sup_{f \in \mathcal{F}} R^{(P, N)}(f)$. -/
@[expose] noncomputable def familyAdv (P N : PMF Ω) (F : Set (Ω → ℝ)) : ℝ :=
  sSup (testAdv P N '' F)

/-- A real-valued random variable `f` under `μ` is $(a, b)$-anticoncentrated if
$\Pr_\mu[|f(x)| \ge b \|f\|_{2,\mu}] \ge a$ (`def:anticoncentration`, `prelims.tex:13-15`). -/
@[expose] def IsAnticoncentrated (μ : PMF Ω) (f : Ω → ℝ) (a b : ℝ) : Prop :=
  a ≤ (μ.toOuterMeasure {x | b * l2NormPMF μ f ≤ |f x|}).toReal

/-- Characterization of `(a, b)`-anticoncentration. -/
theorem isAnticoncentrated_iff (μ : PMF Ω) (f : Ω → ℝ) (a b : ℝ) :
    IsAnticoncentrated μ f a b ↔
      a ≤ (μ.toOuterMeasure {x | b * l2NormPMF μ f ≤ |f x|}).toReal :=
  Iff.rfl

/-- Pointwise product $V \odot V'$ of two subspaces of $L^2(\Omega)$ (`prelims.tex:21-23`). -/
@[expose] def pointwiseProd (V V' : Submodule ℝ (Ω → ℝ)) : Submodule ℝ (Ω → ℝ) :=
  V * V'

/-- $k$-fold pointwise product $V^{\odot k}$ of a subspace (`prelims.tex:22`). -/
@[expose] def pointwisePow (V : Submodule ℝ (Ω → ℝ)) (k : ℕ) : Submodule ℝ (Ω → ℝ) :=
  V ^ k

omit [Fintype Ω] in
/-- Submodule power characterization of `pointwisePow`. -/
theorem pointwisePow_eq_pow (V : Submodule ℝ (Ω → ℝ)) (k : ℕ) :
    pointwisePow V k = V ^ k :=
  rfl

omit [Fintype Ω] in
/-- If `f ∈ V` and `g ∈ V'`, then `f * g ∈ pointwiseProd V V'`. -/
theorem mul_mem_pointwiseProd {V V' : Submodule ℝ (Ω → ℝ)} {f g : Ω → ℝ}
    (hf : f ∈ V) (hg : g ∈ V') : f * g ∈ pointwiseProd V V' :=
  Submodule.mul_mem_mul hf hg

omit [Fintype Ω] in
/-- If `f ∈ V`, then `f ^ k ∈ pointwisePow V k`. -/
theorem pow_mem_pointwisePow {V : Submodule ℝ (Ω → ℝ)} {f : Ω → ℝ} (hf : f ∈ V) (k : ℕ) :
    f ^ k ∈ pointwisePow V k := by
  induction k with
  | zero =>
    rw [pow_zero, pointwisePow, pow_zero, Submodule.one_eq_range]
    exact ⟨1, by simp⟩
  | succ k ih =>
    rw [pow_succ, pointwisePow, pow_succ]
    exact Submodule.mul_mem_mul ih hf

omit [Fintype Ω] in
/-- If `1 ∈ V` and `k₁ ≤ k₂`, then `pointwisePow V k₁ ≤ pointwisePow V k₂`. -/
theorem pointwisePow_mono_of_one_mem {V : Submodule ℝ (Ω → ℝ)} (h1 : (1 : Ω → ℝ) ∈ V)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : pointwisePow V k₁ ≤ pointwisePow V k₂ := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    intro f hf
    rw [pointwisePow] at hf ⊢
    rw [pow_succ]
    simpa only [mul_one] using Submodule.mul_mem_mul hf h1

/-! ### Markov Chains, Noise Operators, Eigenspaces, and Tractable Subspaces -/

/-- Pushforward distribution $M(\mu)$ obtained by drawing $x \sim \mu$ and $y \sim M(x)$
(`prelims.tex:50`). -/
@[expose] noncomputable def markovPushforward (M : MarkovChain Ω) (μ : PMF Ω) : PMF Ω :=
  μ.bind M

omit [Fintype Ω] in
/-- Bind characterization of `markovPushforward`. -/
theorem markovPushforward_eq_bind (M : MarkovChain Ω) (μ : PMF Ω) :
    markovPushforward M μ = μ.bind M :=
  rfl

/-- Noise operator $T : L^2(\Omega) \to L^2(\Omega)$ associated with a Markov chain $M$
(`prelims.tex:52`). -/
@[expose] noncomputable def noiseOp (M : MarkovChain Ω) : Module.End ℝ (Ω → ℝ) :=
  M.stepOp

/-- Identification of `noiseOp M` with `M.stepOp`. -/
theorem noiseOp_eq_stepOp (M : MarkovChain Ω) : noiseOp M = M.stepOp :=
  rfl

/-- Expectation pushforward identity: $\mathbb{E}_{M(\mu)}[f] = \mathbb{E}_\mu[T f]$. -/
theorem expectPMF_markovPushforward (M : MarkovChain Ω) (μ : PMF Ω) (f : Ω → ℝ) :
    expectPMF (markovPushforward M μ) f = expectPMF μ (noiseOp M f) := by
  rw [markovPushforward, expectPMF_bind, expectPMF, expectPMF]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [noiseOp, MarkovChain.stepOp_apply, expectPMF]

/-- Span of all eigenvectors of `noiseOp M` with eigenvalue strictly greater than `c`
($\lambda_{> c}(T)$, `prelims.tex:58`). -/
@[expose] def eigenspaceGt (M : MarkovChain Ω) (c : ℝ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ {f : Ω → ℝ | ∃ μ : ℝ, c < μ ∧ noiseOp M f = μ • f}

/-- Span characterization of `eigenspaceGt`. -/
theorem eigenspaceGt_eq_span (M : MarkovChain Ω) (c : ℝ) :
    eigenspaceGt M c = Submodule.span ℝ {f : Ω → ℝ | ∃ μ : ℝ, c < μ ∧ noiseOp M f = μ • f} :=
  rfl

/-- Span of all eigenvectors of `noiseOp M` with eigenvalue satisfying $|\lambda| > c$
($\lambda_{|\cdot| > c}(T)$). -/
@[expose] def eigenspaceAbsGt (M : MarkovChain Ω) (c : ℝ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ {f : Ω → ℝ | ∃ μ : ℝ, c < |μ| ∧ noiseOp M f = μ • f}

/-- Span characterization of `eigenspaceAbsGt`. -/
theorem eigenspaceAbsGt_eq_span (M : MarkovChain Ω) (c : ℝ) :
    eigenspaceAbsGt M c = Submodule.span ℝ {f : Ω → ℝ | ∃ μ : ℝ, c < |μ| ∧ noiseOp M f = μ • f} :=
  rfl

/-- Orthonormality of a family of functions with respect to $\langle \cdot, \cdot \rangle_\mu$. -/
@[expose] def IsOrthonormalPMF (μ : PMF Ω) {ι : Type*} (b : ι → Ω → ℝ) : Prop :=
  (∀ i, innerPMF μ (b i) (b i) = 1) ∧ (∀ i j, i ≠ j → innerPMF μ (b i) (b j) = 0)

/-- Algebraic/analytic tractability of a subspace $V \subseteq L^2(\mu)$ containing $\mathbf{1}$
(`def:tractable-subspace`, `t2.tex:13-20`): $V$ has an orthonormal basis
$\{\mathbf{1}, f_1, \dots, f_\ell\}$ with $\ell \le q$ and every $f \in V$ satisfies
$\|f\|_\infty \le q \|f\|_{2,\mu}$. -/
structure TractableBasis (μ : PMF Ω) (V : Submodule ℝ (Ω → ℝ)) (q : ℝ) where
  /-- Number of non-constant basis functions $\ell$. -/
  dim : ℕ
  /-- Bound $\ell \le q$. -/
  dim_le : (dim : ℝ) ≤ q
  /-- Orthonormal basis $\{\mathbf{1}, f_1, \dots, f_\ell\}$ indexed by `Fin (dim + 1)`. -/
  basis : Fin (dim + 1) → Ω → ℝ
  /-- The zeroth basis vector is the constant function $\mathbf{1}$. -/
  basis_zero : basis 0 = fun _ ↦ 1
  /-- Orthonormality with respect to $\langle \cdot, \cdot \rangle_\mu$. -/
  orthonormal : IsOrthonormalPMF μ basis
  /-- The basis spans `V`. -/
  span_eq : Submodule.span ℝ (Set.range basis) = V
  /-- $q$-smoothness: $\|f\|_\infty \le q \|f\|_{2,\mu}$ for every $f \in V$. -/
  smooth : ∀ f ∈ V, lInfNorm f ≤ q * l2NormPMF μ f

/-- Orthogonal projection of `f` onto the span of an orthonormal basis `b` in $L^2(\mu)$. -/
@[expose] noncomputable def projOntoBasis (μ : PMF Ω) {m : ℕ} (b : Fin m → Ω → ℝ) (f : Ω → ℝ) : Ω →
  ℝ :=
  fun x ↦ ∑ i, innerPMF μ f (b i) * b i x

/-- Pointwise sum formula for `projOntoBasis`. -/
theorem projOntoBasis_eq_sum (μ : PMF Ω) {m : ℕ} (b : Fin m → Ω → ℝ) (f : Ω → ℝ) (x : Ω) :
    projOntoBasis μ b f x = ∑ i, innerPMF μ f (b i) * b i x :=
  rfl

/-- Linear-combination formula for `projOntoBasis`. -/
theorem projOntoBasis_eq_sum_smul (μ : PMF Ω) {m : ℕ} (b : Fin m → Ω → ℝ) (f : Ω → ℝ) :
    projOntoBasis μ b f = ∑ i, innerPMF μ f (b i) • b i := by
  funext x; simp [projOntoBasis]

/-- `projOntoBasis` is in the span of `b`. -/
theorem projOntoBasis_mem_span (μ : PMF Ω) {m : ℕ} (b : Fin m → Ω → ℝ) (f : Ω → ℝ) :
    projOntoBasis μ b f ∈ Submodule.span ℝ (Set.range b) := by
  have h : projOntoBasis μ b f = ∑ i, innerPMF μ f (b i) • b i := by
    funext x; simp [projOntoBasis]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- For an orthonormal basis `b`, `f - projOntoBasis μ b f` is orthogonal to every `b j`. -/
theorem innerPMF_sub_projOntoBasis_eq_zero {μ : PMF Ω} {m : ℕ} {b : Fin m → Ω → ℝ}
    (hb : IsOrthonormalPMF μ b) (f : Ω → ℝ) (j : Fin m) :
    innerPMF μ (fun x ↦ f x - projOntoBasis μ b f x) (b j) = 0 := by
  have h1 : innerPMF μ (fun x ↦ f x - projOntoBasis μ b f x) (b j) =
      innerPMF μ f (b j) - innerPMF μ (projOntoBasis μ b f) (b j) := by
    simp only [innerPMF, sub_mul, expectPMF_sub]
  rw [h1]
  have h2 : innerPMF μ (projOntoBasis μ b f) (b j) = innerPMF μ f (b j) := by
    simp only [innerPMF, projOntoBasis, sum_mul, expectPMF_sum]
    rw [Finset.sum_eq_single j]
    · simp only [mul_assoc, expectPMF_const_mul]
      have hjj := hb.1 j
      rw [innerPMF] at hjj
      rw [hjj, mul_one]
    · intro i _ hij
      simp only [mul_assoc, expectPMF_const_mul]
      have hij0 := hb.2 i j hij
      rw [innerPMF] at hij0
      rw [hij0, mul_zero]
    · intro h; exact False.elim (h (mem_univ j))
  linarith

/-- Parseval identity for `projOntoBasis`: $\| \Pi_V f \|_{2,\mu}^2 = \sum_i \langle f, b_i
\rangle_\mu^2$. -/
theorem expectPMF_sq_projOntoBasis {μ : PMF Ω} {m : ℕ} {b : Fin m → Ω → ℝ}
    (hb : IsOrthonormalPMF μ b) (f : Ω → ℝ) :
    expectPMF μ (fun x ↦ projOntoBasis μ b f x ^ 2) = ∑ i, innerPMF μ f (b i) ^ 2 := by
  have hsq : expectPMF μ (fun x ↦ projOntoBasis μ b f x ^ 2) =
      innerPMF μ (projOntoBasis μ b f) (projOntoBasis μ b f) := by
    simp only [innerPMF, sq]
  rw [hsq]
  conv_lhs => rw [innerPMF]
  simp only [projOntoBasis, sum_mul, mul_sum, expectPMF_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · have : (fun x ↦ innerPMF μ f (b i) * b i x * (innerPMF μ f (b i) * b i x)) =
        fun x ↦ innerPMF μ f (b i) ^ 2 * (b i x * b i x) := by funext x; ring
    rw [this, expectPMF_const_mul]
    have hii := hb.1 i
    rw [innerPMF] at hii
    rw [hii, mul_one]
  · intro j _ hji
    have : (fun x ↦ innerPMF μ f (b j) * b j x * (innerPMF μ f (b i) * b i x)) =
        fun x ↦ (innerPMF μ f (b j) * innerPMF μ f (b i)) * (b j x * b i x) := by
      funext x; ring
    rw [this, expectPMF_const_mul]
    have hij := hb.2 j i hji
    rw [innerPMF] at hij
    rw [hij, mul_zero]
  · intro h; exact False.elim (h (mem_univ i))

/-- Pythagorean decomposition
$\|f\|_{2,\mu}^2 = \|\Pi_V f\|_{2,\mu}^2 + \|f - \Pi_V f\|_{2,\mu}^2$. -/
theorem pythagoras_projOntoBasis {μ : PMF Ω} {m : ℕ} {b : Fin m → Ω → ℝ}
    (hb : IsOrthonormalPMF μ b) (f : Ω → ℝ) :
    expectPMF μ (fun x ↦ f x ^ 2) =
      expectPMF μ (fun x ↦ projOntoBasis μ b f x ^ 2) +
        expectPMF μ (fun x ↦ (f x - projOntoBasis μ b f x) ^ 2) := by
  have horth : innerPMF μ (fun x ↦ f x - projOntoBasis μ b f x) (projOntoBasis μ b f) = 0 := by
    conv_lhs => rw [innerPMF]
    conv_lhs =>
      arg 2
      ext x
      arg 2
      rw [projOntoBasis]
    conv_lhs =>
      arg 2
      ext x
      rw [mul_sum]
    rw [expectPMF_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    have : (fun x ↦ (f x - projOntoBasis μ b f x) * (innerPMF μ f (b i) * b i x)) =
        fun x ↦ innerPMF μ f (b i) * ((f x - projOntoBasis μ b f x) * b i x) := by
      funext x; ring
    rw [this, expectPMF_const_mul]
    have hi := innerPMF_sub_projOntoBasis_eq_zero hb f i
    rw [innerPMF] at hi
    rw [hi, mul_zero]
  have hpt : (fun x ↦ f x ^ 2) = fun x ↦
      projOntoBasis μ b f x ^ 2 +
        (2 * ((f x - projOntoBasis μ b f x) * projOntoBasis μ b f x) +
          (f x - projOntoBasis μ b f x) ^ 2) := by
    funext x; ring
  rw [hpt, expectPMF_add, expectPMF_add, expectPMF_const_mul]
  rw [innerPMF] at horth
  rw [horth, mul_zero, zero_add]

/-- Projection is a contraction in $L^2(\mu)$: $\|\Pi_V f\|_{2,\mu} \le \|f\|_{2,\mu}$. -/
theorem l2NormPMF_projOntoBasis_le {μ : PMF Ω} {m : ℕ} {b : Fin m → Ω → ℝ}
    (hb : IsOrthonormalPMF μ b) (f : Ω → ℝ) :
    l2NormPMF μ (projOntoBasis μ b f) ≤ l2NormPMF μ f := by
  rw [l2NormPMF, l2NormPMF]
  refine Real.sqrt_le_sqrt ?_
  have h := pythagoras_projOntoBasis hb f
  have hnn := expectPMF_nonneg μ (f := fun x ↦ (f x - projOntoBasis μ b f x) ^ 2)
    fun _ ↦ sq_nonneg _
  linarith

/-- Residual projection is a contraction in $L^2(\mu)$:
$\|f - \Pi_V f\|_{2,\mu} \le \|f\|_{2,\mu}$. -/
theorem l2NormPMF_sub_projOntoBasis_le {μ : PMF Ω} {m : ℕ} {b : Fin m → Ω → ℝ}
    (hb : IsOrthonormalPMF μ b) (f : Ω → ℝ) :
    l2NormPMF μ (fun x ↦ f x - projOntoBasis μ b f x) ≤ l2NormPMF μ f := by
  rw [l2NormPMF, l2NormPMF]
  refine Real.sqrt_le_sqrt ?_
  have h := pythagoras_projOntoBasis hb f
  have hnn := expectPMF_nonneg μ (f := fun x ↦ projOntoBasis μ b f x ^ 2)
    fun _ ↦ sq_nonneg _
  linarith

end FiniteExpectation

/-! ### Graph Representation, Fourier Characters, and Random Graph Models -/

section GraphModels

/-- Undirected edges on `Fin n`, represented as ordered pairs `(i, j)` with `i < j`. -/
abbrev Edge (n : ℕ) : Type :=
  { p : Fin n × Fin n // p.1 < p.2 }

/-- An $n$-vertex undirected graph represented by its edge indicator vector
$G \in \{\mathrm{false}, \mathrm{true}\}^{\binom{[n]}{2}}$ (`prelims.tex:88`). -/
abbrev GraphBits (n : ℕ) : Type :=
  Edge n → Bool

/-- Canonical equivalence between `GraphBits n` and `SimpleGraph (Fin n)`. -/
@[expose] noncomputable def graphBitsEquivSimpleGraph (n : ℕ)
  : GraphBits n ≃ SimpleGraph (Fin n) where
  toFun G :=
    { Adj := fun i j ↦
        if h : i < j then G ⟨(i, j), h⟩ = true
        else if h' : j < i then G ⟨(j, i), h'⟩ = true
        else False
      symm := ⟨fun i j hij ↦ by
        by_cases h1 : i < j
        · have h2 : ¬(j < i) := not_lt.mpr h1.le
          simpa [h1, h2] using hij
        · by_cases h2 : j < i
          · simpa [h1, h2] using hij
          · simp [h1, h2] at hij⟩
      loopless := ⟨fun i h ↦ by simp at h⟩ }
  invFun G := fun e ↦ by
    classical
    exact decide (G.Adj e.1.1 e.1.2)
  left_inv G := by
    funext e
    classical
    have hlt : e.1.1 < e.1.2 := e.2
    simp [hlt]
  right_inv G := by
    classical
    ext i j
    by_cases h1 : i < j
    · simp [h1]
    · by_cases h2 : j < i
      · simp [h1, h2, G.adj_comm]
      · have hij : i = j := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        subst hij
        simp

/-- Row-major `n * n` dense adjacency bitstring encoding of an $n$-vertex graph. -/
@[expose] def encodeGraphBits (n : ℕ) (G : GraphBits n) : List Bool :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).map fun j ↦
      if h : i < j then G ⟨(i, j), h⟩
      else if h' : j < i then G ⟨(j, i), h'⟩
      else false

/-- Row-major flat-map formula for `encodeGraphBits`. -/
theorem encodeGraphBits_eq_flatMap (n : ℕ) (G : GraphBits n) :
    encodeGraphBits n G =
      (List.finRange n).flatMap fun i ↦
        (List.finRange n).map fun j ↦
          if h : i < j then G ⟨(i, j), h⟩
          else if h' : j < i then G ⟨(j, i), h'⟩
          else false :=
  rfl

/-- Length of `encodeGraphBits n G` is `n * n`. -/
theorem length_encodeGraphBits (n : ℕ) (G : GraphBits n) :
    (encodeGraphBits n G).length = n * n := by
  simp [encodeGraphBits, List.length_flatMap]

/-- Decode a row-major `n * n` adjacency bitstring into `GraphBits n` (reading upper triangle). -/
@[expose] def decodeGraphBits (n : ℕ) (bits : List Bool) : GraphBits n :=
  fun e ↦ bits.getD (e.1.1.val * n + e.1.2.val) false

/-- Entry lookup formula for `decodeGraphBits`. -/
theorem decodeGraphBits_eq_getD (n : ℕ) (bits : List Bool) (e : Edge n) :
    decodeGraphBits n bits e = bits.getD (e.1.1.val * n + e.1.2.val) false :=
  rfl

/-- `decodeGraphBits n` is a left inverse to `encodeGraphBits n`. -/
theorem decodeGraphBits_encodeGraphBits (n : ℕ) (G : GraphBits n) :
    decodeGraphBits n (encodeGraphBits n G) = G := by
  funext ⟨⟨i, j⟩, hij⟩
  simp only [decodeGraphBits]
  rw [List.getD_eq_getElem?_getD]
  have hflat : ∀ (m : ℕ) (f : Fin m → List Bool) (hf : ∀ u, (f u).length = n),
      ∀ (u : Fin m) (v : Fin n),
        ((List.finRange m).flatMap f)[u.val * n + v.val]? =
          some ((f u)[v.val]'(by rw [hf u]; exact v.isLt)) := by
    intro m
    induction m with
    | zero => intro _ _ u; exact Fin.elim0 u
    | succ m ih =>
      intro f hf u v
      rw [List.finRange_succ, List.flatMap_cons]
      cases u using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by rw [hf 0]; exact v.isLt),
          List.getElem?_eq_getElem (by rw [hf 0]; exact v.isLt)]
      | succ u' =>
        simp only [Fin.val_succ, Nat.add_mul, one_mul]
        rw [List.getElem?_append_right (by rw [hf 0]; omega)]
        have hsub : u'.val * n + n + v.val - (f 0).length = u'.val * n + v.val := by
          rw [hf 0]; omega
        rw [hsub, List.flatMap_map]
        exact ih (fun x ↦ f x.succ) (fun x ↦ hf x.succ) u' v
  have h1 := hflat n (fun u ↦ (List.finRange n).map fun v ↦
      if h : u < v then G ⟨(u, v), h⟩
      else if h' : v < u then G ⟨(v, u), h'⟩
      else false) (fun u ↦ by simp) i j
  rw [encodeGraphBits, h1]
  simp [hij]

/-- Graph encoding as a Lean embedding `GraphBits n ↪ List Bool`. -/
@[expose] def encGraphBits (n : ℕ) : GraphBits n ↪ List Bool :=
  ⟨encodeGraphBits n, Function.LeftInverse.injective (decodeGraphBits_encodeGraphBits n)⟩

/-- Cardinality of `Edge n` equals `n.choose 2`. -/
theorem card_edge (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  classical
  cases n with
  | zero =>
    simp [Fintype.card_eq_zero]
  | succ n =>
    have hcard :
        Fintype.card (Edge (n + 1)) =
          #(Finset.univ.powersetCard 2 : Finset (Finset (Fin (n + 1)))) := by
      rw [Fintype.card_of_subtype
        (s := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2)
        (fun _ ↦ by simp)]
      refine Finset.card_nbij'
        (fun p ↦ ({p.1, p.2} : Finset (Fin (n + 1))))
        (fun s ↦ if h : s.card = 2 then
          let a := s.min' (Finset.card_pos.mp (by omega))
          let b := s.max' (Finset.card_pos.mp (by omega))
          (a, b) else (0, 0))
        ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hp
        exact mem_coe.mpr (mem_powersetCard.mpr ⟨subset_univ _, card_pair hp.ne⟩)
      · intro s hs
        obtain ⟨_, hcard2⟩ := mem_powersetCard.mp (mem_coe.mp hs)
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        simp only [hcard2, ↓reduceDIte, mem_coe, mem_filter, mem_univ, true_and]
        have hle : s.min' hne ≤ s.max' hne := Finset.min'_le s _ (Finset.max'_mem s hne)
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hsub : s ⊆ {s.min' hne} := fun x hx ↦ by
          rw [mem_singleton]
          exact le_antisymm ((Finset.le_max' s x hx).trans_eq heq.symm) (Finset.min'_le s x hx)
        have := Finset.card_le_card hsub
        simp [hcard2] at this
      · intro p hp
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hp
        have hpair : ({p.1, p.2} : Finset (Fin (n + 1))).card = 2 := card_pair hp.ne
        simp only [hpair, ↓reduceDIte]
        refine Prod.ext ?_ ?_
        · exact le_antisymm (Finset.min'_le _ _ (by simp))
            (Finset.le_min' ({p.1, p.2} : Finset (Fin (n + 1))) (by simp) p.1 fun y hy ↦ by
              rcases mem_insert.mp hy with rfl | hy'
              · exact le_rfl
              · rw [mem_singleton.mp hy']; exact hp.le)
        · exact le_antisymm
            (Finset.max'_le ({p.1, p.2} : Finset (Fin (n + 1))) (by simp) p.2 fun y hy ↦ by
              rcases mem_insert.mp hy with rfl | hy'
              · exact hp.le
              · rw [mem_singleton.mp hy'])
            (Finset.le_max' _ _ (by simp))
      · intro s hs
        obtain ⟨_, hcard2⟩ := mem_powersetCard.mp (mem_coe.mp hs)
        have hne : s.Nonempty := Finset.card_pos.mp (by omega)
        simp only [hcard2, ↓reduceDIte]
        have hne_mm : s.min' hne ≠ s.max' hne := by
          intro heq
          have hsub : s ⊆ {s.min' hne} := fun x hx ↦ by
            rw [mem_singleton]
            exact le_antisymm ((Finset.le_max' s x hx).trans_eq heq.symm) (Finset.min'_le s x hx)
          have := Finset.card_le_card hsub
          simp [hcard2] at this
        have hsub : ({s.min' hne, s.max' hne} : Finset (Fin (n + 1))) ⊆ s := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx'
          · exact Finset.min'_mem s hne
          · rw [mem_singleton.mp hx']; exact Finset.max'_mem s hne
        have hpair : ({s.min' hne, s.max' hne} : Finset (Fin (n + 1))).card = 2 := card_pair hne_mm
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [hcard, card_powersetCard, card_univ, Fintype.card_fin]

/-- Predicate asserting that `G` contains a clique of size at least `k`. -/
@[expose] def hasCliqueOfSize (n : ℕ) (G : GraphBits n) (k : ℕ) : Prop :=
  ∃ S : Finset (Fin n), k ≤ S.card ∧
    ∀ i ∈ S, ∀ j ∈ S, (h : i < j) → G ⟨(i, j), h⟩ = true

/-- Bridge to Mathlib's `SimpleGraph.IsNClique`: `hasCliqueOfSize n G k` iff the corresponding
`SimpleGraph (Fin n)` has a `k`-clique. -/
theorem hasCliqueOfSize_iff_exists_isNClique (n : ℕ) (G : GraphBits n) (k : ℕ) :
    hasCliqueOfSize n G k ↔
      ∃ S : Finset (Fin n), (graphBitsEquivSimpleGraph n G).IsNClique k S := by
  constructor
  · rintro ⟨S, hcard, hcl⟩
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨T, ?_, hTcard⟩
    intro i hi j hj hij
    have hiS : i ∈ S := hTS (Finset.mem_coe.mp hi)
    have hjS : j ∈ S := hTS (Finset.mem_coe.mp hj)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp [graphBitsEquivSimpleGraph, hlt, hcl i hiS j hjS hlt]
    · have hnot : ¬(i < j) := not_lt.mpr hgt.le
      simp [graphBitsEquivSimpleGraph, hnot, hgt, hcl j hjS i hiS hgt]
  · rintro ⟨S, hcl, hcard⟩
    refine ⟨S, hcard.ge, fun i hi j hj hij ↦ ?_⟩
    have hadj := hcl (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij.ne
    simpa [graphBitsEquivSimpleGraph, hij] using hadj

/-- Fourier character $\chi_S(G) = \prod_{e \in S} G_e$ on $\{\pm 1\}^{\binom{[n]}{2}}$
(`planted_clique.tex:37`). -/
@[expose] def graphChi (n : ℕ) (S : Finset (Edge n)) (G : GraphBits n) : ℝ :=
  ∏ e ∈ S, signOfBool (G e)

/-- Product formula for `graphChi`. -/
theorem graphChi_eq_prod (n : ℕ) (S : Finset (Edge n)) (G : GraphBits n) :
    graphChi n S G = ∏ e ∈ S, signOfBool (G e) :=
  rfl

/-- Relation to `Cslib.BitString.chi`: `graphChi n S G = (-1)^|S| * chi ℝ S G`. -/
theorem graphChi_eq_neg_one_pow_mul_chi (n : ℕ) (S : Finset (Edge n)) (G : GraphBits n) :
    graphChi n S G = (-1 : ℝ) ^ S.card * Cslib.BitString.chi ℝ S G := by
  rw [graphChi, Cslib.BitString.chi_eq_prod_signVal, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  cases G e <;> simp [signOfBool, Cslib.BitString.signVal]

/-- `graphChi` of the empty set is the constant `1`. -/
@[simp]
theorem graphChi_empty (n : ℕ) (G : GraphBits n) : graphChi n ∅ G = 1 :=
  prod_empty

/-- `graphChi` squares to `1`. -/
@[simp]
theorem graphChi_mul_self (n : ℕ) (S : Finset (Edge n)) (G : GraphBits n) :
    graphChi n S G * graphChi n S G = 1 := by
  rw [graphChi, ← prod_mul_distrib]
  exact prod_eq_one fun e _ ↦ signOfBool_mul_self (G e)

/-- Set of vertices $V(S) \subseteq [n]$ incident to at least one edge in $S$
(`planted_clique.tex:37`). -/
@[expose] def edgeVertices (n : ℕ) (S : Finset (Edge n)) : Finset (Fin n) :=
  S.biUnion fun e ↦ {e.1.1, e.1.2}

/-- BiUnion formula for `edgeVertices`. -/
theorem edgeVertices_eq_biUnion (n : ℕ) (S : Finset (Edge n)) :
    edgeVertices n S = S.biUnion fun e ↦ {e.1.1, e.1.2} :=
  rfl

/-- Membership characterization for `edgeVertices`. -/
theorem mem_edgeVertices_iff {n : ℕ} {S : Finset (Edge n)} {v : Fin n} :
    v ∈ edgeVertices n S ↔ ∃ e ∈ S, v = e.1.1 ∨ v = e.1.2 := by
  simp [edgeVertices]

/-- Every edge in $S$ has both endpoints in $V(S)$. -/
theorem endpoints_mem_edgeVertices {n : ℕ} {S : Finset (Edge n)} {e : Edge n} (he : e ∈ S) :
    e.1.1 ∈ edgeVertices n S ∧ e.1.2 ∈ edgeVertices n S :=
  ⟨mem_edgeVertices_iff.mpr ⟨e, he, Or.inl rfl⟩,
    mem_edgeVertices_iff.mpr ⟨e, he, Or.inr rfl⟩⟩

/-- Subspace $\mathcal{F}_{\le d}$ of real-valued graph functions of degree at most $d$
(`intro.tex:67`, `prelims.tex:62`). -/
@[expose] def lowDegreeGraphs (n d : ℕ) : Submodule ℝ (GraphBits n → ℝ) :=
  Submodule.span ℝ (graphChi n '' {S : Finset (Edge n) | S.card ≤ d})

/-- Span characterization of `lowDegreeGraphs`. -/
theorem lowDegreeGraphs_eq_span (n d : ℕ) :
    lowDegreeGraphs n d = Submodule.span ℝ (graphChi n '' {S : Finset (Edge n) | S.card ≤ d}) :=
  rfl

/-- `lowDegreeGraphs n d` coincides with `Cslib.BitString.lowDegree ℝ (Edge n) d`. -/
theorem lowDegreeGraphs_eq_lowDegree (n d : ℕ) :
    lowDegreeGraphs n d = Cslib.BitString.lowDegree ℝ (Edge n) d := by
  refine le_antisymm ?_ ?_
  · rw [lowDegreeGraphs, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    have hprod : graphChi n S = ∏ e ∈ S, (fun G : GraphBits n ↦ signOfBool (G e)) := by
      funext G; simp [graphChi]
    rw [hprod]
    have hdeg1 (e : Edge n) :
        (fun G : GraphBits n ↦ signOfBool (G e)) ∈ Cslib.BitString.lowDegree ℝ (Edge n) 1 := by
      have hlin : (fun G : GraphBits n ↦ signOfBool (G e)) =
          (2 : ℝ) • (fun G ↦ Cslib.BitString.bitVal ℝ (G e)) - 1 := by
        funext G
        cases hGe : G e <;>
          simp only [hGe, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
            signOfBool, Cslib.BitString.bitVal, ↓reduceIte, Bool.false_eq_true] <;>
          norm_num
      rw [hlin]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Cslib.BitString.bitVal_mem_lowDegree e))
        (Cslib.BitString.one_mem_lowDegree 1)
    exact Cslib.BitString.lowDegree_mono (by simpa using hS)
      (Cslib.BitString.prod_mem_lowDegree S fun e _ ↦ hdeg1 e)
  · rw [Cslib.BitString.lowDegree, Submodule.span_le]
    rintro _ ⟨S, hS, rfl⟩
    have hmon : Cslib.BitString.monomial ℝ S =
        ∏ e ∈ S, (fun G : GraphBits n ↦ ((1 : ℝ) / 2) * (1 + signOfBool (G e))) := by
      funext G
      simp only [Cslib.BitString.monomial, Finset.prod_apply]
      refine prod_congr rfl fun e _ ↦ ?_
      cases G e <;>
        simp only [Cslib.BitString.bitVal, signOfBool, ↓reduceIte, Bool.false_eq_true] <;>
        norm_num
    rw [hmon]
    have hmul : ∀ T : Finset (Edge n),
        (∏ e ∈ T, fun G : GraphBits n ↦ ((1 : ℝ) / 2) * (1 + signOfBool (G e))) ∈
          lowDegreeGraphs n T.card := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        rw [prod_empty, card_empty]
        refine Submodule.subset_span ⟨∅, ?_, funext fun G ↦ by simp⟩
        simp
      | insert a T ha ih =>
        rw [prod_insert ha, card_insert_of_notMem ha]
        have hstep : ∀ f ∈ lowDegreeGraphs n T.card,
            (fun G ↦ ((1 : ℝ) / 2) * (1 + signOfBool (G a)) * f G) ∈
              lowDegreeGraphs n (T.card + 1) := by
          intro f hf
          induction hf using Submodule.span_induction with
          | mem g hg =>
            obtain ⟨U, hU, rfl⟩ := hg
            have h1 : graphChi n U ∈ lowDegreeGraphs n (T.card + 1) :=
              Submodule.subset_span ⟨U, hU.trans (Nat.le_succ _), rfl⟩
            have h2 : (fun G ↦ signOfBool (G a) * graphChi n U G) ∈
                lowDegreeGraphs n (T.card + 1) := by
              by_cases haU : a ∈ U
              · have heq : (fun G ↦ signOfBool (G a) * graphChi n U G) =
                    graphChi n (U.erase a) := by
                  funext G
                  rw [graphChi, ← mul_prod_erase U _ haU, ← mul_assoc, signOfBool_mul_self,
                    one_mul, graphChi]
                rw [heq]
                exact Submodule.subset_span ⟨U.erase a,
                  (card_erase_le.trans hU).trans (Nat.le_succ _), rfl⟩
              · have heq : (fun G ↦ signOfBool (G a) * graphChi n U G) =
                    graphChi n (insert a U) := by
                  funext G
                  rw [graphChi, graphChi, prod_insert haU]
                rw [heq]
                refine Submodule.subset_span ⟨insert a U, ?_, rfl⟩
                change (insert a U).card ≤ T.card + 1
                rw [card_insert_of_notMem haU]
                exact Nat.add_le_add_right hU 1
            have hlin : (fun G ↦ (1 : ℝ) / 2 * (1 + signOfBool (G a)) * graphChi n U G) =
                ((1 : ℝ) / 2) • graphChi n U +
                  ((1 : ℝ) / 2) • (fun G ↦ signOfBool (G a) * graphChi n U G) := by
              funext G; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hlin]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
          | zero =>
            have h0 : (fun G : GraphBits n ↦ (1 : ℝ) / 2 * (1 +
              signOfBool (G a)) * (0 : GraphBits n → ℝ) G) = 0 := by
              funext G; simp
            rw [h0]
            exact Submodule.zero_mem _
          | add g₁ g₂ _ _ hg₁ hg₂ =>
            have : (fun G ↦ (1 : ℝ) / 2 * (1 + signOfBool (G a)) * (g₁ + g₂) G) =
                (fun G ↦ (1 : ℝ) / 2 * (1 + signOfBool (G a)) * g₁ G) +
                  (fun G ↦ (1 : ℝ) / 2 * (1 + signOfBool (G a)) * g₂ G) := by
              funext G; simp only [Pi.add_apply]; ring
            rw [this]
            exact Submodule.add_mem _ hg₁ hg₂
          | smul c g _ hg =>
            have : (fun G ↦ (1 : ℝ) / 2 * (1 + signOfBool (G a)) * (c • g) G) =
                c • (fun G ↦ (1 : ℝ) / 2 * (1 + signOfBool (G a)) * g G) := by
              funext G; simp only [Pi.smul_apply, smul_eq_mul]; ring
            rw [this]
            exact Submodule.smul_mem _ _ hg
        exact hstep _ ih
    have hmono : lowDegreeGraphs n S.card ≤ lowDegreeGraphs n d :=
      Submodule.span_mono (Set.image_mono fun U (hU : U.card ≤ S.card) ↦ hU.trans hS)
    exact hmono (hmul S)

/-- Action of a vertex permutation $\pi \in S_n$ on an undirected edge. -/
@[expose] def permuteEdge {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  if h : π e.1.1 < π e.1.2 then ⟨(π e.1.1, π e.1.2), h⟩
  else ⟨(π e.1.2, π e.1.1), lt_of_le_of_ne (not_lt.mp h) (π.injective.ne e.2.ne.symm)⟩

/-- Ordered-endpoint formula for `permuteEdge`. -/
theorem permuteEdge_eq_ite {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Edge n) :
    permuteEdge π e =
      if h : π e.1.1 < π e.1.2 then ⟨(π e.1.1, π e.1.2), h⟩
      else ⟨(π e.1.2, π e.1.1), lt_of_le_of_ne (not_lt.mp h) (π.injective.ne e.2.ne.symm)⟩ :=
  rfl

/-- `permuteEdge π` is a bijection on `Edge n`, with inverse `permuteEdge π⁻¹`. -/
theorem permuteEdge_symm {n : ℕ} (π : Equiv.Perm (Fin n)) (e : Edge n) :
    permuteEdge π⁻¹ (permuteEdge π e) = e := by
  unfold permuteEdge
  split_ifs with h1 h2 h3
  · ext <;> simp
  · exfalso; exact h2 (by simpa using e.2)
  · exfalso; exact absurd (by simpa using h3 : e.1.2 < e.1.1) (not_lt.mpr e.2.le)
  · ext <;> simp

/-- `permuteEdge π` as an equivalence on `Edge n`. -/
@[expose] def permuteEdgeEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Edge n) where
  toFun := permuteEdge π
  invFun := permuteEdge π⁻¹
  left_inv := permuteEdge_symm π
  right_inv e := by simpa using permuteEdge_symm π⁻¹ e

/-- Action of $\pi \in S_n$ on graphs:
$(\pi \cdot G)_{\{i,j\}} = G_{\{\pi^{-1}(i), \pi^{-1}(j)\}}$. -/
@[expose] def permuteGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : GraphBits n) : GraphBits n :=
  fun e ↦ G (permuteEdge π⁻¹ e)

/-- Entry formula for `permuteGraph`. -/
theorem permuteGraph_eq_comp {n : ℕ} (π : Equiv.Perm (Fin n)) (G : GraphBits n) (e : Edge n) :
    permuteGraph π G e = G (permuteEdge π⁻¹ e) :=
  rfl

/-- `permuteGraph π` is a bijection on `GraphBits n`. -/
@[expose] def permuteGraphEquiv {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (GraphBits n) where
  toFun := permuteGraph π
  invFun := permuteGraph π⁻¹
  left_inv G := by
    funext e
    simp [permuteGraph, permuteEdge_symm]
  right_inv G := by
    funext e
    simp only [permuteGraph, inv_inv]
    have h := permuteEdge_symm π⁻¹ e
    simp only [inv_inv] at h
    rw [h]

/-- Action of `permuteGraphEquiv` coincides with `permuteGraph`. -/
theorem permuteGraphEquiv_eq_permuteGraph {n : ℕ} (π : Equiv.Perm (Fin n)) (G : GraphBits n) :
    permuteGraphEquiv π G = permuteGraph π G :=
  rfl

/-- Action of $\pi \in S_n$ on vertex bit-vectors: $(\pi \cdot x)_i = x_{\pi^{-1}(i)}$. -/
@[expose] def permuteVec {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ x (π⁻¹ i)

/-- Entry formula for `permuteVec`. -/
theorem permuteVec_eq_comp {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool) (i : Fin n) :
    permuteVec π x i = x (π⁻¹ i) :=
  rfl

/-- A graph function is $S_n$-symmetric if it is invariant under vertex permutations. -/
@[expose] def IsVertexSymmetric {n : ℕ} (f : GraphBits n → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (G : GraphBits n), f (permuteGraph π G) = f G

/-- A function on `{0, 1}^m` is $S_m$-symmetric if it is invariant under coordinate permutations. -/
@[expose] def IsCoordSymmetric {m : ℕ} (f : (Fin m → Bool) → ℝ) : Prop :=
  ∀ (π : Equiv.Perm (Fin m)) (x : Fin m → Bool), f (fun i ↦ x (π i)) = f x

/-- Bernoulli distribution $\mathrm{Ber}(q)$ on `Bool` (`true` with prob $q$, `false` with
prob $1 - q$) (`prelims.tex:25`). -/
@[expose] noncomputable def bernoulliPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q), by
    have hsum : (∑ b : Bool, if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)]
      norm_num
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Product Bernoulli distribution $\mathrm{Ber}(q)^{\otimes n}$ on `Fin n → Bool`. -/
@[expose] noncomputable def bernoulliPi (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (Fin n →
  Bool) :=
  ⟨fun x ↦ ENNReal.ofReal (Cslib.BitString.bernoulliWeight q x), by
    have hnn (x : Fin n → Bool) : 0 ≤ Cslib.BitString.bernoulliWeight q x :=
      prod_nonneg fun i _ ↦ by split_ifs <;> linarith
    have hsum : (∑ x : Fin n → Bool, ENNReal.ofReal (Cslib.BitString.bernoulliWeight q x)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnn x]
      have h1 : ∑ x : Fin n → Bool, Cslib.BitString.bernoulliWeight q x = 1 := by
        simpa [Cslib.BitString.bernoulliAverage] using
          Cslib.BitString.bernoulliAverage_const (ι := Fin n) q 1
      rw [h1, ENNReal.ofReal_one]
    rw [← hsum]
    exact hasSum_fintype _⟩

/-- Real probability mass of `bernoulliPi` equals `Cslib.BitString.bernoulliWeight`. -/
theorem bernoulliPi_toReal {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : Fin n → Bool) :
    (bernoulliPi n q hq0 hq1 x).toReal = Cslib.BitString.bernoulliWeight q x := by
  have hnn : 0 ≤ Cslib.BitString.bernoulliWeight q x :=
    prod_nonneg fun i _ ↦ by split_ifs <;> linarith
  exact ENNReal.toReal_ofReal hnn

/-- Expectation under `bernoulliPi` coincides with `Cslib.BitString.bernoulliAverage`. -/
theorem expectPMF_bernoulliPi {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : (Fin n → Bool) → ℝ) :
    expectPMF (bernoulliPi n q hq0 hq1) f = Cslib.BitString.bernoulliAverage q f := by
  simp only [expectPMF, bernoulliPi_toReal, Cslib.BitString.bernoulliAverage]

/-- Erdős–Rényi random graph distribution $G(n, 1/2)$ (`prelims.tex:91`). -/
@[expose] noncomputable def erdosRenyi (n : ℕ) : PMF (GraphBits n) :=
  PMF.uniformOfFintype (GraphBits n)

/-- Uniform-PMF characterization of `erdosRenyi`. -/
theorem erdosRenyi_eq_uniform (n : ℕ) : erdosRenyi n = PMF.uniformOfFintype (GraphBits n) :=
  rfl

/-- Plant a clique on the support of vertex indicator `x` inside graph `G` (`prelims.tex:94`). -/
@[expose] def plantClique {n : ℕ} (x : Fin n → Bool) (G : GraphBits n) : GraphBits n :=
  fun e ↦ G e || (x e.1.1 && x e.1.2)

/-- Edge formula for `plantClique`. -/
theorem plantClique_eq_or {n : ℕ} (x : Fin n → Bool) (G : GraphBits n) (e : Edge n) :
    plantClique x G e = (G e || (x e.1.1 && x e.1.2)) :=
  rfl

/-- Binomial planted clique distribution with vertex inclusion probability $q \in [0, 1]$
(`prelims.tex:91-97`). -/
@[expose] noncomputable def plantedClique (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    PMF (GraphBits n) :=
  (bernoulliPi n q hq0 hq1).bind fun x ↦ (erdosRenyi n).map (plantClique x)

/-- Bind characterization of `plantedClique`. -/
theorem plantedClique_eq_bind (n : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    plantedClique n q hq0 hq1 =
      (bernoulliPi n q hq0 hq1).bind fun x ↦ (erdosRenyi n).map (plantClique x) :=
  rfl

/-- Binomial-$k$ planted clique distribution $G(n, 1/2, k)$ with vertex probability
$\mathrm{clamp}_{[0,1]}(k / n)$ (`prelims.tex:91-97`). -/
@[expose] noncomputable def plantedCliqueK (n : ℕ) (k : ℝ) : PMF (GraphBits n) :=
  plantedClique n (max 0 (min 1 (k / n))) (le_max_left _ _)
    (max_le zero_le_one (min_le_left _ _))

/-- When $0 \le k \le n$ and $n > 0$, `plantedCliqueK n k` equals `plantedClique n (k / n)`. -/
theorem plantedCliqueK_eq {n : ℕ} {k : ℝ} (hn : 0 < n) (hk0 : 0 ≤ k) (hkn : k ≤ n) :
    plantedCliqueK n k = plantedClique n (k / n) (div_nonneg hk0 (Nat.cast_nonneg n))
      ((div_le_one (Nat.cast_pos.mpr hn)).mpr hkn) := by
  have hq0 : 0 ≤ k / n := div_nonneg hk0 (Nat.cast_nonneg n)
  have hq1 : k / n ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr hkn
  have hclamp : max 0 (min 1 (k / n)) = k / n := by
    rw [min_eq_right hq1, max_eq_right hq0]
  unfold plantedCliqueK
  simp_rw [hclamp]

/-- Vertex-resampling Markov chain $M_p$ with retention probability $p \in [0, 1]$
(`planted_clique.tex:22-26`). -/
@[expose] noncomputable def vertexResample (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MarkovChain (GraphBits n) where
  step G :=
    (bernoulliPi n p hp0 hp1).bind fun z ↦
      (erdosRenyi n).map fun R e ↦ if z e.1.1 && z e.1.2 then G e else R e

/-- Transition-kernel formula for `vertexResample`. -/
theorem vertexResample_step_eq (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (G : GraphBits n) :
    (vertexResample n p hp0 hp1).step G =
      (bernoulliPi n p hp0 hp1).bind fun z ↦
        (erdosRenyi n).map fun R e ↦ if z e.1.1 && z e.1.2 then G e else R e :=
  rfl

/-- Random vertex-permutation Markov chain on $n$-vertex graphs. -/
@[expose] noncomputable def permuteChain (n : ℕ) : MarkovChain (GraphBits n) where
  step G := (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ permuteGraph π G

/-- Transition-kernel formula for `permuteChain`. -/
theorem permuteChain_step_eq (n : ℕ) (G : GraphBits n) :
    (permuteChain n).step G =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun π ↦ permuteGraph π G :=
  rfl

/-- Permuted Vertex Resampling Markov Chain $M^{\mathrm{sym}}_p$ with noise rate $1 - p$
(`anti.tex:6-17`). -/
@[expose] noncomputable def permutedVertexResample (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MarkovChain (GraphBits n) :=
  permuteChain n * vertexResample n p hp0 hp1

/-- Product-chain characterization of `permutedVertexResample`. -/
theorem permutedVertexResample_eq_mul (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    permutedVertexResample n p hp0 hp1 = permuteChain n * vertexResample n p hp0 hp1 :=
  rfl

/-- Semantic evaluation of a uniform PPT distinguisher on an encoded $n$-vertex graph. -/
@[expose] noncomputable def runDistinguisher (A : Cslib.Crypto.Distinguisher) (n : ℕ)
    (G : GraphBits n) : PMF Bool :=
  Cslib.ProbComp.eval (A n (encodeGraphBits n G))

/-- Evaluation formula for `runDistinguisher`. -/
theorem runDistinguisher_eq_eval (A : Cslib.Crypto.Distinguisher) (n : ℕ) (G : GraphBits n) :
    runDistinguisher A n G = Cslib.ProbComp.eval (A n (encodeGraphBits n G)) :=
  rfl

/-- **Planted Clique Hypothesis** (canonical open conjecture; Jerrum 1992, Kučera 1995;
`conj:planted`, `intro.tex:18-21`): for every $\alpha \in (0, 1/2)$ with $k = n^{1/2-\alpha}$ and
every uniform strict PPT distinguisher $A$,
$\mathrm{Adv}^{(G(n,1/2,k), G(n,1/2))}(A) \le 1/4$ for all sufficiently large $n$. -/
@[expose] def PlantedCliqueConjecture : Prop :=
  ∀ (α : ℝ), 0 < α → α < 1 / 2 →
  ∀ (A : Cslib.Crypto.Distinguisher),
    Cslib.Probability.IsPPT Turing.MultiTapeTM.encBool A →
  ∀ᶠ n : ℕ in atTop,
    algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
      (runDistinguisher A n) ≤ 1 / 4

/-- Characterization of `PlantedCliqueConjecture`. -/
theorem plantedCliqueConjecture_iff :
    PlantedCliqueConjecture ↔
      ∀ (α : ℝ), 0 < α → α < 1 / 2 →
      ∀ (A : Cslib.Crypto.Distinguisher),
        Cslib.Probability.IsPPT Turing.MultiTapeTM.encBool A →
      ∀ᶠ n : ℕ in atTop,
        algAdv (plantedCliqueK n ((n : ℝ) ^ ((1 : ℝ) / 2 - α))) (erdosRenyi n)
          (runDistinguisher A n) ≤ 1 / 4 :=
  Iff.rfl

end GraphModels

end Papers.arxiv_2505_01990
