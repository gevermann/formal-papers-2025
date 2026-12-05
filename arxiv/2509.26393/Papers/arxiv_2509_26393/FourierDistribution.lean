module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Skorski, Francisco-Javier Soto, Onur
   Günlü, "Exact Bias of Linear TRNG Correctors -- Spectral Approach", arXiv:2509.26393 (v2),
   https://arxiv.org/abs/2509.26393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.BooleanFourier
public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Concentration.EmpiricalPMF
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Fourier Analysis and Output Distributions of Linear TRNG Correctors

This module formalizes the binary Fourier-analytic framework and exact output distribution formulas
for linear True Random Number Generator (TRNG) correctors $Y = G \cdot X$ over $\mathbb{F}_2$
(`arXiv:2509.26393v2`, `ISITmain.tex`):

1. **Binary sign characters, expectation, and independent Bernoulli sources**: `bitSign`,
   expectation helpers for `ProbabilityTheory.pmfExpect`, `bitBias`, `PMF.uniformFintype`,
   `bernZMod2PMF`, `indepBernoulliPMF`, `iidBernoulliPMF`, and `outputDist`.
2. **Parity characters, Walsh–Fourier transform, and $\ell_1/\ell_2/\ell_\infty$ norms**:
   `parityChar`, `bitsFourierCoeff`, `bitsFourier_inversion`, `bitsFourier_parseval`, `l1Norm`,
   `l2NormSq`, `l2Norm`, and bridges to `ProbabilityTheory.finTvDist`,
   `Computability.statisticalDistance`, and `MeasureTheory.tvDist`.
3. **Isometry, general output distribution, and independent-coin polynomial formula**:
   `distance_isometry`, `output_dist_eq_sum_exp`, `output_dist_eq_sum_bias`, `dist_iid`, and
   `sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy`.

## Main declarations

* `Papers.«arxiv-2509.26393».bitSign`, `Papers.«arxiv-2509.26393».pmfExpect_const`,
  `Papers.«arxiv-2509.26393».pmfExpect_add`, `Papers.«arxiv-2509.26393».pmfExpect_mul_const`,
  `Papers.«arxiv-2509.26393».pmfExpect_const_mul`, `Papers.«arxiv-2509.26393».pmfExpect_map`,
  `Papers.«arxiv-2509.26393».bitBias`,
  `Papers.«arxiv-2509.26393».toReal_uniformFintype_bits_apply`,
  `Papers.«arxiv-2509.26393».bernZMod2PMF`, `Papers.«arxiv-2509.26393».indepBernoulliPMF`,
  `Papers.«arxiv-2509.26393».iidBernoulliPMF`, `Papers.«arxiv-2509.26393».correctorMap`,
  `Papers.«arxiv-2509.26393».outputDist`, `Papers.«arxiv-2509.26393».rowCombo`,
  `Papers.«arxiv-2509.26393».parityChar`, `Papers.«arxiv-2509.26393».bitsFourierCoeff`.
* `Papers.«arxiv-2509.26393».l1Norm`, `Papers.«arxiv-2509.26393».l2NormSq`,
  `Papers.«arxiv-2509.26393».l2Norm`, `Papers.«arxiv-2509.26393».distance_isometry`,
  `Papers.«arxiv-2509.26393».output_dist_eq_sum_exp`,
  `Papers.«arxiv-2509.26393».output_dist_eq_sum_bias`,
  `Papers.«arxiv-2509.26393».pmfExpect_bitSign_dotProduct_indepBernoulliPMF`,
  `Papers.«arxiv-2509.26393».bitsFourierCoeff_outputDist_indepBernoulli`,
  `Papers.«arxiv-2509.26393».dist_iid`,
  `Papers.«arxiv-2509.26393».sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy`.

## Source correspondence

Source: `arXiv:2509.26393v2` (`ISITmain.tex`, *Exact Bias of Linear TRNG Correctors: Spectral
Approach*):
- Section 3 (`Preliminaries`, Proposition 1): `bitSign`, `bitBias`, `rowCombo`, `parityChar`,
  `bitsFourierCoeff`, `bitsFourier_inversion`, `bitsFourier_parseval`, and
  `distance_isometry`.
- Section 4.1 (Theorem 2, Corollary 1): `output_dist_eq_sum_exp`,
  `output_dist_eq_sum_bias`, `dist_iid`, and `bitsFourierCoeff_outputDist_indepBernoulli`.
-/

public section

namespace Papers.arxiv_2509_26393

open Matrix
open scoped BigOperators ENNReal

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

private lemma sum_zmod2_eq_add (f : ZMod 2 → ℝ) :
    ∑ b : ZMod 2, f b = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-! ### Binary Sign Character, Expectation, and Bias -/

section BiasAndDistributions

/-- The $\pm 1$ additive-to-multiplicative character $(-1)^z$ on $\mathbb{F}_2$, mapping
$0 \mapsto 1$ and $1 \mapsto -1$. -/
def bitSign (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

/-- Definitional unfolding of `bitSign`. -/
lemma bitSign_def (z : ZMod 2) : bitSign z = if z = 0 then 1 else -1 := by rfl

@[simp, grind =]
lemma bitSign_zero : bitSign 0 = 1 := by rfl

@[simp, grind =]
lemma bitSign_one : bitSign 1 = -1 := by
  rw [bitSign_def, ite_eq_right (by decide)]

/-- Addition in $\mathbb{F}_2$ maps to multiplication under `bitSign`. -/
@[simp]
lemma bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [h2]

/-- Self-product of `bitSign` equals `1`. -/
@[simp]
lemma bitSign_mul_self (z : ZMod 2) : bitSign z * bitSign z = 1 := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> norm_num

/-- Square of `bitSign` equals `1`. -/
@[simp]
lemma bitSign_sq (z : ZMod 2) : (bitSign z) ^ 2 = 1 := by
  rw [sq, bitSign_mul_self]

/-- Absolute value of `bitSign` equals `1`. -/
@[simp]
lemma abs_bitSign (z : ZMod 2) : |bitSign z| = 1 := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl <;> norm_num

/-- Power-of-`-1` formula `bitSign z = (-1 : ℝ) ^ z.val`. -/
lemma bitSign_eq_pow_val (z : ZMod 2) : bitSign z = (-1 : ℝ) ^ z.val := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl
  · simp
  · have hval : (1 : ZMod 2).val = 1 := by decide
    simp [hval]

/-- Expectation of a constant under a finite `PMF`. -/
lemma pmfExpect_const {Ω : Type*} [Fintype Ω] (P : PMF Ω) (c : ℝ) :
    ProbabilityTheory.pmfExpect P (fun _ ↦ c) = c := by
  rw [ProbabilityTheory.pmfExpect_apply, ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]

/-- Linearity of `ProbabilityTheory.pmfExpect` under pointwise addition. -/
lemma pmfExpect_add {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f g : Ω → ℝ) :
    ProbabilityTheory.pmfExpect P (fun ω ↦ f ω + g ω) =
      ProbabilityTheory.pmfExpect P f + ProbabilityTheory.pmfExpect P g := by
  simp only [ProbabilityTheory.pmfExpect_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar multiplication law for `ProbabilityTheory.pmfExpect`. -/
lemma pmfExpect_mul_const {Ω : Type*} [Fintype Ω] (P : PMF Ω) (f : Ω → ℝ) (c : ℝ) :
    ProbabilityTheory.pmfExpect P (fun ω ↦ f ω * c) = ProbabilityTheory.pmfExpect P f * c := by
  simp only [ProbabilityTheory.pmfExpect_apply, Finset.sum_mul, mul_assoc]

/-- Scalar left-multiplication law for `ProbabilityTheory.pmfExpect`. -/
lemma pmfExpect_const_mul {Ω : Type*} [Fintype Ω] (P : PMF Ω) (c : ℝ) (f : Ω → ℝ) :
    ProbabilityTheory.pmfExpect P (fun ω ↦ c * f ω) = c * ProbabilityTheory.pmfExpect P f := by
  simp only [ProbabilityTheory.pmfExpect_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Expectation under a pushed-forward `PMF.map` equals expectation of the composition. -/
lemma pmfExpect_map {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (P : PMF Ω) (φ : Ω → Ω')
    (f : Ω' → ℝ) :
    ProbabilityTheory.pmfExpect (P.map φ) f =
      ProbabilityTheory.pmfExpect P (fun ω ↦ f (φ ω)) := by
  classical
  simp only [ProbabilityTheory.pmfExpect_apply, PMF.map_apply, tsum_fintype]
  have hterm : ∀ y : Ω',
      (∑ x : Ω, if y = φ x then P x else 0).toReal * f y =
        ∑ x : Ω, if y = φ x then (P x).toReal * f y else 0 := fun y ↦ by
    rw [ENNReal.toReal_sum]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> simp
    · intro x _
      split_ifs
      · exact P.apply_ne_top x
      · simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (φ x)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Bias $\mathrm{bias}(Z) = \mathbf{E}[(-1)^Z] = \mathbf{P}\{Z = 0\} - \mathbf{P}\{Z = 1\}$ of a
binary random variable $Z : \Omega \to \mathbb{F}_2$ under $P$. -/
noncomputable def bitBias {Ω : Type*} [Fintype Ω] (P : PMF Ω) (Z : Ω → ZMod 2) : ℝ :=
  ProbabilityTheory.pmfExpect P (fun ω ↦ bitSign (Z ω))

/-- Definitional unfolding of `bitBias`. -/
lemma bitBias_def {Ω : Type*} [Fintype Ω] (P : PMF Ω) (Z : Ω → ZMod 2) :
    bitBias P Z = ProbabilityTheory.pmfExpect P (fun ω ↦ bitSign (Z ω)) := by rfl

/-- Characterization of `bitBias P Z` as $\mathbf{P}\{Z = 0\} - \mathbf{P}\{Z = 1\}$. -/
lemma bitBias_eq_prob_zero_sub_prob_one {Ω : Type*} [Fintype Ω] (P : PMF Ω) (Z : Ω → ZMod 2) :
    bitBias P Z = (P.map Z 0).toReal - (P.map Z 1).toReal := by
  rw [bitBias_def, ← pmfExpect_map P Z bitSign, ProbabilityTheory.pmfExpect_apply,
    sum_zmod2_eq_add, bitSign_zero, bitSign_one]
  ring

/-- Every binary bias has absolute value at most `1`. -/
lemma abs_bitBias_le_one {Ω : Type*} [Fintype Ω] (P : PMF Ω) (Z : Ω → ZMod 2) :
    |bitBias P Z| ≤ 1 := by
  rw [bitBias_def]
  exact ProbabilityTheory.abs_pmfExpect_le P fun ω ↦ (abs_bitSign (Z ω)).le

/-- Shifting a binary random variable by a constant $c \in \mathbb{F}_2$ multiplies its bias by
$(-1)^c$. -/
lemma bitBias_add_const {Ω : Type*} [Fintype Ω] (P : PMF Ω) (Z : Ω → ZMod 2) (c : ZMod 2) :
    bitBias P (fun ω ↦ Z ω + c) = bitSign c * bitBias P Z := by
  simp only [bitBias_def, bitSign_add, ProbabilityTheory.pmfExpect_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Real point-mass value of `PMF.uniformFintype (Fin k → ZMod 2)` at any $y \in \mathbb{F}_2^k$
is $2^{-k}$. -/
lemma toReal_uniformFintype_bits_apply (k : ℕ) (y : Fin k → ZMod 2) :
    (PMF.uniformFintype (Fin k → ZMod 2) y).toReal = ((2 : ℝ) ^ k)⁻¹ := by
  rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  rfl

/-- The Bernoulli point-mass vector $(1 - p, p)$ on $\mathbb{F}_2$. -/
def bernZMod2Dist (p : ℝ) (z : ZMod 2) : ℝ :=
  if z = 0 then 1 - p else p

/-- Definitional unfolding of `bernZMod2Dist`. -/
lemma bernZMod2Dist_def (p : ℝ) (z : ZMod 2) :
    bernZMod2Dist p z = if z = 0 then 1 - p else p := by rfl

/-- For $p \in [0, 1]$, `bernZMod2Dist p` is a probability distribution on $\mathbb{F}_2$. -/
lemma isProbDist_bernZMod2Dist {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsProbDist (bernZMod2Dist p) := by
  rw [ProbabilityTheory.isProbDist_iff]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨fun z ↦ ?_, ?_⟩
  · rcases zmod_two_eq_zero_or_one z with rfl | rfl
    · rw [bernZMod2Dist_def]
      simpa using hp1
    · rw [bernZMod2Dist_def, ite_eq_right h10]
      exact hp0
  · rw [sum_zmod2_eq_add]
    simp [bernZMod2Dist_def, h10]

/-- The Bernoulli distribution $\mathrm{Bern}(p)$ on $\mathbb{F}_2$, assigning probability $p$ to
$1$ and $1 - p$ to $0$, for $p \in [0, 1]$. -/
noncomputable def bernZMod2PMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (ZMod 2) :=
  (isProbDist_bernZMod2Dist hp0 hp1).toPMF

/-- Definitional unfolding of `bernZMod2PMF`. -/
lemma bernZMod2PMF_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernZMod2PMF p hp0 hp1 = (isProbDist_bernZMod2Dist hp0 hp1).toPMF := by rfl

/-- At `0`, `bernZMod2PMF p` has real probability `1 - p`. -/
@[simp, grind =]
lemma toReal_bernZMod2PMF_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernZMod2PMF p hp0 hp1 0).toReal = 1 - p := by
  rw [bernZMod2PMF_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply, bernZMod2Dist_def]
  simp

/-- At `1`, `bernZMod2PMF p` has real probability `p`. -/
@[simp, grind =]
lemma toReal_bernZMod2PMF_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernZMod2PMF p hp0 hp1 1).toReal = p := by
  rw [bernZMod2PMF_def, ProbabilityTheory.IsProbDist.toReal_toPMF_apply, bernZMod2Dist_def]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-- Pointwise real probability of `bernZMod2PMF p` at `z : ZMod 2`. -/
lemma toReal_bernZMod2PMF_apply {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ZMod 2) :
    (bernZMod2PMF p hp0 hp1 z).toReal = if z = 0 then 1 - p else p := by
  rcases zmod_two_eq_zero_or_one z with rfl | rfl
  · simp [toReal_bernZMod2PMF_zero]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [toReal_bernZMod2PMF_one, ite_eq_right h10]

/-- The bias of a single coin $X \sim \mathrm{Bern}(p)$ is $1 - 2p$. -/
@[simp]
lemma bitBias_bernZMod2PMF {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bitBias (bernZMod2PMF p hp0 hp1) id = 1 - 2 * p := by
  rw [bitBias_def, ProbabilityTheory.pmfExpect_apply, sum_zmod2_eq_add]
  simp only [id_eq]
  rw [toReal_bernZMod2PMF_zero, toReal_bernZMod2PMF_one, bitSign_zero, bitSign_one]
  ring

/-- Independent binary product distribution on $\mathbb{F}_2^n$ with coordinate marginals
$X_i \sim \mathrm{Bern}(p_i)$. -/
noncomputable def indepBernoulliPMF {n : ℕ} (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) : PMF (Fin n → ZMod 2) :=
  ProbabilityTheory.prodPMF fun i ↦ bernZMod2PMF (p i) (hp0 i) (hp1 i)

/-- Definitional unfolding of `indepBernoulliPMF`. -/
lemma indepBernoulliPMF_def {n : ℕ} (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    indepBernoulliPMF p hp0 hp1 =
      ProbabilityTheory.prodPMF fun i ↦ bernZMod2PMF (p i) (hp0 i) (hp1 i) := by rfl

/-- Pointwise real mass of `indepBernoulliPMF p` at $x \in \mathbb{F}_2^n$. -/
@[simp, grind =]
lemma toReal_indepBernoulliPMF_apply {n : ℕ} (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (x : Fin n → ZMod 2) :
    (indepBernoulliPMF p hp0 hp1 x).toReal = ∏ i : Fin n, (bernZMod2PMF (p i) (hp0 i) (hp1 i)
      (x i)).toReal :=
  ProbabilityTheory.toReal_prodPMF_apply _ x

/-- Projection of `indepBernoulliPMF p` onto coordinate `i` recovers `bernZMod2PMF (p i)`. -/
@[simp]
lemma map_eval_indepBernoulliPMF {n : ℕ} (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (i : Fin n) :
    (indepBernoulliPMF p hp0 hp1).map (fun x ↦ x i) = bernZMod2PMF (p i) (hp0 i) (hp1 i) :=
  ProbabilityTheory.map_eval_prodPMF _ i

/-- The bias of coordinate $X_i$ under `indepBernoulliPMF p` equals $1 - 2p_i$. -/
@[simp]
lemma bitBias_coord_indepBernoulliPMF {n : ℕ} (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (i : Fin n) :
    bitBias (indepBernoulliPMF p hp0 hp1) (fun x ↦ x i) = 1 - 2 * p i := by
  rw [bitBias_def, ← pmfExpect_map (indepBernoulliPMF p hp0 hp1) (fun x ↦ x i) bitSign,
    map_eval_indepBernoulliPMF]
  exact bitBias_bernZMod2PMF (hp0 i) (hp1 i)

/-- The i.i.d. Bernoulli distribution $\mathrm{Bern}(p)^{\otimes n}$ on $\mathbb{F}_2^n$. -/
noncomputable def iidBernoulliPMF (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin n → ZMod 2) :=
  indepBernoulliPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1)

/-- Definitional unfolding of `iidBernoulliPMF`. -/
lemma iidBernoulliPMF_def (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iidBernoulliPMF n p hp0 hp1 =
      indepBernoulliPMF (fun _ ↦ p) (fun _ ↦ hp0) (fun _ ↦ hp1) := by
  rfl

end BiasAndDistributions

/-! ### Linear Correctors, Parity Characters, and Fourier Coefficients -/

section LinearCorrectorAndFourier

/-- Linear TRNG corrector map $x \mapsto G \cdot x$ from $\mathbb{F}_2^n$ to $\mathbb{F}_2^k$. -/
def correctorMap {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) : Fin k → ZMod 2 :=
  G *ᵥ x

/-- Definitional unfolding of `correctorMap`. -/
lemma correctorMap_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    correctorMap G = fun x ↦ G *ᵥ x := by rfl

@[simp, grind =]
lemma correctorMap_apply {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (x : Fin n → ZMod 2) :
    correctorMap G x = G *ᵥ x := by rfl

/-- Output probability mass function $\mathbf{P}_Y$ of $Y = G \cdot X$ for an input distribution
`P` on $\mathbb{F}_2^n$. -/
noncomputable def outputDist {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (P : PMF (Fin n → ZMod 2)) : PMF (Fin k → ZMod 2) :=
  P.map (correctorMap G)

/-- Definitional unfolding of `outputDist`. -/
lemma outputDist_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (P : PMF (Fin n → ZMod 2)) :
    outputDist G P = P.map (correctorMap G) := by rfl

/-- Pointwise mass of `outputDist G P` at $y \in \mathbb{F}_2^k$. -/
lemma outputDist_apply {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (P : PMF (Fin n → ZMod 2)) (y : Fin k → ZMod 2) :
    outputDist G P y = P.map (correctorMap G) y := by rfl

/-- Any vector outside the column range of `G` receives output probability `0`. -/
lemma outputDist_apply_eq_zero_of_notMem_range {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (P : PMF (Fin n → ZMod 2)) {y : Fin k → ZMod 2} (hy : y ∉ Set.range (correctorMap G)) :
    (outputDist G P y).toReal = 0 := by
  rw [outputDist_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_eq_zero_iff]
  left
  exact Finset.sum_eq_zero fun x _ ↦ by
    split_ifs with h
    · exact absurd ⟨x, h.symm⟩ hy
    · rfl

/-- Subset row combination $c_S = \sum_{i \in S} G_i \in \mathbb{F}_2^n$ of the rows of $G$. -/
def rowCombo {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S : Finset (Fin k)) : Fin n → ZMod 2 :=
  ∑ i ∈ S, G.row i

/-- Definitional unfolding of `rowCombo`. -/
lemma rowCombo_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) (S : Finset (Fin k)) :
    rowCombo G S = ∑ i ∈ S, G.row i := by rfl

/-- Coordinate evaluation of `rowCombo G S` at $j \in \mathrm{Fin}\,n$. -/
lemma rowCombo_apply {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S : Finset (Fin k)) (j : Fin n) :
    rowCombo G S j = ∑ i ∈ S, G i j := by
  simp [rowCombo_def]

@[simp, grind =]
lemma rowCombo_empty {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2)) :
    rowCombo G ∅ = 0 := by
  simp [rowCombo_def]

/-- Every subset row combination `rowCombo G S` belongs to `G.generatedBy`. -/
lemma rowCombo_mem_generatedBy {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S : Finset (Fin k)) :
    rowCombo G S ∈ G.generatedBy := by
  rw [rowCombo_def]
  exact Submodule.sum_mem _ fun i _ ↦ G.row_mem_generatedBy i

/-- Indicator vector in $\mathbb{F}_2^k$ of a finite subset $S \subseteq \mathrm{Fin}\,k$. -/
def subsetIndicator {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : ZMod 2 :=
  if i ∈ S then 1 else 0

/-- Definitional unfolding of `subsetIndicator`. -/
lemma subsetIndicator_def {k : ℕ} (S : Finset (Fin k)) :
    subsetIndicator S = fun i ↦ if i ∈ S then 1 else 0 := by rfl

@[simp, grind =]
lemma subsetIndicator_apply {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    subsetIndicator S i = if i ∈ S then 1 else 0 := by rfl

private noncomputable def indicatorEquiv (k : ℕ) : Finset (Fin k) ≃ (Fin k → ZMod 2) where
  toFun := subsetIndicator
  invFun v := by classical exact Finset.univ.filter fun i ↦ v i ≠ 0
  left_inv S := by
    classical
    ext i
    simp
  right_inv v := by
    classical
    ext i
    simp only [subsetIndicator_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod_two_eq_zero_or_one (v i) with h | h <;> simp [h]

private lemma rowCombo_eq_vecMul_subsetIndicator {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S : Finset (Fin k)) :
    rowCombo G S = subsetIndicator S ᵥ* G := by
  classical
  ext j
  rw [rowCombo_def, Finset.sum_apply, Matrix.vecMul_eq_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, subsetIndicator_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- **Row-space fiber counting identity**: each codeword $c \in \mathrm{rowspan}(G)$ arises from
exactly $2^{k - \mathrm{rank}(G)}$ subsets $S \subseteq [k]$, so
$\sum_{S \subseteq [k]} \varphi(c_S) = 2^{k - \mathrm{rank}(G)} \sum_{c \in \mathrm{rowspan}(G)}
\varphi(c)$. -/
theorem sum_powerset_eq_two_pow_sub_rank_mul_sum_generatedBy {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (φ : (Fin n → ZMod 2) → ℝ) :
    ∑ S : Finset (Fin k), φ (rowCombo G S) =
      (2 : ℝ) ^ (k - G.rank) *
        ∑ c ∈ (Set.toFinite (G.generatedBy : Set (Fin n → ZMod 2))).toFinset, φ c := by
  classical
  let _ : Fintype G.generatedBy := Fintype.ofFinite _
  let T : (Fin k → ZMod 2) →ₗ[ZMod 2] G.generatedBy :=
    { toFun := fun v ↦ ⟨v ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨v, rfl⟩⟩
      map_add' := fun u v ↦ Subtype.ext (Matrix.add_vecMul G u v)
      map_smul' := fun a v ↦ Subtype.ext (Matrix.smul_vecMul a v G) }
  have hT_surj : Function.Surjective T := fun c ↦ by
    obtain ⟨v, hv⟩ := Matrix.mem_generatedBy_iff.mp c.2
    exact ⟨v, Subtype.ext hv⟩
  have hT_range : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hT_surj
  have hdim_sum := LinearMap.finrank_range_add_finrank_ker T
  rw [hT_range, finrank_top, Matrix.finrank_generatedBy G,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim_sum
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker T) = k - G.rank := by omega
  have hker_card : Fintype.card (LinearMap.ker T) = 2 ^ (k - G.rank) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      hker_dim, Nat.card_zmod]
  have hfiber_card : ∀ c : G.generatedBy,
      (Finset.univ.filter fun v : Fin k → ZMod 2 ↦ T v = c).card = 2 ^ (k - G.rank) := by
    intro c
    obtain ⟨v₀, rfl⟩ := hT_surj c
    have hbij : (Finset.univ.filter fun v : Fin k → ZMod 2 ↦ T v = T v₀).card =
        Fintype.card (LinearMap.ker T) := by
      refine Finset.card_bij (fun v hv ↦ ⟨v - v₀, ?_⟩) ?_ ?_ ?_
      · have hv_eq : T v = T v₀ := (Finset.mem_filter.mp hv).2
        rw [LinearMap.mem_ker, map_sub, hv_eq, sub_self]
      · intro v _
        exact Finset.mem_univ _
      · intro v₁ _ v₂ _ h
        have hv12 : v₁ - v₀ = v₂ - v₀ := congrArg Subtype.val h
        exact sub_left_inj.mp hv12
      · intro u _
        refine ⟨v₀ + u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
        · rw [map_add, LinearMap.mem_ker.mp u.2, add_zero]
        · simp
    rw [hbij, hker_card]
  have hsum_vec : ∑ S : Finset (Fin k), φ (rowCombo G S) =
      ∑ v : Fin k → ZMod 2, φ (T v).1 := by
    refine (Finset.sum_congr rfl fun S _ ↦ ?_).trans
      (Equiv.sum_comp (indicatorEquiv k) (fun v ↦ φ (T v).1))
    exact congrArg φ (rowCombo_eq_vecMul_subsetIndicator G S)
  rw [hsum_vec, ← Finset.sum_fiberwise Finset.univ T (fun v ↦ φ (T v).1)]
  have hsub_sum : ∑ c : G.generatedBy,
      ∑ v ∈ Finset.univ.filter (fun v : Fin k → ZMod 2 ↦ T v = c), φ (T v).1 =
      (2 : ℝ) ^ (k - G.rank) * ∑ c : G.generatedBy, φ c.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcongr : ∑ v ∈ Finset.univ.filter (fun v : Fin k → ZMod 2 ↦ T v = c), φ (T v).1 =
        ∑ _ ∈ Finset.univ.filter (fun v : Fin k → ZMod 2 ↦ T v = c), φ c.1 :=
      Finset.sum_congr rfl fun v hv ↦ congrArg (fun x ↦ φ x.1) (Finset.mem_filter.mp hv).2
    rw [hcongr, Finset.sum_const, hfiber_card c, nsmul_eq_mul]
    norm_cast
  rw [hsub_sum]
  congr 1
  exact Finset.sum_bij (fun c _ ↦ c.1)
    (fun c _ ↦ (Set.Finite.mem_toFinset _).mpr c.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun c hc ↦ ⟨⟨c, (Set.Finite.mem_toFinset _).mp hc⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The Walsh–Fourier parity character $\chi_S(y) = (-1)^{\sum_{i \in S} y_i}$ on
$\mathbb{F}_2^k$. -/
def parityChar {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ZMod 2) : ℝ :=
  ∏ i ∈ S, bitSign (y i)

/-- Definitional unfolding of `parityChar`. -/
lemma parityChar_def {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ZMod 2) :
    parityChar S y = ∏ i ∈ S, bitSign (y i) := by rfl

@[simp, grind =]
lemma parityChar_empty {k : ℕ} (y : Fin k → ZMod 2) : parityChar ∅ y = 1 := by
  simp [parityChar_def]

/-- Dot-product formula $\chi_S(y) = (-1)^{c_S' \cdot y}$ where $c_S'$ is the indicator of $S$. -/
lemma parityChar_eq_bitSign_dotProduct {k : ℕ} (S : Finset (Fin k)) (y : Fin k → ZMod 2) :
    parityChar S y = bitSign (subsetIndicator S ⬝ᵥ y) := by
  classical
  rw [parityChar_def, dotProduct]
  have hprod : (∏ i ∈ S, bitSign (y i)) = ∏ i : Fin k, bitSign (subsetIndicator S i * y i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    have h1 : ∏ i ∈ Finset.univ.filter (· ∈ S), bitSign (subsetIndicator S i * y i) =
        ∏ i ∈ S, bitSign (y i) := by
      have hf : Finset.univ.filter (· ∈ S) = S := by ext i; simp
      rw [hf]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [hi]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i ↦ i ∉ S),
        bitSign (subsetIndicator S i * y i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        simp [(Finset.mem_filter.mp hi).2]
    rw [h1, h2, mul_one]
  rw [hprod]
  clear hprod
  induction (Finset.univ : Finset (Fin k)) using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, bitSign_add, ih]

/-- Parity character evaluated on the corrector output: $\chi_S(Gx) = (-1)^{c_S \cdot x}$. -/
lemma parityChar_correctorMap {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (S : Finset (Fin k)) (x : Fin n → ZMod 2) :
    parityChar S (correctorMap G x) = bitSign (rowCombo G S ⬝ᵥ x) := by
  rw [parityChar_eq_bitSign_dotProduct, correctorMap_apply, Matrix.dotProduct_mulVec,
    rowCombo_eq_vecMul_subsetIndicator]

/-- Normalized Walsh–Fourier coefficient $\widehat{f}(S) = 2^{-k} \sum_{y \in \mathbb{F}_2^k}
f(y)\,\chi_S(y)$ of a real-valued function $f : \mathbb{F}_2^k \to \mathbb{R}$. -/
noncomputable def bitsFourierCoeff {k : ℕ} (f : (Fin k → ZMod 2) → ℝ)
    (S : Finset (Fin k)) : ℝ :=
  ((2 : ℝ) ^ k)⁻¹ * ∑ y : Fin k → ZMod 2, f y * parityChar S y

/-- Definitional unfolding of `bitsFourierCoeff`. -/
lemma bitsFourierCoeff_def {k : ℕ} (f : (Fin k → ZMod 2) → ℝ) (S : Finset (Fin k)) :
    bitsFourierCoeff f S = ((2 : ℝ) ^ k)⁻¹ * ∑ y : Fin k → ZMod 2, f y * parityChar S y := by
  rfl

private def boolEquivZMod2Private : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := z == 1
  left_inv b := by cases b <;> rfl
  right_inv z := by revert z; decide

private def boolFunEquivZMod2Private (k : ℕ) :
    CommunicationComplexity.Hypercube k ≃ (Fin k → ZMod 2) :=
  Equiv.piCongrRight fun _ ↦ boolEquivZMod2Private

private lemma parityChar_eq_walshChar_private {k : ℕ} (S : Finset (Fin k))
    (y : Fin k → ZMod 2) :
    parityChar S y =
      CommunicationComplexity.walshChar S ((boolFunEquivZMod2Private k).symm y) := by
  rw [parityChar_def, CommunicationComplexity.walshChar_eq_prod_boolSign]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change bitSign (y i) = CommunicationComplexity.boolSign (boolEquivZMod2Private.symm (y i))
  have h01 : ((0 : ZMod 2) == 1) = false := by decide
  rcases zmod_two_eq_zero_or_one (y i) with h | h <;> simp [h, boolEquivZMod2Private, h01]

private lemma bitsFourierCoeff_eq_fourierCoeff_private {k : ℕ} (f : (Fin k → ZMod 2) → ℝ)
    (S : Finset (Fin k)) :
    bitsFourierCoeff f S =
      CommunicationComplexity.fourierCoeff (f ∘ boolFunEquivZMod2Private k) S := by
  rw [bitsFourierCoeff_def, CommunicationComplexity.fourierCoeff_def,
    CommunicationComplexity.walshCoeff_def]
  congr 1
  rw [← Equiv.sum_comp (boolFunEquivZMod2Private k).symm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Function.comp_apply, (boolFunEquivZMod2Private k).apply_symm_apply,
    parityChar_eq_walshChar_private]

/-- Fourier inversion formula on $\mathbb{F}_2^k$:
$f(y) = \sum_{S \subseteq [k]} \widehat{f}(S)\,\chi_S(y)$. -/
theorem bitsFourier_inversion {k : ℕ} (f : (Fin k → ZMod 2) → ℝ) (y : Fin k → ZMod 2) :
    f y = ∑ S : Finset (Fin k), bitsFourierCoeff f S * parityChar S y := by
  have h := CommunicationComplexity.fourier_inversion (f ∘ boolFunEquivZMod2Private k)
    ((boolFunEquivZMod2Private k).symm y)
  simp only [Function.comp_apply, (boolFunEquivZMod2Private k).apply_symm_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bitsFourierCoeff_eq_fourierCoeff_private, parityChar_eq_walshChar_private]

/-- Normalized Parseval identity on $\mathbb{F}_2^k$:
$\sum_{S \subseteq [k]} \widehat{f}(S)^2 = 2^{-k} \sum_{y \in \mathbb{F}_2^k} f(y)^2$. -/
theorem bitsFourier_parseval {k : ℕ} (f : (Fin k → ZMod 2) → ℝ) :
    ∑ S : Finset (Fin k), (bitsFourierCoeff f S) ^ 2 =
      ((2 : ℝ) ^ k)⁻¹ * ∑ y : Fin k → ZMod 2, (f y) ^ 2 := by
  have h := CommunicationComplexity.fourier_parseval (f ∘ boolFunEquivZMod2Private k)
  simp_rw [← bitsFourierCoeff_eq_fourierCoeff_private] at h
  rw [h]
  congr 1
  exact Equiv.sum_comp (boolFunEquivZMod2Private k) (fun y ↦ (f y) ^ 2)

/-- The empty-set Fourier coefficient of any probability distribution on $\mathbb{F}_2^k$ is
$2^{-k}$. -/
@[simp]
lemma bitsFourierCoeff_probDist_empty {k : ℕ} (P : PMF (Fin k → ZMod 2)) :
    bitsFourierCoeff P.toProbDist ∅ = ((2 : ℝ) ^ k)⁻¹ := by
  simp [bitsFourierCoeff_def]

end LinearCorrectorAndFourier

/-! ### Finite Norms and Total Variation Bridges -/

section NormsAndTotalVariation

/-- Finite $\ell_1$ norm $\|f\|_1 = \sum_{x \in \alpha} |f(x)|$. -/
def l1Norm {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  ∑ x : α, |f x|

/-- Definitional unfolding of `l1Norm`. -/
lemma l1Norm_def {α : Type*} [Fintype α] (f : α → ℝ) :
    l1Norm f = ∑ x : α, |f x| := by rfl

/-- Squared finite $\ell_2$ norm $\|f\|_2^2 = \sum_{x \in \alpha} f(x)^2$. -/
def l2NormSq {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  ∑ x : α, (f x) ^ 2

/-- Definitional unfolding of `l2NormSq`. -/
lemma l2NormSq_def {α : Type*} [Fintype α] (f : α → ℝ) :
    l2NormSq f = ∑ x : α, (f x) ^ 2 := by rfl

/-- Finite $\ell_2$ norm $\|f\|_2 = \sqrt{\sum_{x \in \alpha} f(x)^2}$. -/
noncomputable def l2Norm {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  Real.sqrt (l2NormSq f)

/-- Definitional unfolding of `l2Norm`. -/
lemma l2Norm_def {α : Type*} [Fintype α] (f : α → ℝ) :
    l2Norm f = Real.sqrt (l2NormSq f) := by rfl

@[simp]
lemma l1Norm_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ l1Norm f :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
lemma l2NormSq_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ l2NormSq f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
lemma l2Norm_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

@[simp]
lemma l2Norm_sq {α : Type*} [Fintype α] (f : α → ℝ) : (l2Norm f) ^ 2 = l2NormSq f :=
  Real.sq_sqrt (l2NormSq_nonneg f)

/-- Exact factor-of-$2$ relation between $\ell_1$ distance and `ProbabilityTheory.finTvDist`. -/
lemma l1Norm_sub_eq_two_mul_finTvDist {α : Type*} [Fintype α] (p q : α → ℝ) :
    l1Norm (p - q) = 2 * ProbabilityTheory.finTvDist p q := by
  rw [l1Norm_def, ProbabilityTheory.finTvDist_apply]
  simp only [Pi.sub_apply]
  ring

/-- Exact factor-of-$2$ relation between $\ell_1$ distance and
`Computability.statisticalDistance`. -/
lemma l1Norm_sub_eq_two_mul_statisticalDistance {α : Type*} [Fintype α] (P Q : PMF α) :
    l1Norm (P.toProbDist - Q.toProbDist) = 2 * Computability.statisticalDistance P Q :=
  l1Norm_sub_eq_two_mul_finTvDist P.toProbDist Q.toProbDist

/-- Exact equality between $\ell_1$ distance and `MeasureTheory.tvDist`. -/
lemma l1Norm_sub_eq_tvDist {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P Q : PMF α) :
    l1Norm (P.toProbDist - Q.toProbDist) = MeasureTheory.tvDist P.toMeasure Q.toMeasure := by
  rw [l1Norm_sub_eq_two_mul_finTvDist, P.tvDist_toMeasure_eq_two_mul_finTvDist Q]

/-- Cauchy–Schwarz inequality $\|f\|_1 \le \sqrt{|\alpha|} \|f\|_2$. -/
lemma l1Norm_le_sqrt_card_mul_l2Norm {α : Type*} [Fintype α] (f : α → ℝ) :
    l1Norm f ≤ Real.sqrt (Fintype.card α : ℝ) * l2Norm f := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset α)
    (fun _ ↦ (1 : ℝ)) (fun x ↦ |f x|)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_mul, sq_abs] at hcs
  rw [← l1Norm_def, ← l2NormSq_def] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (l1Norm_nonneg f), Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
  exact hsqrt

/-- Hölder interpolation inequality $\|f\|_2^2 \le \|f\|_\infty \|f\|_1$. -/
lemma l2NormSq_le_linfNorm_mul_l1Norm {α : Type*} [Fintype α] (f : α → ℝ) :
    l2NormSq f ≤ CommunicationComplexity.linfNorm f * l1Norm f := by
  rw [l2NormSq_def, l1Norm_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [sq, ← abs_mul_abs_self (f x)]
  exact mul_le_mul_of_nonneg_right (CommunicationComplexity.abs_le_linfNorm f x) (abs_nonneg _)

end NormsAndTotalVariation

/-! ### Main Spectral Identities and Output Distribution Theorems -/

section MainResults

/-- **$\ell_2$ distance isometry**: for any $k$-bit distribution $\mathbf{P}_Y$,
$\|\mathbf{P}_Y - \mathbf{P}_{U_k}\|_2^2 = 2^k \sum_{S \neq \emptyset}
\widehat{\mathbf{P}_Y}(S)^2$. -/
theorem distance_isometry {k : ℕ} (P : PMF (Fin k → ZMod 2)) :
    l2NormSq (P.toProbDist - (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
      (2 : ℝ) ^ k * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S ≠ ∅),
        (bitsFourierCoeff P.toProbDist S) ^ 2 := by
  have hexpand :
      l2NormSq (P.toProbDist - (PMF.uniformFintype (Fin k → ZMod 2)).toProbDist) =
        (∑ y : Fin k → ZMod 2, (P.toProbDist y) ^ 2) - ((2 : ℝ) ^ k)⁻¹ := by
    rw [l2NormSq_def]
    simp only [Pi.sub_apply, PMF.toProbDist_apply, toReal_uniformFintype_bits_apply]
    have hsplit : ∑ y : Fin k → ZMod 2, ((P y).toReal - ((2 : ℝ) ^ k)⁻¹) ^ 2 =
        ∑ y : Fin k → ZMod 2, (P y).toReal ^ 2 -
          2 * ((2 : ℝ) ^ k)⁻¹ * ∑ y : Fin k → ZMod 2, (P y).toReal +
          ∑ _ : Fin k → ZMod 2, (((2 : ℝ) ^ k)⁻¹) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hcard : ∑ _ : Fin k → ZMod 2, (((2 : ℝ) ^ k)⁻¹) ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul]
      push_cast
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hne]
    have hsum1 : ∑ y : Fin k → ZMod 2, (P y).toReal = 1 := P.sum_toReal_eq_one
    rw [hsplit, hsum1, hcard]
    ring
  have hparseval : ∑ y : Fin k → ZMod 2, (P.toProbDist y) ^ 2 =
      (2 : ℝ) ^ k * ∑ S : Finset (Fin k), (bitsFourierCoeff P.toProbDist S) ^ 2 := by
    rw [bitsFourier_parseval, mul_inv_cancel_left₀ (by positivity)]
  have hsplitS : ∑ S : Finset (Fin k), (bitsFourierCoeff P.toProbDist S) ^ 2 =
      (bitsFourierCoeff P.toProbDist ∅) ^ 2 +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ S ≠ ∅),
          (bitsFourierCoeff P.toProbDist S) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
    congr 1
    refine Finset.sum_congr (by ext S; simp [Finset.mem_erase]) fun _ _ ↦ rfl
  rw [hexpand, hparseval, hsplitS, bitsFourierCoeff_probDist_empty, mul_add]
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hcancel : (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹) ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
    field_simp [hne]
  rw [hcancel]
  ring

/-- Exact Fourier coefficient formula for the output of a linear corrector $Y = G X$:
$\widehat{\mathbf{P}_Y}(S) = 2^{-k} \mathbf{E}[(-1)^{c_S \cdot X}]$. -/
theorem bitsFourierCoeff_outputDist {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (P : PMF (Fin n → ZMod 2)) (S : Finset (Fin k)) :
    bitsFourierCoeff (outputDist G P).toProbDist S =
      ((2 : ℝ) ^ k)⁻¹ *
        ProbabilityTheory.pmfExpect P (fun x ↦ bitSign (rowCombo G S ⬝ᵥ x)) := by
  rw [bitsFourierCoeff_def]
  congr 1
  have hsum : ∑ y : Fin k → ZMod 2, (outputDist G P).toProbDist y * parityChar S y =
      ProbabilityTheory.pmfExpect (outputDist G P) (parityChar S) := by
    rw [ProbabilityTheory.pmfExpect_apply]
    simp_rw [PMF.toProbDist_apply]
  rw [hsum, outputDist_def, pmfExpect_map]
  simp_rw [parityChar_correctorMap]

/-- **General output distribution formula (expectation form)**: for any input distribution on
$\mathbb{F}_2^n$, any matrix $G \in \mathbb{F}_2^{k \times n}$, and any output $y = G x$,
$\mathbf{P}\{Y = y\} = 2^{-k} \sum_{S \subseteq [k]} \mathbf{E}[(-1)^{c_S \cdot X}]\,
(-1)^{c_S \cdot x}$. -/
theorem output_dist_eq_sum_exp {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (P : PMF (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    (outputDist G P (G *ᵥ x)).toReal =
      ((2 : ℝ) ^ k)⁻¹ * ∑ S : Finset (Fin k),
        ProbabilityTheory.pmfExpect P (fun x' ↦ bitSign (rowCombo G S ⬝ᵥ x')) *
          bitSign (rowCombo G S ⬝ᵥ x) := by
  have hinv := bitsFourier_inversion (outputDist G P).toProbDist (G *ᵥ x)
  rw [PMF.toProbDist_apply] at hinv
  rw [hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bitsFourierCoeff_outputDist, ← correctorMap_apply G x, parityChar_correctorMap]
  ring

/-- **General output distribution formula (bias form)**: for any input distribution on
$\mathbb{F}_2^n$, any matrix $G \in \mathbb{F}_2^{k \times n}$, and any output $y = G x$,
$\mathbf{P}\{Y = y\} = 2^{-k} \sum_{S \subseteq [k]} \mathrm{bias}(c_S \cdot (X \oplus x))$. -/
theorem output_dist_eq_sum_bias {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (P : PMF (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    (outputDist G P (G *ᵥ x)).toReal =
      ((2 : ℝ) ^ k)⁻¹ * ∑ S : Finset (Fin k),
        bitBias P (fun x' ↦ rowCombo G S ⬝ᵥ (x' + x)) := by
  rw [output_dist_eq_sum_exp]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bitBias_def, ProbabilityTheory.pmfExpect_apply, ProbabilityTheory.pmfExpect_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [dotProduct_add, bitSign_add]
  ring

/-- Factorization of expectation of $(-1)^{c \cdot X}$ under independent Bernoulli coins
$X_i \sim \mathrm{Bern}(p_i)$ with biases $\delta_i = 1 - 2p_i$. -/
lemma pmfExpect_bitSign_dotProduct_indepBernoulliPMF {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (c : Fin n → ZMod 2) :
    ProbabilityTheory.pmfExpect (indepBernoulliPMF p hp0 hp1) (fun x ↦ bitSign (c ⬝ᵥ x)) =
      ∏ i : Fin n, (1 - 2 * p i) ^ (c i).val := by
  rw [ProbabilityTheory.pmfExpect_apply]
  have hfactor : ∀ x : Fin n → ZMod 2,
      (indepBernoulliPMF p hp0 hp1 x).toReal * bitSign (c ⬝ᵥ x) =
        ∏ i : Fin n, (bernZMod2PMF (p i) (hp0 i) (hp1 i) (x i)).toReal *
          bitSign (c i * x i) := by
    intro x
    rw [toReal_indepBernoulliPMF_apply]
    have hprod_bit : bitSign (c ⬝ᵥ x) = ∏ i : Fin n, bitSign (c i * x i) := by
      rw [dotProduct]
      have hprod_sum : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod 2),
          bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
        classical
        intro s f
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add, ih]
      exact hprod_sum Finset.univ (fun i ↦ c i * x i)
    rw [hprod_bit, Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun i (b : ZMod 2) ↦
    (bernZMod2PMF (p i) (hp0 i) (hp1 i) b).toReal * bitSign (c i * b))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [sum_zmod2_eq_add, toReal_bernZMod2PMF_zero, toReal_bernZMod2PMF_one]
  have hval1 : (1 : ZMod 2).val = 1 := by decide
  rcases zmod_two_eq_zero_or_one (c i) with h | h <;> simp [h, hval1]
  ring

/-- Exact Fourier coefficient formula for independent Bernoulli inputs
$X_i \sim \mathrm{Bern}(p_i)$ with biases $\delta_i = 1 - 2p_i$. -/
theorem bitsFourierCoeff_outputDist_indepBernoulli {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∀ i, p i ≤ 1) (S : Finset (Fin k)) :
    bitsFourierCoeff (outputDist G (indepBernoulliPMF p hp0 hp1)).toProbDist S =
      ((2 : ℝ) ^ k)⁻¹ * ∏ i : Fin n, (1 - 2 * p i) ^ (rowCombo G S i).val := by
  rw [bitsFourierCoeff_outputDist, pmfExpect_bitSign_dotProduct_indepBernoulliPMF]

/-- **Polynomial output formula for independent coins**: if $X_i \sim \mathrm{Bern}(p_i)$ are
independent with $\delta_i = 1 - 2 p_i$, then for any output $y = G x$,
$\mathbf{P}\{Y = y\} = 2^{-k} \sum_{S \subseteq [k]} \prod_i ((-1)^{x_i} \delta_i)^{(c_S)_i}$. -/
theorem dist_iid {k n : ℕ} (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (p : Fin n → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (x : Fin n → ZMod 2) :
    (outputDist G (indepBernoulliPMF p hp0 hp1) (G *ᵥ x)).toReal =
      ((2 : ℝ) ^ k)⁻¹ * ∑ S : Finset (Fin k),
        ∏ i : Fin n, (bitSign (x i) * (1 - 2 * p i)) ^ (rowCombo G S i).val := by
  rw [output_dist_eq_sum_exp]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pmfExpect_bitSign_dotProduct_indepBernoulliPMF]
  have hx : bitSign (rowCombo G S ⬝ᵥ x) =
      ∏ i : Fin n, (bitSign (x i)) ^ (rowCombo G S i).val := by
    rw [dotProduct]
    have hprod_sum : ∀ (s : Finset (Fin n)) (f : Fin n → ZMod 2),
        bitSign (∑ i ∈ s, f i) = ∏ i ∈ s, bitSign (f i) := by
      classical
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, bitSign_add, ih]
    rw [hprod_sum Finset.univ (fun i ↦ rowCombo G S i * x i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hval1 : (1 : ZMod 2).val = 1 := by decide
    rcases zmod_two_eq_zero_or_one (rowCombo G S i) with h | h <;> simp [h, hval1]
  rw [hx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_pow, mul_comm]

end MainResults

end Papers.arxiv_2509_26393
