module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos M. Hernandez-Suarez, Osval A.
   Montesinos-López, "Statistical comparison of Hidden Markov Models via Fragment Analysis",
   arXiv:2504.21046 (v1), https://arxiv.org/abs/2504.21046v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.HiddenMarkov
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Definitions for Fragment-Based Comparison of Hidden Markov Models

This module defines the Kronecker-product operators, fragment-difference moments, and sample test
statistics introduced in Sections 2–4 of Carlos M. Hernandez-Suarez and Osval A. Montesinos-López,
*Statistical Comparison of Hidden Markov Models via Fragment Analysis* (`arXiv:2504.21046v1`).

## Main declarations

- `Papers.arxiv_2504_21046.kronVec`, `Papers.arxiv_2504_21046.kronVec3`,
  `Papers.arxiv_2504_21046.kronecker3`: binary and ternary Kronecker products of state vectors
  and matrices.
- `Papers.arxiv_2504_21046.kroneckerForwardSum`,
  `Papers.arxiv_2504_21046.emissionOverlapGram`,
  `Papers.arxiv_2504_21046.kroneckerTransitionWeight`: the pairwise Kronecker forward operator
  $\sum_{m \in \kappa} M_0(m) \otimes M_j(m)$ and the compressed matrix
  $W_j = (P_0 \otimes P_j)\,\mathrm{Diag}(\mathrm{vec}(S_j S_0^\top))$.
- `Papers.arxiv_2504_21046.tripleKroneckerForwardSum`,
  `Papers.arxiv_2504_21046.meanDifference`,
  `Papers.arxiv_2504_21046.secondMomentDifference`,
  `Papers.arxiv_2504_21046.varianceDifference`: triple Kronecker forward operator and exact
  first and second central moments $\mu_{12}(r)$, $\mu_{12}^{(2)}(r)$, and $\sigma_{12}^2(r)$ of
  fragment likelihood differences.
- `Papers.arxiv_2504_21046.fragmentLikelihoodDiff`,
  `Papers.arxiv_2504_21046.sampleMean`,
  `Papers.arxiv_2504_21046.sampleVariance`,
  `Papers.arxiv_2504_21046.fragmentZStat`: single-fragment likelihood difference
  $d(s) = l_1(s) - l_2(s)$, sample mean $\bar{d}$, sample variance $\hat{S}_d^2$, and
  two-sample $Z$-statistic $Z(k) = \bar{d} / (\hat{S}_d / \sqrt{k})$.

## Source correspondence

`HMM_fragments.tex` (`arXiv:2504.21046v1`):
- Section 3.1: `kronVec`, `kroneckerForwardSum`,
  `emissionOverlapGram`, `kroneckerTransitionWeight`.
- Section 4: `kronVec3`,
  `kronecker3`, `tripleKroneckerForwardSum`, `meanDifference`, `secondMomentDifference`,
  `varianceDifference`, `fragmentLikelihoodDiff`, `sampleMean`, `sampleVariance`, `fragmentZStat`.

## Formalization Notes

None.
-/

public section

open Matrix ProbabilityTheory
open scoped BigOperators Kronecker

namespace Papers.arxiv_2504_21046

section TensorDefs

variable {ι₀ ι₁ ι₂ l m n p q r α R : Type*}

/-- Binary Kronecker tensor product $(u \otimes v)(i, j) = u(i) v(j)$ of two state vectors. -/
@[expose]
def kronVec [Mul R] (u : ι₀ → R) (v : ι₁ → R) : ι₀ × ι₁ → R :=
  fun x ↦ u x.1 * v x.2

/-- Definition unfolding for `Papers.arxiv_2504_21046.kronVec`. -/
lemma kronVec_def [Mul R] (u : ι₀ → R) (v : ι₁ → R) :
    kronVec u v = fun x ↦ u x.1 * v x.2 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.kronVec`. -/
@[simp, grind =]
lemma kronVec_apply [Mul R] (u : ι₀ → R) (v : ι₁ → R) (i : ι₀) (j : ι₁) :
    kronVec u v (i, j) = u i * v j := rfl

/-- Ternary Kronecker tensor product $((u \otimes v) \otimes w)((i, j), k) = u(i) v(j) w(k)$. -/
@[expose]
def kronVec3 [Mul R] (u : ι₀ → R) (v : ι₁ → R) (w : ι₂ → R) : (ι₀ × ι₁) × ι₂ → R :=
  kronVec (kronVec u v) w

/-- Definition unfolding for `Papers.arxiv_2504_21046.kronVec3`. -/
lemma kronVec3_def [Mul R] (u : ι₀ → R) (v : ι₁ → R) (w : ι₂ → R) :
    kronVec3 u v w = kronVec (kronVec u v) w := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.kronVec3`. -/
@[simp, grind =]
lemma kronVec3_apply [Mul R] (u : ι₀ → R) (v : ι₁ → R) (w : ι₂ → R) (i : ι₀) (j : ι₁) (k : ι₂) :
    kronVec3 u v w ((i, j), k) = u i * v j * w k := rfl

/-- Ternary Kronecker product $(A \otimes B) \otimes C$ of three matrices. -/
@[expose]
def kronecker3 [Mul α] (A : Matrix l m α) (B : Matrix n p α) (C : Matrix q r α) :
    Matrix ((l × n) × q) ((m × p) × r) α :=
  (A ⊗ₖ B) ⊗ₖ C

/-- Definition unfolding for `Papers.arxiv_2504_21046.kronecker3`. -/
lemma kronecker3_def [Mul α] (A : Matrix l m α) (B : Matrix n p α) (C : Matrix q r α) :
    kronecker3 A B C = (A ⊗ₖ B) ⊗ₖ C := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.kronecker3`. -/
@[simp, grind =]
lemma kronecker3_apply [Mul α] (A : Matrix l m α) (B : Matrix n p α) (C : Matrix q r α)
    (i₁ : l) (i₂ : n) (i₃ : q) (j₁ : m) (j₂ : p) (j₃ : r) :
    kronecker3 A B C ((i₁, i₂), i₃) ((j₁, j₂), j₃) = A i₁ j₁ * B i₂ j₂ * C i₃ j₃ := rfl

end TensorDefs

section KroneckerOperators

variable {ι₀ ι₁ ι₂ κ R : Type*}

/-- Sum of Kronecker products of forward step matrices
$\sum_{m \in \kappa} M_0(m) \otimes M_j(m)$. -/
@[expose]
def kroneckerForwardSum [Fintype κ] [NonUnitalNonAssocSemiring R]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R) (Pⱼ : Matrix ι₁ ι₁ R) (Sⱼ : Matrix ι₁ κ R) :
    Matrix (ι₀ × ι₁) (ι₀ × ι₁) R :=
  ∑ m : κ, hmmForwardStep P₀ S₀ m ⊗ₖ hmmForwardStep Pⱼ Sⱼ m

/-- Definition unfolding for `Papers.arxiv_2504_21046.kroneckerForwardSum`. -/
lemma kroneckerForwardSum_def [Fintype κ] [NonUnitalNonAssocSemiring R]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R) (Pⱼ : Matrix ι₁ ι₁ R) (Sⱼ : Matrix ι₁ κ R) :
    kroneckerForwardSum P₀ S₀ Pⱼ Sⱼ =
      ∑ m : κ, hmmForwardStep P₀ S₀ m ⊗ₖ hmmForwardStep Pⱼ Sⱼ m := rfl

/-- Emission overlap Gram matrix $S_j S_0^\top$ whose $(b, a)$ entry is
$\sum_{m \in \kappa} S_j(b, m) S_0(a, m)$. -/
@[expose]
def emissionOverlapGram [Fintype κ] [Mul R] [AddCommMonoid R]
    (S₀ : Matrix ι₀ κ R) (Sⱼ : Matrix ι₁ κ R) : Matrix ι₁ ι₀ R :=
  Sⱼ * S₀ᵀ

/-- Definition unfolding for `Papers.arxiv_2504_21046.emissionOverlapGram`. -/
lemma emissionOverlapGram_def [Fintype κ] [Mul R] [AddCommMonoid R]
    (S₀ : Matrix ι₀ κ R) (Sⱼ : Matrix ι₁ κ R) :
    emissionOverlapGram S₀ Sⱼ = Sⱼ * S₀ᵀ := rfl

/-- Entrywise evaluation of `Papers.arxiv_2504_21046.emissionOverlapGram`. -/
@[simp, grind =]
lemma emissionOverlapGram_apply [Fintype κ] [Mul R] [AddCommMonoid R]
    (S₀ : Matrix ι₀ κ R) (Sⱼ : Matrix ι₁ κ R) (b : ι₁) (a : ι₀) :
    emissionOverlapGram S₀ Sⱼ b a = ∑ m : κ, Sⱼ b m * S₀ a m := rfl

/-- Compressed Kronecker transition matrix
$W_j = (P_0 \otimes P_j)\,\mathrm{Diag}(\mathrm{vec}(S_j S_0^\top))$
from Equation `(4)`. -/
@[expose]
def kroneckerTransitionWeight [Fintype ι₀] [Fintype ι₁] [Fintype κ] [DecidableEq ι₀]
    [DecidableEq ι₁] [NonUnitalNonAssocSemiring R]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R) (Pⱼ : Matrix ι₁ ι₁ R) (Sⱼ : Matrix ι₁ κ R) :
    Matrix (ι₀ × ι₁) (ι₀ × ι₁) R :=
  (P₀ ⊗ₖ Pⱼ) * Matrix.diagonal (fun p : ι₀ × ι₁ ↦ emissionOverlapGram S₀ Sⱼ p.2 p.1)

/-- Definition unfolding for `Papers.arxiv_2504_21046.kroneckerTransitionWeight`. -/
lemma kroneckerTransitionWeight_def [Fintype ι₀] [Fintype ι₁] [Fintype κ] [DecidableEq ι₀]
    [DecidableEq ι₁] [NonUnitalNonAssocSemiring R]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R) (Pⱼ : Matrix ι₁ ι₁ R) (Sⱼ : Matrix ι₁ κ R) :
    kroneckerTransitionWeight P₀ S₀ Pⱼ Sⱼ =
      (P₀ ⊗ₖ Pⱼ) * Matrix.diagonal (fun p : ι₀ × ι₁ ↦ emissionOverlapGram S₀ Sⱼ p.2 p.1) := rfl

/-- Triple Kronecker forward operator
$\sum_{m \in \kappa} M_0(m) \otimes M_1(m) \otimes M_2(m)$ used in the second-moment formula
of Section 4. -/
@[expose]
def tripleKroneckerForwardSum [Fintype κ] [NonUnitalNonAssocSemiring R]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) :
    Matrix ((ι₀ × ι₁) × ι₂) ((ι₀ × ι₁) × ι₂) R :=
  ∑ m : κ,
    kronecker3 (hmmForwardStep P₀ S₀ m) (hmmForwardStep P₁ S₁ m) (hmmForwardStep P₂ S₂ m)

/-- Definition unfolding for `Papers.arxiv_2504_21046.tripleKroneckerForwardSum`. -/
lemma tripleKroneckerForwardSum_def [Fintype κ] [NonUnitalNonAssocSemiring R]
    (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) :
    tripleKroneckerForwardSum P₀ S₀ P₁ S₁ P₂ S₂ =
      ∑ m : κ,
        kronecker3 (hmmForwardStep P₀ S₀ m) (hmmForwardStep P₁ S₁ m) (hmmForwardStep P₂ S₂ m) := rfl

end KroneckerOperators

section MomentAndStatDefs

variable {ι₀ ι₁ ι₂ κ R Ω : Type*}

/-- Difference of expected fragment likelihoods $\mu_{12}(r) = \mu_1(r) - \mu_2(r)$ between two
candidate models $(\pi_1, P_1, S_1)$ and $(\pi_2, P_2, S_2)$ under true model
$(\pi_0, P_0, S_0)$. -/
@[expose]
def meanDifference [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] [CommRing R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) : R :=
  expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r -
    expectedFragmentLikelihood π₀ P₀ S₀ π₂ P₂ S₂ r

/-- Definition unfolding for `Papers.arxiv_2504_21046.meanDifference`. -/
lemma meanDifference_def [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] [CommRing R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) :
    meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r =
      expectedFragmentLikelihood π₀ P₀ S₀ π₁ P₁ S₁ r -
        expectedFragmentLikelihood π₀ P₀ S₀ π₂ P₂ S₂ r := rfl

/-- Raw second moment $\mu_{12}^{(2)}(r) = \sum_{s \in \kappa^r} l_0(s) (l_1(s) - l_2(s))^2$
of the fragment likelihood difference under $(\pi_0, P_0, S_0)$. -/
@[expose]
def secondMomentDifference [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] [Ring R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) : R :=
  ∑ s : Fin r → κ,
    hmmFragmentLikelihood π₀ P₀ S₀ r s *
      (hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s) ^ 2

/-- Definition unfolding for `Papers.arxiv_2504_21046.secondMomentDifference`. -/
lemma secondMomentDifference_def [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] [Ring R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) :
    secondMomentDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r =
      ∑ s : Fin r → κ,
        hmmFragmentLikelihood π₀ P₀ S₀ r s *
          (hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s) ^ 2 := rfl

/-- Variance $\sigma_{12}^2(r) = \mu_{12}^{(2)}(r) - (\mu_{12}(r))^2$ of the fragment
likelihood difference from Equation `(6)`. -/
@[expose]
def varianceDifference [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] [CommRing R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) : R :=
  secondMomentDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r -
    meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r ^ 2

/-- Definition unfolding for `Papers.arxiv_2504_21046.varianceDifference`. -/
lemma varianceDifference_def [Fintype ι₀] [Fintype ι₁] [Fintype ι₂] [Fintype κ] [CommRing R]
    (π₀ : ι₀ → R) (P₀ : Matrix ι₀ ι₀ R) (S₀ : Matrix ι₀ κ R)
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R) (r : ℕ) :
    varianceDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r =
      secondMomentDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r -
        meanDifference π₀ P₀ S₀ π₁ P₁ S₁ π₂ P₂ S₂ r ^ 2 := rfl

/-- Single-fragment likelihood difference $d(s) = l_1(s) - l_2(s)$ between two candidate
models on a length-$r$ sequence $s : \mathrm{Fin}\,r \to \kappa$. -/
@[expose]
def fragmentLikelihoodDiff [Fintype ι₁] [Fintype ι₂] [Ring R]
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R)
    (r : ℕ) (s : Fin r → κ) : R :=
  hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s

/-- Definition unfolding for `Papers.arxiv_2504_21046.fragmentLikelihoodDiff`. -/
lemma fragmentLikelihoodDiff_def [Fintype ι₁] [Fintype ι₂] [Ring R]
    (π₁ : ι₁ → R) (P₁ : Matrix ι₁ ι₁ R) (S₁ : Matrix ι₁ κ R)
    (π₂ : ι₂ → R) (P₂ : Matrix ι₂ ι₂ R) (S₂ : Matrix ι₂ κ R)
    (r : ℕ) (s : Fin r → κ) :
    fragmentLikelihoodDiff π₁ P₁ S₁ π₂ P₂ S₂ r s =
      hmmFragmentLikelihood π₁ P₁ S₁ r s - hmmFragmentLikelihood π₂ P₂ S₂ r s := rfl

/-- Sample mean $\bar{d}_k = \frac{1}{k} \sum_{i=0}^{k-1} d_i$ of the first $k$ fragment
likelihood differences from Equation `(5)`. -/
@[expose]
noncomputable def sampleMean (d : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, d i ω

/-- Definition unfolding for `Papers.arxiv_2504_21046.sampleMean`. -/
lemma sampleMean_def (d : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    sampleMean d k ω = (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, d i ω := rfl

/-- Unbiased sample variance
$\hat{S}_d^2(k) = \frac{1}{k - 1} \sum_{i=0}^{k-1} (d_i - \bar{d}_k)^2$ of the first $k$
fragment likelihood differences. -/
@[expose]
noncomputable def sampleVariance (d : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ((k : ℝ) - 1)⁻¹ * ∑ i ∈ Finset.range k, (d i ω - sampleMean d k ω) ^ 2

/-- Definition unfolding for `Papers.arxiv_2504_21046.sampleVariance`. -/
lemma sampleVariance_def (d : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    sampleVariance d k ω =
      ((k : ℝ) - 1)⁻¹ * ∑ i ∈ Finset.range k, (d i ω - sampleMean d k ω) ^ 2 := rfl

/-- Two-sample Studentized $Z$-statistic
$Z(k) = \bar{d}_k / (\hat{S}_d(k) / \sqrt{k})$ from Equation `(8)`. -/
@[expose]
noncomputable def fragmentZStat (d : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  sampleMean d k ω / (Real.sqrt (sampleVariance d k ω) / Real.sqrt k)

/-- Definition unfolding for `Papers.arxiv_2504_21046.fragmentZStat`. -/
lemma fragmentZStat_def (d : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    fragmentZStat d k ω =
      sampleMean d k ω / (Real.sqrt (sampleVariance d k ω) / Real.sqrt k) := rfl

end MomentAndStatDefs

end Papers.arxiv_2504_21046
