module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.LinearAlgebra
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Stable Estimators, Propose-Test-Release, and Gaussian Sampler Definitions

This module defines the core algorithmic primitives and estimators from Sections 3–4 and Appendix C
of *Optimal Differentially Private Sampling of Unbounded Gaussians* (`arXiv:2503.01766v1`) under
standard Lean axioms:

1. **Dataset partitioning and pairing**: prefix slice $X_{\le n_1}$ (`meanSlice`), suffix slice
   $X_{> n_1}$ (`covSlice`), and paired centered differences
   $Y_i = \frac{1}{\sqrt{2}}(X_i - X_{i + m})$ (`pairedDataset`, `pairedDatasetGeneral`).
2. **Stable covariance (`StableCov` and `LargestGoodSubset`)**: subset second-moment matrix
   `subsetSecondMoment`, the good-subset predicate `IsGoodSubset`, iterative Mahalanobis outlier
   removal `largestGoodSubset` (Algorithm 4), and `stableCov` producing weights $w_i$, weighted
   sample matrix $W \in \mathbb{R}^{d \times m}$, covariance estimate $\widehat{\Sigma} = W W^\top$,
   and outlier score $\mathrm{Score}_1$ (Algorithm 3).
3. **Degree-representative subsets and stable mean (`StableMean` and `LargestCore`)**: Mahalanobis
   reference neighborhoods `mahalanobisRefNeighbors`, `IsDegreeRepresentative` (Definition 3.2),
   `largestCore` (Algorithm 6), `stableMean` (Algorithm 5), and `weightedMean`
   ($\widehat{\mu} = \sum_{i=1}^{n_1} v_i X_i$).
4. **Propose-Test-Release (`bhsPTR`) and full mechanisms**: `PTRStatus` (`pass` / `fail`),
   truncated-Laplace pass probability `ptrPassProb` and mechanism `bhsPTR` / `bhsPTRGate`
   (Lemma 3.4), uniform reference-set measure `uniformRefSetMeasure`, covariance-aware mean
   estimator `covAwMeanEst` (Algorithm 1), spherical release law `sphericalReleaseMeasure`,
   the $\Psi(X, R)$ privacy condition `SamplerCondition`, and the unbounded Gaussian sampler
   `unboundedGaussianSampler` (Algorithm 2).

## Main declarations

- `Papers.arxiv_2503_01766.meanSlice`, `Papers.arxiv_2503_01766.covSlice`,
  `Papers.arxiv_2503_01766.pairedDataset`, `Papers.arxiv_2503_01766.pairedDatasetGeneral`.
- `Papers.arxiv_2503_01766.subsetSecondMoment`, `Papers.arxiv_2503_01766.IsGoodSubset`,
  `Papers.arxiv_2503_01766.largestGoodSubsetStep`, `Papers.arxiv_2503_01766.largestGoodSubset`,
  `Papers.arxiv_2503_01766.stableCovSubset`, `Papers.arxiv_2503_01766.stableCovScoreFromPaired`,
  `Papers.arxiv_2503_01766.stableCovWeightFromPaired`,
  `Papers.arxiv_2503_01766.stableCovMatrixFromPaired`, `Papers.arxiv_2503_01766.stableCov`,
  `Papers.arxiv_2503_01766.stableCovEst`.
- `Papers.arxiv_2503_01766.mahalanobisRefNeighbors`,
  `Papers.arxiv_2503_01766.IsDegreeRepresentative`, `Papers.arxiv_2503_01766.largestCore`,
  `Papers.arxiv_2503_01766.stableMeanSubset`, `Papers.arxiv_2503_01766.stableMeanScore`,
  `Papers.arxiv_2503_01766.stableMeanWeight`, `Papers.arxiv_2503_01766.stableMean`,
  `Papers.arxiv_2503_01766.weightedMean`.
- `Papers.arxiv_2503_01766.PTRStatus`, `Papers.arxiv_2503_01766.ptrHalfWidth`,
  `Papers.arxiv_2503_01766.ptrPassProb`, `Papers.arxiv_2503_01766.bhsPTR`,
  `Papers.arxiv_2503_01766.bhsPTRGate`, `Papers.arxiv_2503_01766.uniformRefSetMeasure`,
  `Papers.arxiv_2503_01766.covAwMeanEst`, `Papers.arxiv_2503_01766.sphericalReleaseMeasure`,
  `Papers.arxiv_2503_01766.SamplerCondition`,
  `Papers.arxiv_2503_01766.unboundedGaussianSamplerGivenRef`,
  `Papers.arxiv_2503_01766.unboundedGaussianSampler`.

## Source correspondence

- `bhs23_failure.tex`: Algorithm 1,
  Definition 3.2, Lemma 3.4.
- `bhs23_details.tex`: Algorithm 3,
  Algorithm 4, Algorithm 5,
  Algorithm 6.
- `sampling_algo.tex`: Algorithm 2 and
  Section 4.3 condition $\Psi(X, R)$.

## Formalization Notes

None in definitions; see companion proof modules for threshold repairs on Lemma 3.4 and Lemma 4.8.
-/

@[expose] public section
noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Set Metric TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2503_01766

/-! ### 1. Dataset Partitioning and Centered Pairing -/

section DatasetSlices

/-- Prefix dataset $X_{\le n_1}$ keeping the first $n_1$ samples of
$X \in \mathcal{X}^{n_1 + m}$. -/
def meanSlice {α : Type*} {n₁ m : ℕ} (X : Fin (n₁ + m) → α) : Fin n₁ → α :=
  fun i ↦ X ⟨i.1, by omega⟩

theorem meanSlice_def {α : Type*} {n₁ m : ℕ} (X : Fin (n₁ + m) → α) :
    meanSlice X = fun i ↦ X ⟨i.1, by omega⟩ := rfl

@[simp, grind =]
theorem meanSlice_apply {α : Type*} {n₁ m : ℕ} (X : Fin (n₁ + m) → α) (i : Fin n₁) :
    meanSlice X i = X ⟨i.1, by omega⟩ := rfl

/-- Suffix dataset $X_{> n_1}$ keeping the last $m$ samples of $X \in \mathcal{X}^{n_1 + m}$. -/
def covSlice {α : Type*} {n₁ m : ℕ} (X : Fin (n₁ + m) → α) : Fin m → α :=
  fun i ↦ X ⟨n₁ + i.1, by omega⟩

theorem covSlice_def {α : Type*} {n₁ m : ℕ} (X : Fin (n₁ + m) → α) :
    covSlice X = fun i ↦ X ⟨n₁ + i.1, by omega⟩ := rfl

@[simp, grind =]
theorem covSlice_apply {α : Type*} {n₁ m : ℕ} (X : Fin (n₁ + m) → α) (i : Fin m) :
    covSlice X i = X ⟨n₁ + i.1, by omega⟩ := rfl

/-- Paired and rescaled differences $Y_i = \frac{1}{\sqrt{2}}(X_i - X_{i + m})$ on a dataset of
even size $2 m$. -/
def pairedDataset {m d : ℕ} (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    Fin m → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ (Real.sqrt 2)⁻¹ • (X ⟨i.1, by omega⟩ - X ⟨i.1 + m, by omega⟩)

theorem pairedDataset_def {m d : ℕ} (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    pairedDataset X =
      fun i ↦ (Real.sqrt 2)⁻¹ • (X ⟨i.1, by omega⟩ - X ⟨i.1 + m, by omega⟩) := rfl

@[simp, grind =]
theorem pairedDataset_apply {m d : ℕ} (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    pairedDataset X i = (Real.sqrt 2)⁻¹ • (X ⟨i.1, by omega⟩ - X ⟨i.1 + m, by omega⟩) := rfl

/-- Paired and rescaled differences $Y_i = \frac{1}{\sqrt{2}}(X_i - X_{i + \lfloor n/2 \rfloor})$
for a dataset of general size $n$. -/
def pairedDatasetGeneral {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Fin (n / 2) → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ (Real.sqrt 2)⁻¹ • (X ⟨i.1, by omega⟩ - X ⟨i.1 + n / 2, by omega⟩)

theorem pairedDatasetGeneral_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    pairedDatasetGeneral X =
      fun i ↦ (Real.sqrt 2)⁻¹ • (X ⟨i.1, by omega⟩ - X ⟨i.1 + n / 2, by omega⟩) := rfl

end DatasetSlices

/-! ### 2. `LargestGoodSubset` and `StableCov` (Algorithms 3 and 4) -/

section StableCovDefs

/-- Normalized subset second-moment matrix $A_S = \frac{1}{m} \sum_{j \in S} Y_j Y_j^\top$. -/
def subsetSecondMoment {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin m)) : Matrix (Fin d) (Fin d) ℝ :=
  (m : ℝ)⁻¹ • ∑ j ∈ S, vecOuter (Y j) (Y j)

theorem subsetSecondMoment_def {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (S : Finset (Fin m)) :
    subsetSecondMoment Y S = (m : ℝ)⁻¹ • ∑ j ∈ S, vecOuter (Y j) (Y j) := rfl

@[simp, grind =]
theorem subsetSecondMoment_empty {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) :
    subsetSecondMoment Y ∅ = 0 := by simp [subsetSecondMoment]

@[simp, grind =]
theorem subsetSecondMoment_univ {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) :
    subsetSecondMoment Y Finset.univ = empiricalSecondMoment Y := rfl

/-- A subset $S \subseteq [m]$ is $\lambda$-good for $Y$ if either $S = \emptyset$ or $A_S \succ 0$
and every $i \in S$ satisfies $\|A_S^{-1/2} Y_i\|_2^2 \le \lambda$. -/
def IsGoodSubset {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (S : Finset (Fin m)) : Prop :=
  S = ∅ ∨ ((subsetSecondMoment Y S).PosDef ∧
    ∀ i ∈ S, mahalanobisNormSq (subsetSecondMoment Y S) (Y i) ≤ lam)

theorem isGoodSubset_def {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (S : Finset (Fin m)) :
    IsGoodSubset Y lam S ↔
      (S = ∅ ∨ ((subsetSecondMoment Y S).PosDef ∧
        ∀ i ∈ S, mahalanobisNormSq (subsetSecondMoment Y S) (Y i) ≤ lam)) := Iff.rfl

/-- One outlier-removal iteration of `LargestGoodSubset` (Algorithm 4): if $A_S \succ 0$, retains
points with $\|A_S^{-1/2} Y_i\|_2^2 \le \lambda$; if $A_S$ is singular, treats
$\|A_S^{-1/2} v\|_2 = \infty$ and removes all points. -/
def largestGoodSubsetStep {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (S : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact if (subsetSecondMoment Y S).PosDef then
    S.filter fun i ↦ mahalanobisNormSq (subsetSecondMoment Y S) (Y i) ≤ lam
  else ∅

theorem largestGoodSubsetStep_def {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ)
    (S : Finset (Fin m)) :
    largestGoodSubsetStep Y lam S = by
      classical
      exact if (subsetSecondMoment Y S).PosDef then
        S.filter fun i ↦ mahalanobisNormSq (subsetSecondMoment Y S) (Y i) ≤ lam
      else ∅ := rfl

/-- `LargestGoodSubset` (Algorithm 4): repeats `largestGoodSubsetStep` from $[m]$ to its fixpoint
(reached in at most $m$ iterations since $[m]$ has $m$ elements). -/
def largestGoodSubset {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    Finset (Fin m) :=
  (largestGoodSubsetStep Y lam)^[m] Finset.univ

theorem largestGoodSubset_def {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam : ℝ) :
    largestGoodSubset Y lam = (largestGoodSubsetStep Y lam)^[m] Finset.univ := rfl

/-- Level-$\ell$ good subset $S_\ell = \mathrm{LargestGoodSubset}_{e^{\ell / k} \lambda_0}(Y)$ in
`StableCov` (Algorithm 3). -/
def stableCovSubset {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d)) (lam0 : ℝ) (k ℓ : ℕ) :
    Finset (Fin m) :=
  largestGoodSubset Y (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0)

theorem stableCovSubset_def {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k ℓ : ℕ) :
    stableCovSubset Y lam0 k ℓ =
      largestGoodSubset Y (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) := rfl

/-- Score $\mathrm{Score}_1 = \min\{k, \min_{0 \le \ell \le k} (m - |S_\ell| + \ell)\}$ output by
`StableCov` (Algorithm 3, Line 9). -/
def stableCovScoreFromPaired {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) : ℕ :=
  min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
    fun ℓ ↦ m - (stableCovSubset Y lam0 k ℓ).card + ℓ)

theorem stableCovScoreFromPaired_def {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) :
    stableCovScoreFromPaired Y lam0 k =
      min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        fun ℓ ↦ m - (stableCovSubset Y lam0 k ℓ).card + ℓ) := rfl

/-- Pointwise weight $w_i = \frac{1}{k m} \sum_{\ell = k + 1}^{2k} \mathbf{1}_{i \in S_\ell}$
assigned by `StableCov` (Algorithm 3, Line 11). -/
def stableCovWeightFromPaired {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) (i : Fin m) : ℝ :=
  ((k : ℝ) * (m : ℝ))⁻¹ *
    ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k), if i ∈ stableCovSubset Y lam0 k ℓ then (1 : ℝ) else 0

theorem stableCovWeightFromPaired_def {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) (i : Fin m) :
    stableCovWeightFromPaired Y lam0 k i =
      ((k : ℝ) * (m : ℝ))⁻¹ *
        ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
          if i ∈ stableCovSubset Y lam0 k ℓ then (1 : ℝ) else 0 := rfl

/-- Weighted sample matrix $W = (\sqrt{w_1} Y_1, \dots, \sqrt{w_m} Y_m) \in \mathbb{R}^{d \times m}$
output by `StableCov` (Algorithm 3, Line 13). -/
def stableCovMatrixFromPaired {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun a i ↦ Real.sqrt (stableCovWeightFromPaired Y lam0 k i) * (Y i).ofLp a

theorem stableCovMatrixFromPaired_def {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) :
    stableCovMatrixFromPaired Y lam0 k =
      Matrix.of fun a i ↦ Real.sqrt (stableCovWeightFromPaired Y lam0 k i) * (Y i).ofLp a := rfl

@[simp, grind =]
theorem stableCovMatrixFromPaired_apply {m d : ℕ} (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) (a : Fin d) (i : Fin m) :
    stableCovMatrixFromPaired Y lam0 k a i =
      Real.sqrt (stableCovWeightFromPaired Y lam0 k i) * (Y i).ofLp a := rfl

/-- `StableCov` (Algorithm 3) on an even-sized dataset $X \in (\mathbb{R}^d)^{2 m}$, returning
$(W, \mathrm{Score}_1) \in \mathbb{R}^{d \times m} \times \mathbb{N}$. -/
def stableCov {m d : ℕ} (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) : Matrix (Fin d) (Fin m) ℝ × ℕ :=
  (stableCovMatrixFromPaired (pairedDataset X) lam0 k,
    stableCovScoreFromPaired (pairedDataset X) lam0 k)

theorem stableCov_def {m d : ℕ} (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) :
    stableCov X lam0 k =
      (stableCovMatrixFromPaired (pairedDataset X) lam0 k,
        stableCovScoreFromPaired (pairedDataset X) lam0 k) := rfl

/-- `StableCov` (Algorithm 3) on a general-sized dataset $X \in (\mathbb{R}^d)^n$ with
$m = \lfloor n / 2 \rfloor$. -/
def stableCovGeneral {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) : Matrix (Fin d) (Fin (n / 2)) ℝ × ℕ :=
  (stableCovMatrixFromPaired (pairedDatasetGeneral X) lam0 k,
    stableCovScoreFromPaired (pairedDatasetGeneral X) lam0 k)

theorem stableCovGeneral_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (lam0 : ℝ) (k : ℕ) :
    stableCovGeneral X lam0 k =
      (stableCovMatrixFromPaired (pairedDatasetGeneral X) lam0 k,
        stableCovScoreFromPaired (pairedDatasetGeneral X) lam0 k) := rfl

/-- Reconstructed covariance estimate $\widehat{\Sigma} = W W^\top \in \mathbb{R}^{d \times d}$. -/
def stableCovEst {m d : ℕ} (W : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  W * Wᵀ

theorem stableCovEst_def {m d : ℕ} (W : Matrix (Fin d) (Fin m) ℝ) :
    stableCovEst W = W * Wᵀ := rfl

end StableCovDefs

/-! ### 3. `IsDegreeRepresentative`, `LargestCore`, and `StableMean` (Algorithms 5 and 6) -/

section StableMeanDefs

/-- Reference-set Mahalanobis neighborhood
$N_i(R) = \{j \in R : \|X_i - X_j\|_\Sigma^2 \le \lambda\}$. -/
def mahalanobisRefNeighbors {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (R : Finset (Fin n₁)) (i : Fin n₁) :
    Finset (Fin n₁) := by
  classical
  exact R.filter fun j ↦ mahalanobisNormSq S_cov (X i - X j) ≤ lam

theorem mahalanobisRefNeighbors_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (R : Finset (Fin n₁)) (i : Fin n₁) :
    mahalanobisRefNeighbors X S_cov lam R i = by
      classical
      exact R.filter fun j ↦ mahalanobisNormSq S_cov (X i - X j) ≤ lam := rfl

@[simp, grind =]
theorem mem_mahalanobisRefNeighbors {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (R : Finset (Fin n₁)) (i j : Fin n₁) :
    j ∈ mahalanobisRefNeighbors X S_cov lam R i ↔
      j ∈ R ∧ mahalanobisNormSq S_cov (X i - X j) ≤ lam := by
  classical
  simp [mahalanobisRefNeighbors]

/-- **Degree-representative reference set** (Definition 3.2): $R \subseteq [n_1]$ satisfies
$\left|\frac{1}{|R|} \widetilde{z}_i - \frac{1}{n_1} z_i\right| \le \frac{1}{6}$ for every
$i \in [n_1]$ at radius $e^2 \lambda_0$. -/
def IsDegreeRepresentative {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (R : Finset (Fin n₁)) : Prop :=
  ∀ i : Fin n₁,
    |((mahalanobisRefNeighbors X S_cov (Real.exp 2 * lam0) R i).card : ℝ) / (R.card : ℝ) -
      ((mahalanobisRefNeighbors X S_cov (Real.exp 2 * lam0) Finset.univ i).card : ℝ) / (n₁ : ℝ)| ≤
      1 / 6

theorem isDegreeRepresentative_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (R : Finset (Fin n₁)) :
    IsDegreeRepresentative X S_cov lam0 R ↔
      ∀ i : Fin n₁,
        |((mahalanobisRefNeighbors X S_cov (Real.exp 2 * lam0) R i).card : ℝ) / (R.card : ℝ) -
          ((mahalanobisRefNeighbors X S_cov (Real.exp 2 * lam0) Finset.univ i).card : ℝ) /
            (n₁ : ℝ)| ≤ 1 / 6 := Iff.rfl

/-- `LargestCore` (Algorithm 6): returns $\{i \in [n_1] : |N_i(R)| \ge \tau\}$. -/
def largestCore {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (tau : ℕ) (R : Finset (Fin n₁)) :
    Finset (Fin n₁) := by
  classical
  exact Finset.univ.filter fun i ↦ tau ≤ (mahalanobisRefNeighbors X S_cov lam R i).card

theorem largestCore_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (tau : ℕ) (R : Finset (Fin n₁)) :
    largestCore X S_cov lam tau R = by
      classical
      exact Finset.univ.filter fun i ↦ tau ≤ (mahalanobisRefNeighbors X S_cov lam R i).card := rfl

@[simp, grind =]
theorem mem_largestCore {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (tau : ℕ) (R : Finset (Fin n₁)) (i : Fin n₁) :
    i ∈ largestCore X S_cov lam tau R ↔
      tau ≤ (mahalanobisRefNeighbors X S_cov lam R i).card := by
  classical
  simp [largestCore]

/-- Level-$\ell$ core $S_\ell = \mathrm{LargestCore}_{\widehat{\Sigma}, e^{\ell / k}\lambda_0,
|R| - \ell, R}(X)$ in `StableMean` (Algorithm 5). -/
def stableMeanSubset {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) (ℓ : ℕ) :
    Finset (Fin n₁) :=
  largestCore X S_cov (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) (R.card - ℓ) R

theorem stableMeanSubset_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) (ℓ : ℕ) :
    stableMeanSubset X S_cov lam0 k R ℓ =
      largestCore X S_cov (Real.exp ((ℓ : ℝ) / (k : ℝ)) * lam0) (R.card - ℓ) R := rfl

/-- Score $\mathrm{Score}_2 = \min\{k, \min_{0 \le \ell \le k} (n_1 - |S_\ell| + \ell)\}$ output by
`StableMean` (Algorithm 5, Line 5). -/
def stableMeanScore {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) : ℕ :=
  min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
    fun ℓ ↦ n₁ - (stableMeanSubset X S_cov lam0 k R ℓ).card + ℓ)

theorem stableMeanScore_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) :
    stableMeanScore X S_cov lam0 k R =
      min k ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
        fun ℓ ↦ n₁ - (stableMeanSubset X S_cov lam0 k R ℓ).card + ℓ) := rfl

/-- Unnormalized count $c_i = \sum_{\ell = k + 1}^{2k} \mathbf{1}_{i \in S_\ell}$ in `StableMean`
(Algorithm 5, Line 7). -/
def stableMeanCount {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) (i : Fin n₁) : ℕ :=
  ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k), if i ∈ stableMeanSubset X S_cov lam0 k R ℓ then 1 else 0

theorem stableMeanCount_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) (i : Fin n₁) :
    stableMeanCount X S_cov lam0 k R i =
      ∑ ℓ ∈ Finset.Icc (k + 1) (2 * k),
        if i ∈ stableMeanSubset X S_cov lam0 k R ℓ then 1 else 0 := rfl

/-- Normalizing constant $Z = \sum_{i \in [n_1]} c_i$ in `StableMean` (Algorithm 5, Line 9). -/
def stableMeanNormConst {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) : ℕ :=
  ∑ i : Fin n₁, stableMeanCount X S_cov lam0 k R i

theorem stableMeanNormConst_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) :
    stableMeanNormConst X S_cov lam0 k R = ∑ i : Fin n₁, stableMeanCount X S_cov lam0 k R i := rfl

/-- Normalized weight $v_i = c_i / Z$ (with $v_i = 0$ if $Z = 0$) in `StableMean`
(Algorithm 5, Line 11). -/
def stableMeanWeight {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) (i : Fin n₁) : ℝ :=
  if stableMeanNormConst X S_cov lam0 k R = 0 then 0
  else (stableMeanCount X S_cov lam0 k R i : ℝ) / (stableMeanNormConst X S_cov lam0 k R : ℝ)

theorem stableMeanWeight_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) (i : Fin n₁) :
    stableMeanWeight X S_cov lam0 k R i =
      if stableMeanNormConst X S_cov lam0 k R = 0 then 0
      else (stableMeanCount X S_cov lam0 k R i : ℝ) /
        (stableMeanNormConst X S_cov lam0 k R : ℝ) := rfl

/-- `StableMean` (Algorithm 5): returns $(v, \mathrm{Score}_2) \in \mathbb{R}^{n_1} \times
\mathbb{N}$. -/
def stableMean {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) :
    (Fin n₁ → ℝ) × ℕ :=
  (stableMeanWeight X S_cov lam0 k R, stableMeanScore X S_cov lam0 k R)

theorem stableMean_def {n₁ d : ℕ} (X : Fin n₁ → EuclideanSpace ℝ (Fin d))
    (S_cov : Matrix (Fin d) (Fin d) ℝ) (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁)) :
    stableMean X S_cov lam0 k R =
      (stableMeanWeight X S_cov lam0 k R, stableMeanScore X S_cov lam0 k R) := rfl

/-- Weighted empirical mean $\widehat{\mu} = \sum_{i \in [n_1]} v_i X_i$. -/
def weightedMean {n₁ d : ℕ} (v : Fin n₁ → ℝ) (X : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n₁, v i • X i

theorem weightedMean_def {n₁ d : ℕ} (v : Fin n₁ → ℝ) (X : Fin n₁ → EuclideanSpace ℝ (Fin d)) :
    weightedMean v X = ∑ i : Fin n₁, v i • X i := rfl

end StableMeanDefs

/-! ### 4. Propose-Test-Release (`bhsPTR`) and Full Algorithms 1 and 2 -/

section PTRAndSamplerDefs

/-- Binary output type $\{\mathtt{Pass}, \mathtt{Fail}\}$ of the Propose-Test-Release step. -/
inductive PTRStatus : Type
  /-- The PTR check succeeded (`Pass`). -/
  | pass : PTRStatus
  /-- The PTR check aborted (`Fail`). -/
  | fail : PTRStatus
  deriving DecidableEq

/-- Explicit finite enumeration of `PTRStatus`. -/
instance instFintypePTRStatus : Fintype PTRStatus :=
  ⟨{PTRStatus.pass, PTRStatus.fail}, fun s ↦ by cases s <;> simp⟩

/-- Discrete measurable space on `PTRStatus`. -/
instance instMeasurableSpacePTRStatus : MeasurableSpace PTRStatus := ⊤

/-- Discrete measurable space typeclass on `PTRStatus`. -/
instance instDiscreteMeasurableSpacePTRStatus : DiscreteMeasurableSpace PTRStatus :=
  ⟨fun _ ↦ trivial⟩

/-- Truncated-Laplace half-width $B = \frac{\Delta}{\varepsilon} \log\!\left(1 +
\frac{e^\varepsilon - 1}{2\delta}\right)$ for sensitivity $\Delta > 0$ and parameters
$\varepsilon, \delta > 0$. -/
def ptrHalfWidth (Δ ε δ : ℝ) : ℝ :=
  if 0 < Δ ∧ 0 < ε ∧ 0 < δ then (Δ / ε) * Real.log (1 + (Real.exp ε - 1) / (2 * δ)) else 0

theorem ptrHalfWidth_def (Δ ε δ : ℝ) :
    ptrHalfWidth Δ ε δ =
      if 0 < Δ ∧ 0 < ε ∧ 0 < δ then
        (Δ / ε) * Real.log (1 + (Real.exp ε - 1) / (2 * δ))
      else 0 := rfl

/-- Pass probability $p(z) = \mathbb{P}[z + \eta \le B]$ under $\eta \sim \mathrm{TruncLap}(\Delta /
\varepsilon, [-B, B])$. -/
def ptrPassProb (Δ ε δ z : ℝ) : ℝ :=
  if 0 < Δ ∧ 0 < ε ∧ 0 < δ then
    let B := ptrHalfWidth Δ ε δ
    if z ≤ 0 then 1
    else if z ≤ B then 1 - (δ / (Real.exp ε - 1)) * (Real.exp (ε * z / Δ) - 1)
    else if z ≤ 2 * B then (δ / (Real.exp ε - 1)) * (Real.exp (ε * (2 * B - z) / Δ) - 1)
    else 0
  else if z ≤ 0 then 1 else 0

theorem ptrPassProb_def (Δ ε δ z : ℝ) :
    ptrPassProb Δ ε δ z =
      if 0 < Δ ∧ 0 < ε ∧ 0 < δ then
        let B := ptrHalfWidth Δ ε δ
        if z ≤ 0 then 1
        else if z ≤ B then 1 - (δ / (Real.exp ε - 1)) * (Real.exp (ε * z / Δ) - 1)
        else if z ≤ 2 * B then (δ / (Real.exp ε - 1)) * (Real.exp (ε * (2 * B - z) / Δ) - 1)
        else 0
      else if z ≤ 0 then 1 else 0 := rfl

/-- Propose-Test-Release mechanism $\mathcal{M}_{\mathrm{PTR}}^{(\varepsilon, \delta)}$
parameterized by sensitivity $\Delta$ (Lemma 3.4). -/
def bhsPTR (Δ ε δ z : ℝ) : Measure PTRStatus :=
  ENNReal.ofReal (ptrPassProb Δ ε δ z) • Measure.dirac PTRStatus.pass +
    ENNReal.ofReal (1 - ptrPassProb Δ ε δ z) • Measure.dirac PTRStatus.fail

theorem bhsPTR_def (Δ ε δ z : ℝ) :
    bhsPTR Δ ε δ z =
      ENNReal.ofReal (ptrPassProb Δ ε δ z) • Measure.dirac PTRStatus.pass +
        ENNReal.ofReal (1 - ptrPassProb Δ ε δ z) • Measure.dirac PTRStatus.fail := rfl

/-- `Option Unit` halting gate corresponding to `bhsPTR`: maps `pass` to `some ()` and `fail` to
`none`, for direct use with `composeWithHalting`. -/
def bhsPTRGate (Δ ε δ z : ℝ) : Measure (Option Unit) :=
  (bhsPTR Δ ε δ z).map fun s ↦ match s with
    | PTRStatus.pass => some ()
    | PTRStatus.fail => none

theorem bhsPTRGate_def (Δ ε δ z : ℝ) :
    bhsPTRGate Δ ε δ z =
      (bhsPTR Δ ε δ z).map fun s ↦ match s with
        | PTRStatus.pass => some ()
        | PTRStatus.fail => none := rfl

/-- Uniform probability measure over subsets $R \subseteq [n_1]$ of size $\min(M, n_1)$. When
$M \le n_1$, this is literally $\mathcal{U}(\{R' \subseteq [n_1] : |R'| = M\})$. -/
def uniformRefSetMeasure (n₁ M : ℕ) : Measure (Finset (Fin n₁)) :=
  let S := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
  (S.card : ℝ≥0∞)⁻¹ • ∑ R ∈ S, Measure.dirac R

theorem uniformRefSetMeasure_def (n₁ M : ℕ) :
    uniformRefSetMeasure n₁ M =
      let S := (Finset.univ : Finset (Fin n₁)).powersetCard (min M n₁)
      (S.card : ℝ≥0∞)⁻¹ • ∑ R ∈ S, Measure.dirac R := rfl

/-- Discretization parameter $k = \lceil \frac{6 \log(6/\delta)}{\varepsilon} \rceil + 4$ as written
in Algorithm 1 and Algorithm 2. -/
def paperDiscretizationK (ε δ : ℝ) : ℕ :=
  Nat.ceil (6 * Real.log (6 / δ) / ε) + 4

theorem paperDiscretizationK_def (ε δ : ℝ) :
    paperDiscretizationK ε δ = Nat.ceil (6 * Real.log (6 / δ) / ε) + 4 := rfl

/-- Repaired sensitivity-2 discretization parameter
$k = \lceil \frac{12 \log(6/\delta)}{\varepsilon} \rceil + 4$ ensuring
$\mathcal{M}_{\mathrm{PTR}}^{(\varepsilon/3, \delta/6)}(z) = \mathtt{Fail}$ for all $z \ge k$. -/
def ptrDiscretizationK (ε δ : ℝ) : ℕ :=
  Nat.ceil (12 * Real.log (6 / δ) / ε) + 4

theorem ptrDiscretizationK_def (ε δ : ℝ) :
    ptrDiscretizationK ε δ = Nat.ceil (12 * Real.log (6 / δ) / ε) + 4 := rfl

/-- Reference-set cardinality $M = 6 k + \lceil 18 \log(\frac{16 n}{\delta}) \rceil$ in Algorithm 1
and Algorithm 2. -/
def refSetSizeM (n k : ℕ) (δ : ℝ) : ℕ :=
  6 * k + Nat.ceil (18 * Real.log (16 * (n : ℝ) / δ))

theorem refSetSizeM_def (n k : ℕ) (δ : ℝ) :
    refSetSizeM n k δ = 6 * k + Nat.ceil (18 * Real.log (16 * (n : ℝ) / δ)) := rfl

/-- Post-PTR spherical release distribution $\widehat{\mu} + \sqrt{(1 - \frac{1}{n_1}) n_2}\, W z$
for $z \sim \mathcal{U}(\mathbb{S}^{n_2 - 1})$ (Algorithm 2, Lines 12–14). -/
def sphericalReleaseMeasure (n₁ n₂ d : ℕ) (μ_hat : EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin n₂) ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin n₂))).map
    fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦
      μ_hat + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) • W.toEuclideanLin z.1

theorem sphericalReleaseMeasure_def (n₁ n₂ d : ℕ) (μ_hat : EuclideanSpace ℝ (Fin d))
    (W : Matrix (Fin d) (Fin n₂) ℝ) :
    sphericalReleaseMeasure n₁ n₂ d μ_hat W =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin n₂))).map
        fun z : sphere (0 : EuclideanSpace ℝ (Fin n₂)) 1 ↦
          μ_hat + Real.sqrt ((1 - 1 / (n₁ : ℝ)) * (n₂ : ℝ)) • W.toEuclideanLin z.1 := rfl

/-- Condition $\Psi(X, R)$ from Section 4.3: both `StableCov` and `StableMean` scores are strictly
below $k$, and $R$ is degree-representative for $(X_{\le n_1}, \widehat{\Sigma}, \lambda_0)$. -/
def SamplerCondition {n₁ n₂ d : ℕ} (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁))
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) : Prop :=
  let (W, score₁) := stableCov (covSlice X) lam0 k
  let S_hat := stableCovEst W
  let (_, score₂) := stableMean (meanSlice X) S_hat lam0 k R
  score₁ < k ∧ score₂ < k ∧ IsDegreeRepresentative (meanSlice X) S_hat lam0 R

theorem samplerCondition_def {n₁ n₂ d : ℕ} (lam0 : ℝ) (k : ℕ) (R : Finset (Fin n₁))
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) :
    SamplerCondition lam0 k R X ↔
      let (W, score₁) := stableCov (covSlice X) lam0 k
      let S_hat := stableCovEst W
      let (_, score₂) := stableMean (meanSlice X) S_hat lam0 k R
      score₁ < k ∧ score₂ < k ∧ IsDegreeRepresentative (meanSlice X) S_hat lam0 R := Iff.rfl

/-- Algorithm 2 (`UnbndGaussSampl`) conditioned on a fixed reference set $R \subseteq [n_1]$. -/
def unboundedGaussianSamplerGivenRef {n₁ n₂ d : ℕ} (Δ lam0 : ℝ) (k : ℕ) (ε δ : ℝ)
    (R : Finset (Fin n₁)) :
    (Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) →
      Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  composeWithHalting
    (fun X ↦
      let (W, score₁) := stableCov (covSlice X) lam0 k
      let (_, score₂) := stableMean (meanSlice X) (stableCovEst W) lam0 k R
      bhsPTRGate Δ (ε / 3) (δ / 6) ((max score₁ score₂ : ℕ) : ℝ))
    (fun X _ ↦
      let (W, _) := stableCov (covSlice X) lam0 k
      let (v, _) := stableMean (meanSlice X) (stableCovEst W) lam0 k R
      sphericalReleaseMeasure n₁ n₂ d (weightedMean v (meanSlice X)) W)

theorem unboundedGaussianSamplerGivenRef_def {n₁ n₂ d : ℕ} (Δ lam0 : ℝ) (k : ℕ) (ε δ : ℝ)
    (R : Finset (Fin n₁)) (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) :
    unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X =
      composeWithHalting
        (fun X' ↦
          let (W, score₁) := stableCov (covSlice X') lam0 k
          let (_, score₂) := stableMean (meanSlice X') (stableCovEst W) lam0 k R
          bhsPTRGate Δ (ε / 3) (δ / 6) ((max score₁ score₂ : ℕ) : ℝ))
        (fun X' _ ↦
          let (W, _) := stableCov (covSlice X') lam0 k
          let (v, _) := stableMean (meanSlice X') (stableCovEst W) lam0 k R
          sphericalReleaseMeasure n₁ n₂ d (weightedMean v (meanSlice X')) W) X := rfl

/-- **Unbounded Gaussian Sampler** (`UnbndGaussSampl`, Algorithm 2): draws
$R \sim \mathcal{U}(\{R' \subseteq [n_1] : |R'| = \min(M, n_1)\})$ and executes
`unboundedGaussianSamplerGivenRef`. -/
def unboundedGaussianSampler {n₁ n₂ d : ℕ} (Δ lam0 : ℝ) (k M : ℕ) (ε δ : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) :
    Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  (uniformRefSetMeasure n₁ M).bind fun R ↦
    unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X

theorem unboundedGaussianSampler_def {n₁ n₂ d : ℕ} (Δ lam0 : ℝ) (k M : ℕ) (ε δ : ℝ)
    (X : Fin (n₁ + 2 * n₂) → EuclideanSpace ℝ (Fin d)) :
    unboundedGaussianSampler Δ lam0 k M ε δ X =
      (uniformRefSetMeasure n₁ M).bind fun R ↦
        unboundedGaussianSamplerGivenRef Δ lam0 k ε δ R X := rfl

/-- **Covariance-Aware Mean Estimator** (`CovAwMeanEst`, Algorithm 1): computes `StableCov` and
`StableMean` on the full dataset $X \in (\mathbb{R}^d)^n$, runs the PTR check, and outputs a draw
from $\mathcal{N}(\widehat{\mu}, c^2 \widehat{\Sigma})$ on `Pass` or `none` (`Fail`) otherwise. -/
def covAwMeanEst {n d : ℕ} (Δ lam0 : ℝ) (k M : ℕ) (ε δ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : Measure (Option (EuclideanSpace ℝ (Fin d))) :=
  let c_sq : ℝ := 720 * Real.exp 2 * lam0 * Real.log (12 / δ) / (ε ^ 2 * (n : ℝ) ^ 2)
  (uniformRefSetMeasure n M).bind fun R ↦
    composeWithHalting
      (fun X' ↦
        let (W, score₁) := stableCovGeneral X' lam0 k
        let (_, score₂) := stableMean X' (stableCovEst W) lam0 k R
        bhsPTRGate Δ (ε / 3) (δ / 6) ((max score₁ score₂ : ℕ) : ℝ))
      (fun X' _ ↦
        let (W, _) := stableCovGeneral X' lam0 k
        let S_hat := stableCovEst W
        let (v, _) := stableMean X' S_hat lam0 k R
        multivariateGaussian (weightedMean v X') (c_sq • S_hat)) X

theorem covAwMeanEst_def {n d : ℕ} (Δ lam0 : ℝ) (k M : ℕ) (ε δ : ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    covAwMeanEst Δ lam0 k M ε δ X =
      let c_sq : ℝ := 720 * Real.exp 2 * lam0 * Real.log (12 / δ) / (ε ^ 2 * (n : ℝ) ^ 2)
      (uniformRefSetMeasure n M).bind fun R ↦
        composeWithHalting
          (fun X' ↦
            let (W, score₁) := stableCovGeneral X' lam0 k
            let (_, score₂) := stableMean X' (stableCovEst W) lam0 k R
            bhsPTRGate Δ (ε / 3) (δ / 6) ((max score₁ score₂ : ℕ) : ℝ))
          (fun X' _ ↦
            let (W, _) := stableCovGeneral X' lam0 k
            let S_hat := stableCovEst W
            let (v, _) := stableMean X' S_hat lam0 k R
            multivariateGaussian (weightedMean v X') (c_sq • S_hat)) X := rfl

end PTRAndSamplerDefs

end Papers.arxiv_2503_01766
end
