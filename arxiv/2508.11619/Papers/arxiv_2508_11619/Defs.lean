module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.DefsVine
public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Statistics.TimeSeries.Mixing
public import PaperLib.Statistics.TimeSeries.MixingMoments
public import PaperLib.Statistics.TimeSeries.BetaMixing
public import PaperLib.Statistics.Whitening.Basic
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Factor Model, PCA, Empirical Processes, Entropy, and Regularity Assumptions (`arxiv-2508.11619`)

This module defines the approximate factor model (`eq3.1`–`eq3.2`), PCA estimators and rotation
matrices (`icScore`, `eq4.1`, `V_0`, `R_0`), projected empirical CDFs (`eq3.3`, `L549`–`L550`),
kernel density and differential entropy estimators (`L339`–`L344`), quasi-likelihoods (`eq.LLH`,
`eq2.7`), Z-estimation equations (`eq4.7`), stochastic order notions (`O_P`, `o_P`, `≪`), and
`Assumption 1`, `Assumption 2`, and `Assumption 3`
for Jialing Han and Yu-Ning Li, *Approximate Factor Model with S-vine Copula Structure*
(`arXiv:2508.11619v1`).
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Convergence in Probability and Stochastic Order Notation -/

/-- Convergence in probability along a filter `l` (`TendstoInMeasure`). -/
def TendstoInProb {ι Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) (X : ι → Ω → E) (l : Filter ι) (Y : Ω → E) : Prop :=
  MeasureTheory.TendstoInMeasure μ X l Y

theorem tendstoInProb_def {ι Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]
    (μ : Measure Ω) (X : ι → Ω → E) (l : Filter ι) (Y : Ω → E) :
    TendstoInProb μ X l Y = MeasureTheory.TendstoInMeasure μ X l Y := (rfl)

theorem tendstoInProb_iff_measureReal {ι Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : ι → Ω → E) (l : Filter ι) (Y : Ω → E) :
    TendstoInProb μ X l Y ↔
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ.real {ω | ε ≤ dist (X i ω) (Y ω)}) l (𝓝 0) :=
  MeasureTheory.tendstoInMeasure_iff_measureReal_dist

/-- Stochastic boundedness `X i = O_P(r i)` along filter `l`. -/
def IsBigOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : Filter ι)
    (X : ι → Ω → ℝ) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, μ.real {ω | C * |r i| < |X i ω|} < ε

theorem isBigOProb_def {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : Filter ι)
    (X : ι → Ω → ℝ) (r : ι → ℝ) :
    IsBigOProb μ l X r =
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, μ.real {ω | C * |r i| < |X i ω|} < ε) :=
  (rfl)

theorem isBigOProb_iff {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : Filter ι)
    (X : ι → Ω → ℝ) (r : ι → ℝ) :
    IsBigOProb μ l X r ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, μ.real {ω | C * |r i| < |X i ω|} < ε :=
  Iff.rfl

/-- Little-o in probability `X i = o_P(r i)` along filter `l`. -/
def IsSmallOProb {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : Filter ι)
    (X : ι → Ω → ℝ) (r : ι → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, μ.real {ω | δ * |r i| < |X i ω|} < ε

theorem isSmallOProb_def {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : Filter ι)
    (X : ι → Ω → ℝ) (r : ι → ℝ) :
    IsSmallOProb μ l X r =
      (∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
        μ.real {ω | δ * |r i| < |X i ω|} < ε) := (rfl)

theorem isSmallOProb_iff {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (l : Filter ι)
    (X : ι → Ω → ℝ) (r : ι → ℝ) :
    IsSmallOProb μ l X r ↔
      ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
        μ.real {ω | δ * |r i| < |X i ω|} < ε := Iff.rfl

/-- Asymptotic dominance `a ≪ b` along filter `l`: eventually `0 < a`, `0 < b`, and
`a i / b i → 0`. -/
def IsMuchLess {ι : Type*} (l : Filter ι) (a b : ι → ℝ) : Prop :=
  (∀ᶠ i in l, 0 < a i ∧ 0 < b i) ∧ Tendsto (fun i ↦ a i / b i) l (𝓝 0)

theorem isMuchLess_def {ι : Type*} (l : Filter ι) (a b : ι → ℝ) :
    IsMuchLess l a b =
      ((∀ᶠ i in l, 0 < a i ∧ 0 < b i) ∧ Tendsto (fun i ↦ a i / b i) l (𝓝 0)) := (rfl)

theorem isMuchLess_iff {ι : Type*} (l : Filter ι) (a b : ι → ℝ) :
    IsMuchLess l a b ↔
      (∀ᶠ i in l, 0 < a i ∧ 0 < b i) ∧ Tendsto (fun i ↦ a i / b i) l (𝓝 0) := Iff.rfl

/-! ### 2. Vector/Matrix Norms, Factor Process & PCA Estimators -/

/-- Squared Euclidean norm `∑ i, (v i)^2` of a vector `v : Fin n → ℝ`. -/
def vecSqNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

@[simp]
lemma vecSqNorm_apply {n : ℕ} (v : Fin n → ℝ) : vecSqNorm v = ∑ i : Fin n, (v i) ^ 2 := (rfl)

/-- Euclidean 2-norm `√(∑ i, (v i)^2)` of a vector `v : Fin n → ℝ`. -/
def vecNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (vecSqNorm v)

@[simp]
lemma vecNorm_apply {n : ℕ} (v : Fin n → ℝ) : vecNorm v = Real.sqrt (vecSqNorm v) := (rfl)

lemma vecNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

lemma vecNorm_eq_euclideanNorm {n : ℕ} (v : Fin n → ℝ) :
    vecNorm v = ‖WithLp.toLp 2 v‖ := by
  simp [vecNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

/-- Rank-one outer product `v * vᵀ` of `v : Fin n → ℝ`. -/
def outerProd {n : ℕ} (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v i * v j

@[simp]
lemma outerProd_apply {n : ℕ} (v : Fin n → ℝ) (i j : Fin n) :
    outerProd v i j = v i * v j := (rfl)

/-- Sample second moment matrix `N⁻¹ ∑_{i=0}^{N-1} λ_i λ_iᵀ` of factor loadings. -/
def sampleLoadingsCov {K : ℕ} (loadings : ℕ → Fin K → ℝ) (N : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, outerProd (loadings i.1)

theorem sampleLoadingsCov_def {K : ℕ} (loadings : ℕ → Fin K → ℝ) (N : ℕ) :
    sampleLoadingsCov loadings N = ((N : ℝ)⁻¹) • ∑ i : Fin N, outerProd (loadings i.1) := (rfl)

/-- Infinite-horizon approximate factor process generating `X_{t, i} = λ_iᵀ F_t + ε_{t, i}`
(`eq3.1`–`eq3.2`, L246–254). -/
structure ApproxFactorProcess (Ω : Type*) (K : ℕ) where
  /-- Latent factor process `F_t : Ω → ℝ^K` indexed by `t : ℤ`. -/
  F : ℤ → Ω → Fin K → ℝ
  /-- Factor loadings `λ_i : ℝ^K` indexed by cross-sectional unit `i : ℕ`. -/
  loadings : ℕ → Fin K → ℝ
  /-- Idiosyncratic error process `ε_{t, i} : Ω → ℝ`. -/
  eps : ℤ → ℕ → Ω → ℝ

/-- Observed `T × N` data matrix `X = F Λᵀ + ε` (`eq3.2`, L252) on sample `t = 1..T`,
`i = 1..N`. -/
def ApproxFactorProcess.obs {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K)
    (N T : ℕ) (ω : Ω) : Matrix (Fin T) (Fin N) ℝ :=
  Matrix.of fun t i ↦
    (∑ k : Fin K, M.loadings i.1 k * M.F ((t.1 : ℤ) + 1) ω k) + M.eps ((t.1 : ℤ) + 1) i.1 ω

@[simp]
lemma ApproxFactorProcess.obs_apply {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K)
    (N T : ℕ) (ω : Ω) (t : Fin T) (i : Fin N) :
    M.obs N T ω t i =
      (∑ k : Fin K, M.loadings i.1 k * M.F ((t.1 : ℤ) + 1) ω k) + M.eps ((t.1 : ℤ) + 1) i.1 ω :=
  (rfl)

/-- Sample `T × K` matrix of realized true latent factors `(F_1, ..., F_T)ᵀ`. -/
def ApproxFactorProcess.factorMat {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K)
    (T : ℕ) (ω : Ω) : Matrix (Fin T) (Fin K) ℝ :=
  Matrix.of fun t k ↦ M.F ((t.1 : ℤ) + 1) ω k

@[simp]
lemma ApproxFactorProcess.factorMat_apply {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K)
    (T : ℕ) (ω : Ω) (t : Fin T) (k : Fin K) :
    M.factorMat T ω t k = M.F ((t.1 : ℤ) + 1) ω k := (rfl)

/-- Normalized PCA Gram matrix `X * Xᵀ / (T * N)` (`L301`, `L521`). -/
def pcaSampleGram {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  (((T : ℝ) * (N : ℝ))⁻¹) • (X * Xᵀ)

theorem pcaSampleGram_def {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) :
    pcaSampleGram X = (((T : ℝ) * (N : ℝ))⁻¹) • (X * Xᵀ) := (rfl)

lemma isHermitian_pcaSampleGram {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) :
    (pcaSampleGram X).IsHermitian := by
  ext i j
  simp [pcaSampleGram, Matrix.mul_apply, mul_comm]

/-- Decreasingly ordered `i`-th eigenvalue `ṽ_i` of `X * Xᵀ / (T * N)` (`L301`, `L1184`). -/
def sampleGramEig {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (i : Fin T) : ℝ :=
  (isHermitian_pcaSampleGram X).eigenvalues₀
    (finCongr (Fintype.card_fin T).symm i)

theorem sampleGramEig_def {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (i : Fin T) :
    sampleGramEig X i =
      (isHermitian_pcaSampleGram X).eigenvalues₀
        (finCongr (Fintype.card_fin T).symm i) := (rfl)

lemma sampleGramEig_antitone {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) :
    Antitone (sampleGramEig X) := by
  intro i j hij
  exact (isHermitian_pcaSampleGram X).eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)

/-- Diagonal `K × K` matrix `V_{NT}` of the `K` largest eigenvalues of `X * Xᵀ / (T * N)`
(`L521`). -/
def pcaEigMat {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (K : ℕ) (hKT : K ≤ T) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (fun k : Fin K ↦ sampleGramEig X (Fin.castLE hKT k))

theorem pcaEigMat_def {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (K : ℕ) (hKT : K ≤ T) :
    pcaEigMat X K hKT =
      Matrix.diagonal (fun k : Fin K ↦ sampleGramEig X (Fin.castLE hKT k)) := (rfl)

/-- Sign-normalization predicate (`L301`): the first nonzero entry of `v` is strictly positive. -/
def IsFirstNonzeroPos {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ t : Fin n, (∀ s : Fin n, s < t → v s = 0) → v t ≠ 0 → 0 < v t

theorem isFirstNonzeroPos_def {n : ℕ} (v : Fin n → ℝ) :
    IsFirstNonzeroPos v =
      (∀ t : Fin n, (∀ s : Fin n, s < t → v s = 0) → v t ≠ 0 → 0 < v t) := (rfl)

/-- Unconstrained PCA eigenvector relation (`L300`–`L301`): columns of `Fhat` are `√T`-scaled
orthonormal eigenvectors of `pcaSampleGram X` matching the top `K` eigenvalues `pcaEigMat`. -/
def IsRawPCAFactors {T N K : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hKT : K ≤ T)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) : Prop :=
  pcaSampleGram X * Fhat = Fhat * pcaEigMat X K hKT ∧
    Fhatᵀ * Fhat = (T : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ)

theorem isRawPCAFactors_def {T N K : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hKT : K ≤ T)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) :
    IsRawPCAFactors X hKT Fhat =
      (pcaSampleGram X * Fhat = Fhat * pcaEigMat X K hKT ∧
        Fhatᵀ * Fhat = (T : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ)) := (rfl)

/-- Sign-normalized PCA factor matrix (`L300`–`L301`): raw PCA relation together with positive
first nonzero entry in each column. -/
def IsPCAFactors {T N K : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hKT : K ≤ T)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) : Prop :=
  IsRawPCAFactors X hKT Fhat ∧ ∀ k : Fin K, IsFirstNonzeroPos (fun t ↦ Fhat t k)

theorem isPCAFactors_def {T N K : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hKT : K ≤ T)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) :
    IsPCAFactors X hKT Fhat =
      (IsRawPCAFactors X hKT Fhat ∧ ∀ k : Fin K, IsFirstNonzeroPos (fun t ↦ Fhat t k)) := (rfl)

/-- PCA factor loading estimator `Λ̂ = Xᵀ * F̂ / T` (`L301`). -/
def pcaLoadings {T N K : ℕ} (X : Matrix (Fin T) (Fin N) ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) : Matrix (Fin N) (Fin K) ℝ :=
  ((T : ℝ)⁻¹) • (Xᵀ * Fhat)

theorem pcaLoadings_def {T N K : ℕ} (X : Matrix (Fin T) (Fin N) ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) :
    pcaLoadings X Fhat = ((T : ℝ)⁻¹) • (Xᵀ * Fhat) := (rfl)

/-- Bai–Ng information criterion `IC(k)` (`L304`). -/
def icScore {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (k : ℕ)
    (Fhat : Matrix (Fin T) (Fin k) ℝ) (Lhat : Matrix (Fin N) (Fin k) ℝ) : ℝ :=
  Real.log (∑ t : Fin T, ∑ i : Fin N, (X t i - (Fhat * Lhatᵀ) t i) ^ 2) +
    (k : ℝ) * (((T + N : ℝ) / ((T : ℝ) * (N : ℝ))) * Real.log (min (T : ℝ) (N : ℝ)))

theorem icScore_def {T N : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (k : ℕ)
    (Fhat : Matrix (Fin T) (Fin k) ℝ) (Lhat : Matrix (Fin N) (Fin k) ℝ) :
    icScore X k Fhat Lhat =
      Real.log (∑ t : Fin T, ∑ i : Fin N, (X t i - (Fhat * Lhatᵀ) t i) ^ 2) +
        (k : ℝ) * (((T + N : ℝ) / ((T : ℝ) * (N : ℝ))) * Real.log (min (T : ℝ) (N : ℝ))) :=
  (rfl)

/-- Stochastic PCA rotation matrix `R_{NT}` (`eq4.1`, L519):
`V_{NT}⁻¹ * (T⁻¹ * F̂ᵀ * F) * (N⁻¹ ∑ λ_i λ_iᵀ)`. -/
def rotMatrixNT {T N K : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hKT : K ≤ T)
    (Fhat Fmat : Matrix (Fin T) (Fin K) ℝ) (loadings : ℕ → Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  (pcaEigMat X K hKT)⁻¹ * (((T : ℝ)⁻¹) • (Fhatᵀ * Fmat)) * sampleLoadingsCov loadings N

theorem rotMatrixNT_def {T N K : ℕ} (X : Matrix (Fin T) (Fin N) ℝ) (hKT : K ≤ T)
    (Fhat Fmat : Matrix (Fin T) (Fin K) ℝ) (loadings : ℕ → Fin K → ℝ) :
    rotMatrixNT X hKT Fhat Fmat loadings =
      (pcaEigMat X K hKT)⁻¹ * (((T : ℝ)⁻¹) • (Fhatᵀ * Fmat)) * sampleLoadingsCov loadings N :=
  (rfl)

/-- Population matrix `Σ_Λ^{1/2} Σ_F Σ_Λ^{1/2}` (`Assumption 1(vi)`, L496; `Prop 1`, L538). -/
def popGramMat {K : ℕ} (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.covSqrt SigmaL * SigmaF * Matrix.covSqrt SigmaL

theorem popGramMat_def {K : ℕ} (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) :
    popGramMat SigmaL SigmaF = Matrix.covSqrt SigmaL * SigmaF * Matrix.covSqrt SigmaL := (rfl)

lemma isHermitian_popGramMat {K : ℕ} {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ}
    (hF : SigmaF.IsHermitian) : (popGramMat SigmaL SigmaF).IsHermitian := by
  have hL : (Matrix.covSqrt SigmaL).IsHermitian := Matrix.isSymm_covSqrt SigmaL
  rw [Matrix.IsHermitian, popGramMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hL.eq, hF.eq, Matrix.mul_assoc]

/-- Population limiting rotation matrix `R_0 = V_0^{-1/2} U_0ᵀ Σ_Λ^{1/2}` (`Prop 1`, L537–540,
with `U_0 = diag(...)` typo repaired to `V_0 = diag(v_{1,0}, ..., v_{K,0})`). -/
def rotMatrix0 {K : ℕ} (SigmaL : Matrix (Fin K) (Fin K) ℝ) (v0 : Fin K → ℝ)
    (U0 : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (v0 i))⁻¹) * U0ᵀ * Matrix.covSqrt SigmaL

theorem rotMatrix0_def {K : ℕ} (SigmaL : Matrix (Fin K) (Fin K) ℝ) (v0 : Fin K → ℝ)
    (U0 : Matrix (Fin K) (Fin K) ℝ) :
    rotMatrix0 SigmaL v0 U0 =
      Matrix.diagonal (fun i ↦ (Real.sqrt (v0 i))⁻¹) * U0ᵀ * Matrix.covSqrt SigmaL := (rfl)

/-- Diagonal limiting eigenvalue matrix `V_0 = diag(v_{1,0}, ..., v_{K,0})` (`L540` repaired). -/
def limitEigMat {K : ℕ} (v0 : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal v0

theorem limitEigMat_def {K : ℕ} (v0 : Fin K → ℝ) :
    limitEigMat v0 = Matrix.diagonal v0 := (rfl)

/-! ### 3. Empirical Processes, Kernel Entropy Estimators & Likelihoods -/

/-- Projected empirical distribution with `(T + 1)⁻¹` denominator (`eq3.3`, L332). -/
def hatGPlusOne {T K : ℕ} (h : Fin K → ℝ) (Fhat : Matrix (Fin T) (Fin K) ℝ)
    (x : ℝ) : ℝ :=
  ((T + 1 : ℝ))⁻¹ * ∑ t : Fin T, if (∑ k : Fin K, h k * Fhat t k) ≤ x then 1 else 0

theorem hatGPlusOne_def {T K : ℕ} (h : Fin K → ℝ) (Fhat : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) :
    hatGPlusOne h Fhat x =
      ((T + 1 : ℝ))⁻¹ * ∑ t : Fin T, if (∑ k : Fin K, h k * Fhat t k) ≤ x then 1 else 0 :=
  (rfl)

/-- Marked empirical distribution `Ĝ_j(x; θ_H)` with `T⁻¹` denominator (`L549`, `L1473`). -/
def hatG {T K : ℕ} (h : Fin K → ℝ) (Fhat : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, if (∑ k : Fin K, h k * Fhat t k) ≤ x then 1 else 0

theorem hatG_def {T K : ℕ} (h : Fin K → ℝ) (Fhat : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) :
    hatG h Fhat x =
      (T : ℝ)⁻¹ * ∑ t : Fin T, if (∑ k : Fin K, h k * Fhat t k) ≤ x then 1 else 0 := (rfl)

/-- Oracle empirical distribution `G̃_j(x; θ_H)` evaluated on rotated true factors `R_0 F_t`
(`L550`, `L1475`). -/
def tildeG {T K : ℕ} (h : Fin K → ℝ) (Frot : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, if (∑ k : Fin K, h k * Frot t k) ≤ x then 1 else 0

theorem tildeG_def {T K : ℕ} (h : Fin K → ℝ) (Frot : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) :
    tildeG h Frot x =
      (T : ℝ)⁻¹ * ∑ t : Fin T, if (∑ k : Fin K, h k * Frot t k) ≤ x then 1 else 0 := (rfl)

/-- Kernel density estimator `ĝ_j(x; θ_H)` (`L339`). -/
def hatDensity {T K : ℕ} (W : ℝ → ℝ) (b : ℝ) (h : Fin K → ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) : ℝ :=
  ((T : ℝ) * b)⁻¹ * ∑ s : Fin T, W (((∑ k : Fin K, h k * Fhat s k) - x) / b)

theorem hatDensity_def {T K : ℕ} (W : ℝ → ℝ) (b : ℝ) (h : Fin K → ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) :
    hatDensity W b h Fhat x =
      ((T : ℝ) * b)⁻¹ * ∑ s : Fin T, W (((∑ k : Fin K, h k * Fhat s k) - x) / b) := (rfl)

/-- Leave-one-out kernel density estimator `ĝ_{jt}(x; θ_H)` (`L341`). -/
def hatDensityLOO {T K : ℕ} (W : ℝ → ℝ) (b : ℝ) (h : Fin K → ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) (t : Fin T) (x : ℝ) : ℝ :=
  (((T - 1 : ℕ) : ℝ) * b)⁻¹ *
    ∑ s ∈ Finset.univ.erase t, W (((∑ k : Fin K, h k * Fhat s k) - x) / b)

theorem hatDensityLOO_def {T K : ℕ} (W : ℝ → ℝ) (b : ℝ) (h : Fin K → ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) (t : Fin T) (x : ℝ) :
    hatDensityLOO W b h Fhat t x =
      (((T - 1 : ℕ) : ℝ) * b)⁻¹ *
        ∑ s ∈ Finset.univ.erase t, W (((∑ k : Fin K, h k * Fhat s k) - x) / b) := (rfl)

/-- Leave-one-out kernel entropy estimator `L̂_{G_j}(θ_H)` (`L344`). -/
def hatEntropy {T K : ℕ} (W : ℝ → ℝ) (b : ℝ) (h : Fin K → ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t : Fin T, Real.log (hatDensityLOO W b h Fhat t (∑ k : Fin K, h k * Fhat t k))

theorem hatEntropy_def {T K : ℕ} (W : ℝ → ℝ) (b : ℝ) (h : Fin K → ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) :
    hatEntropy W b h Fhat =
      (T : ℝ)⁻¹ * ∑ t : Fin T,
        Real.log (hatDensityLOO W b h Fhat t (∑ k : Fin K, h k * Fhat t k)) := (rfl)

/-- Pseudo-observations `Û_t(θ_H)` constructed from `(T + 1)⁻¹` empirical CDFs (`L336`). -/
def pseudoObs {T K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) (t : Fin T) (j : Fin K) : ℝ :=
  hatGPlusOne (fun r ↦ H r j) Fhat (∑ r : Fin K, H r j * Fhat t r)

@[simp]
lemma pseudoObs_apply {T K : ℕ} (H : Matrix (Fin K) (Fin K) ℝ)
    (Fhat : Matrix (Fin T) (Fin K) ℝ) (t : Fin T) (j : Fin K) :
    pseudoObs H Fhat t j =
      hatGPlusOne (fun r ↦ H r j) Fhat (∑ r : Fin K, H r j * Fhat t r) := (rfl)

/-- Joint quasi-log-likelihood objective `L̂_{T, b}(F̂ H; θ_H, θ_C)` (`eq.LLH`, L352). -/
def quasiLogLik {T K : ℕ} {ΘC : Type*} (W : ℝ → ℝ) (b : Fin K → ℝ)
    (H : Matrix (Fin K) (Fin K) ℝ) (Fhat : Matrix (Fin T) (Fin K) ℝ)
    (LC : (Fin T → Fin K → ℝ) → ΘC → ℝ) (θC : ΘC) : ℝ :=
  Real.log |H.det| + (∑ j : Fin K, hatEntropy W (b j) (fun r ↦ H r j) Fhat) +
    (T : ℝ)⁻¹ * LC (pseudoObs H Fhat) θC

theorem quasiLogLik_def {T K : ℕ} {ΘC : Type*} (W : ℝ → ℝ) (b : Fin K → ℝ)
    (H : Matrix (Fin K) (Fin K) ℝ) (Fhat : Matrix (Fin T) (Fin K) ℝ)
    (LC : (Fin T → Fin K → ℝ) → ΘC → ℝ) (θC : ΘC) :
    quasiLogLik W b H Fhat LC θC =
      Real.log |H.det| + (∑ j : Fin K, hatEntropy W (b j) (fun r ↦ H r j) Fhat) +
        (T : ℝ)⁻¹ * LC (pseudoObs H Fhat) θC := (rfl)

/-- Half-space empirical process `G_T(f) = √T (P_T f - P f)` (`L1448`). -/
def empProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (X : ℤ → Ω → Fin K → ℝ) (T : ℕ) (h : Fin K → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  Real.sqrt T *
    ((T : ℝ)⁻¹ * (∑ t : Fin T, if (∑ k : Fin K, h k * X ((t.1 : ℤ) + 1) ω k) ≤ x then 1 else 0) -
      μ.real {ω' | (∑ k : Fin K, h k * X 1 ω' k) ≤ x})

theorem empProcess_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (X : ℤ → Ω → Fin K → ℝ) (T : ℕ) (h : Fin K → ℝ) (x : ℝ) (ω : Ω) :
    empProcess μ X T h x ω =
      Real.sqrt T *
        ((T : ℝ)⁻¹ * (∑ t : Fin T,
          if (∑ k : Fin K, h k * X ((t.1 : ℤ) + 1) ω k) ≤ x then 1 else 0) -
          μ.real {ω' | (∑ k : Fin K, h k * X 1 ω' k) ≤ x}) := (rfl)

/-- Perturbation term `z_t(θ_H, ξ_R, δ_z)` (`L1491`). -/
def zTerm {K : ℕ} (T : ℕ) (h : Fin K → ℝ) (xiR : Matrix (Fin K) (Fin K) ℝ)
    (δz : ℝ) (Ft : Fin K → ℝ) : ℝ :=
  (Real.sqrt T)⁻¹ * (∑ k : Fin K, h k * ∑ l : Fin K, xiR k l * Ft l) +
    (Real.sqrt T)⁻¹ * (1 + vecNorm Ft) * δz

theorem zTerm_def {K : ℕ} (T : ℕ) (h : Fin K → ℝ) (xiR : Matrix (Fin K) (Fin K) ℝ)
    (δz : ℝ) (Ft : Fin K → ℝ) :
    zTerm T h xiR δz Ft =
      (Real.sqrt T)⁻¹ * (∑ k : Fin K, h k * ∑ l : Fin K, xiR k l * Ft l) +
        (Real.sqrt T)⁻¹ * (1 + vecNorm Ft) * δz := (rfl)

/-- Centered indicator difference `a_t(x; θ_H, ξ_R, δ_z)` (`L1494`). -/
def aTerm {K : ℕ} (G : ℝ → ℝ) (h : Fin K → ℝ) (R0 : Matrix (Fin K) (Fin K) ℝ)
    (x z : ℝ) (Ft : Fin K → ℝ) : ℝ :=
  let proj := ∑ k : Fin K, h k * ∑ l : Fin K, R0 k l * Ft l
  (if proj ≤ x + z then (1 : ℝ) else 0) - G (x + z) -
    ((if proj ≤ x then (1 : ℝ) else 0) - G x)

theorem aTerm_def {K : ℕ} (G : ℝ → ℝ) (h : Fin K → ℝ) (R0 : Matrix (Fin K) (Fin K) ℝ)
    (x z : ℝ) (Ft : Fin K → ℝ) :
    aTerm G h R0 x z Ft =
      (if (∑ k : Fin K, h k * ∑ l : Fin K, R0 k l * Ft l) ≤ x + z then (1 : ℝ) else 0) -
        G (x + z) -
        ((if (∑ k : Fin K, h k * ∑ l : Fin K, R0 k l * Ft l) ≤ x then (1 : ℝ) else 0) - G x) :=
  (rfl)

/-! ### 4. Standing Assumptions (`Assumption 1`–`Assumption 3`, `\label{as2}`–`\label{as4}`) -/

/-- `Assumption 1` (`\label{as2}`, `MainScript-July.tex` L476–508): stationarity and exponential
`β`-mixing of `(F_t, ε_t)`, loadings convergence and boundedness, positive definite sub-Gaussian
factor covariance, zero-mean uncorrelated sub-Gaussian errors, higher cross-moments, distinct
population eigenvalues, and regular compactly supported marginal densities of unit projections. -/
structure Assumption1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ)
    (gProj : (Fin K → ℝ) → ℝ → ℝ) (deltaEps : ℝ) : Prop where
  /-- Factors `M.F t` are measurable for all `t`. -/
  F_meas : ∀ t : ℤ, Measurable (M.F t)
  /-- Errors `M.eps t i` are measurable for all `t, i`. -/
  eps_meas : ∀ (t : ℤ) (i : ℕ), Measurable (M.eps t i)
  /-- Joint process `(F_t, ε_t)_{t ≥ 1}` is strictly stationary under `μ` (`as2(i)`). -/
  stationary : ProbabilityTheory.IsStationaryProcess
    (fun (n : ℕ) (ω : Ω) ↦ (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)) μ
  /-- Geometric decay `β_l ≤ C_ρ ρ^l` (`0 < ρ < 1`) of `β`-mixing coefficients (`as2(i)`). -/
  beta_mixing : ∃ (rho betaConst : ℝ), 0 < rho ∧ rho < 1 ∧ 0 ≤ betaConst ∧
    ∀ l : ℕ, ProbabilityTheory.natProcessBetaMixing
      (fun (n : ℕ) (ω : Ω) ↦ (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)) μ l ≤
        betaConst * rho ^ l
  /-- `Σ_Λ` is positive definite (`as2(ii)`). -/
  sigmaL_posDef : SigmaL.PosDef
  /-- Convergence rate `O(N^{-1/2})` of sample loadings matrix (`as2(ii)`). -/
  lam_rate : ∃ lamConst : ℝ, 0 ≤ lamConst ∧ ∀ N : ℕ, 1 ≤ N →
    Matrix.spectralNorm (sampleLoadingsCov M.loadings N - SigmaL) ≤
      lamConst * (N : ℝ) ^ (-(1 / 2 : ℝ))
  /-- Uniform bound `‖λ_i‖ ≤ B_λ` over `i` (`as2(ii)`). -/
  lam_unif_bound : ∃ lamBound : ℝ, 0 ≤ lamBound ∧ ∀ i : ℕ, vecNorm (M.loadings i) ≤ lamBound
  /-- `Σ_F` is positive definite (`as2(iii)`). -/
  sigmaF_posDef : SigmaF.PosDef
  /-- `Σ_F = Cov(F_1)` entrywise (`as2(iii)`). -/
  sigmaF_eq : ∀ j k : Fin K, SigmaF j k = cov[fun ω ↦ M.F 1 ω j, fun ω ↦ M.F 1 ω k; μ]
  /-- Zero-mean idiosyncratic errors `E[ε_{t, i}] = 0` (`as2(iv)`). -/
  eps_mean_zero : ∀ (t : ℤ) (i : ℕ), ∫ ω, M.eps t i ω ∂μ = 0
  /-- Orthogonality `E[ε_{t, i} F_t] = 0` (`as2(iv)`). -/
  eps_F_uncorr : ∀ (t : ℤ) (i : ℕ) (k : Fin K), ∫ ω, M.eps t i ω * M.F t ω k ∂μ = 0
  /-- Joint sub-Gaussian exponential moments with shared exponent `c_1 > 0` (`as2(iii)-(iv)`). -/
  subgauss_moments : ∃ (c1 epsExpBound : ℝ), 0 < c1 ∧
    Integrable (fun ω ↦ Real.exp (c1 * vecSqNorm (M.F 1 ω))) μ ∧
    ∀ (t : ℤ) (i : ℕ),
      Integrable (fun ω ↦ Real.exp (c1 * (M.eps t i ω) ^ 2)) μ ∧
        ∫ ω, Real.exp (c1 * (M.eps t i ω) ^ 2) ∂μ ≤ epsExpBound
  /-- Strict exponent bound `2 < δ_ε` (`as2(v)`). -/
  deltaEps_gt_two : 2 < deltaEps
  /-- Cross-sectional loading-weighted error moment bound (`as2(v)`). -/
  lam_eps_moment : ∃ c2 : ℝ, 0 < c2 ∧ ∀ (N T : ℕ) (t : Fin T),
    Integrable (fun ω ↦
      (vecNorm (fun k : Fin K ↦
        ∑ i : Fin N, M.loadings i.1 k * M.eps ((t.1 : ℤ) + 1) i.1 ω)) ^ deltaEps) μ ∧
    ∫ ω, (vecNorm (fun k : Fin K ↦
      ∑ i : Fin N, M.loadings i.1 k * M.eps ((t.1 : ℤ) + 1) i.1 ω)) ^ deltaEps ∂μ ≤
        c2 * (N : ℝ) ^ (deltaEps / 2)
  /-- Quadratic idiosyncratic error moment bound (`as2(v)`). -/
  eps_quad_moment : ∃ c2 : ℝ, 0 < c2 ∧ ∀ (N T : ℕ) (s t : Fin T),
    Integrable (fun ω ↦ |∑ i : Fin N, (M.eps ((s.1 : ℤ) + 1) i.1 ω * M.eps ((t.1 : ℤ) + 1) i.1 ω -
      ∫ ω', M.eps ((s.1 : ℤ) + 1) i.1 ω' * M.eps ((t.1 : ℤ) + 1) i.1 ω' ∂μ)| ^ deltaEps) μ ∧
    ∫ ω, |∑ i : Fin N, (M.eps ((s.1 : ℤ) + 1) i.1 ω * M.eps ((t.1 : ℤ) + 1) i.1 ω -
      ∫ ω', M.eps ((s.1 : ℤ) + 1) i.1 ω' * M.eps ((t.1 : ℤ) + 1) i.1 ω' ∂μ)| ^ deltaEps ∂μ ≤
        c2 * (N : ℝ) ^ (deltaEps / 2)
  /-- Distinctness of decreasing eigenvalues of `Σ_Λ^{1/2} Σ_F Σ_Λ^{1/2}` (`as2(vi)`). -/
  pop_eigs_distinct : ∀ (hHerm : (popGramMat SigmaL SigmaF).IsHermitian),
    StrictAnti (fun i : Fin K ↦ hHerm.eigenvalues₀ (finCongr (Fintype.card_fin K).symm i))
  /-- Nonnegativity of projection densities (`as2(vii)`). -/
  proj_density_nonneg : ∀ h : Fin K → ℝ, vecNorm h = 1 → ∀ x : ℝ, 0 ≤ gProj h x
  /-- `gProj h` is the Lebesgue density of `hᵀ F_1` for every unit `h` (`as2(vii)`). -/
  proj_density_eq : ∀ h : Fin K → ℝ, vecNorm h = 1 →
    μ.map (fun ω ↦ ∑ k : Fin K, h k * M.F 1 ω k) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gProj h x))
  /-- Bounded support `supp (gProj h) ⊆ [-suppBound, suppBound]` (`as2(vii)`). -/
  proj_supp_bounded : ∃ suppBound : ℝ, ∀ h : Fin K → ℝ, vecNorm h = 1 →
    tsupport (gProj h) ⊆ Set.Icc (-suppBound) suppBound
  /-- Uniform lower bound `c > 0` on the supremum of `gProj h` over unit vectors (`as2(vii)`). -/
  proj_sup_pos : ∃ c : ℝ, 0 < c ∧ ∀ h : Fin K → ℝ, vecNorm h = 1 →
    ∃ x ∈ tsupport (gProj h), c ≤ gProj h x
  /-- Uniform `C^1` regularity and bounded derivative on support (`as2(vii)`). -/
  proj_deriv_bounded : ∃ derivBound : ℝ, ∀ h : Fin K → ℝ, vecNorm h = 1 →
    ContDiff ℝ 1 (gProj h) ∧ ∀ x ∈ tsupport (gProj h), |deriv (gProj h) x| ≤ derivBound
  /-- Uniform `(1 + δ)` log-density moment bound (`as2(vii)`). -/
  proj_log_moment : ∃ (logDelta logMomentBound : ℝ), 0 < logDelta ∧
    ∀ h : Fin K → ℝ, vecNorm h = 1 →
      Integrable (fun ω ↦ |Real.log (gProj h (∑ k : Fin K, h k * M.F 1 ω k))| ^
        (1 + logDelta)) μ ∧
      ∫ ω, |Real.log (gProj h (∑ k : Fin K, h k * M.F 1 ω k))| ^ (1 + logDelta) ∂μ ≤
        logMomentBound

/-- `Assumption 2` (`\label{as3}`, `MainScript-July.tex` L574–579): twice continuously
differentiable, symmetric, compactly supported density kernel `W` on `[-1, 1]` and bandwidth
sequence `b_m` satisfying `b_m → 0` and `T_m b_m^2 / log^2(T_m) → ∞`. -/
structure Assumption2 {ι : Type*} (l : Filter ι) (T : ι → ℕ)
    (W : ℝ → ℝ) (b : ι → ℝ) : Prop where
  /-- Twice continuous differentiability of `W` (`as3(i)`). -/
  W_contDiff : ContDiff ℝ 2 W
  /-- Symmetry `W(-x) = W(x)` (`as3(i)`). -/
  W_symm : ∀ x : ℝ, W (-x) = W x
  /-- Nonnegativity `0 ≤ W(x)` (`as3(i)`). -/
  W_nonneg : ∀ x : ℝ, 0 ≤ W x
  /-- Unit integral `∫ W(x) dx = 1` (`as3(i)`). -/
  W_integral : ∫ x : ℝ, W x = 1
  /-- Compact support contained in `[-1, 1]` (`as3(i)`). -/
  W_support : Function.support W ⊆ Set.Icc (-1) 1
  /-- Eventual positivity of bandwidth `b` (`as3(ii)`). -/
  b_pos : ∀ᶠ i in l, 0 < b i
  /-- Bandwidth vanishes asymptotically `b → 0` (`as3(ii)`). -/
  b_tendsto_zero : Tendsto b l (𝓝 0)
  /-- Bandwidth divergence rate `T b^2 / log^2(T) → ∞` (`as3(ii)`). -/
  Tb2_div_logSq_tendsto :
    Tendsto (fun i ↦ (T i : ℝ) * (b i) ^ 2 / (Real.log (T i : ℝ)) ^ 2) l atTop

/-- `Assumption 3` (`\label{as4}`, `MainScript-July.tex` L605–634): compact parameter space
with interior pseudo-true value `θ* = (θ_H*, θ_C*)`, separation identifiability, and moment /
Fréchet-smoothness bounds for the estimating function `φ` and marginal score `ψ`. -/
structure Assumption3 {Ω PH PC : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup PH] [NormedSpace ℝ PH]
    [NormedAddCommGroup PC] [NormedSpace ℝ PC]
    (μ : Measure Ω) {K p d : ℕ} (F : ℤ → Ω → Fin K → ℝ) (R0 : Matrix (Fin K) (Fin K) ℝ)
    (ThetaH : Set PH) (ThetaC : Set PC) (thetaStar : PH × PC)
    (G : PH → Fin K → ℝ → ℝ)
    (phi : PH × PC → (PH → Fin K → ℝ → ℝ) → (Fin (p + 1) → Fin K → ℝ) → Fin d → ℝ)
    (psi : PH → Fin d → ℝ) : Prop where
  /-- Compactness of rotation parameter space `Θ_H`. -/
  thetaH_compact : IsCompact ThetaH
  /-- Compactness of copula parameter space `Θ_C`. -/
  thetaC_compact : IsCompact ThetaC
  /-- Pseudo-true value lies in the interior of `Θ_H × Θ_C` (`as4(i)`). -/
  thetaStar_interior : thetaStar ∈ interior (ThetaH ×ˢ ThetaC)
  /-- Expected estimating equation vanishes at `θ*`. -/
  score_zero_at_star : ∀ j : Fin d,
    ∫ ω, (phi thetaStar G (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l) j +
      psi thetaStar.1 j) ∂μ = 0
  /-- Separation / identifiability condition outside neighborhoods of `θ*` (`as4(i)`). -/
  identifiable : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ θ ∈ ThetaH ×ˢ ThetaC, ε < ‖θ - thetaStar‖ →
      c ≤ vecNorm (fun j : Fin d ↦
        ∫ ω, (phi θ G (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l) j +
          psi θ.1 j) ∂μ)
  /-- Continuous differentiability of `φ(·, G, ·)` in `(θ, x†)` (`as4(ii)`). -/
  phi_contDiff : ContDiff ℝ 1
    (fun z : (PH × PC) × (Fin (p + 1) → Fin K → ℝ) ↦ phi z.1 G z.2)
  /-- Dominated uniform expectation bound `E[sup_{θ ∈ Θ} ‖φ(θ, G, R_0 F)‖] < ∞` (`as4(ii)`). -/
  phi_envelope : ∃ env : Ω → ℝ, Integrable env μ ∧
    ∀ θ ∈ ThetaH ×ˢ ThetaC, ∀ ω : Ω,
      vecNorm (phi θ G (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l)) ≤ env ω
  /-- Dominated uniform expectation bound `E[sup_{θ ∈ Θ} ‖∇_θ φ(θ, G, R_0 F)‖] < ∞`
  (`as4(ii)`). -/
  phi_theta_deriv_envelope : ∃ derivEnv : Ω → ℝ, Integrable derivEnv μ ∧
    ∀ θ ∈ ThetaH ×ˢ ThetaC, ∀ ω : Ω,
      ‖fderiv ℝ (fun θ' ↦
        phi θ' G (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l)) θ‖ ≤ derivEnv ω
  /-- Local functional Lipschitz bound in nuisance `ν` near `G` (`as4(ii)`). -/
  phi_nuisance_lip : ∃ δ : ℝ, 0 < δ ∧ ∃ lipEnv : Ω → ℝ, Integrable lipEnv μ ∧
    ∀ θ ∈ ThetaH ×ˢ ThetaC, ∀ ν₁ ν₂ : PH → Fin K → ℝ → ℝ,
      (∀ θH k x, |ν₁ θH k x - G θH k x| ≤ δ) →
      (∀ θH k x, |ν₂ θH k x - G θH k x| ≤ δ) →
      ∀ supDiff : ℝ, (∀ θH k x, |ν₁ θH k x - ν₂ θH k x| ≤ supDiff) → ∀ ω : Ω,
        vecNorm (fun j ↦
          phi θ ν₁ (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l) j -
          phi θ ν₂ (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l) j) ≤
          lipEnv ω * supDiff
  /-- Differentiability wrt `θ` of the spatial gradient `∇_{x†} φ(θ, G, x†)` (`as4(iii)`). -/
  phi_mixed_deriv_differentiable :
    ∀ x : Fin (p + 1) → Fin K → ℝ,
      Differentiable ℝ (fun θ : PH × PC ↦ fderiv ℝ (fun x' ↦ phi θ G x') x)
  /-- Continuity wrt `x†` of the mixed derivative `∇_θ ∇_{x†} φ(θ, G, x†)` (`as4(iii)`). -/
  phi_mixed_deriv_continuous :
    ∀ θ ∈ ThetaH ×ˢ ThetaC,
      Continuous (fun x : Fin (p + 1) → Fin K → ℝ ↦
        fderiv ℝ (fun θ' : PH × PC ↦ fderiv ℝ (fun x' ↦ phi θ' G x') x) θ)
  /-- Uniform spatial Lipschitz / gradient bound wrt `x†` for `ν` near `G` (`as4(iii)`). -/
  phi_spatial_lip : ∃ δ : ℝ, 0 < δ ∧ ∃ Lx : ℝ, 0 ≤ Lx ∧
    ∀ θ ∈ ThetaH ×ˢ ThetaC, ∀ ν : PH → Fin K → ℝ → ℝ,
      (∀ θH k x, |ν θH k x - G θH k x| ≤ δ) →
      ∀ x y : Fin (p + 1) → Fin K → ℝ,
        vecNorm (fun j ↦ phi θ ν x j - phi θ ν y j) ≤
          Lx * Real.sqrt (∑ s : Fin (p + 1), vecSqNorm (fun k ↦ x s k - y s k))
  /-- Local functional Lipschitz bound in nuisance `ν` near `G` for the parameter gradient
  `∇_θ φ(θ, ν, R_0 F)` (`as4(iii)`). -/
  phi_theta_deriv_nuisance_lip : ∃ δ : ℝ, 0 < δ ∧ ∃ derivLipEnv : Ω → ℝ,
    Integrable derivLipEnv μ ∧
    ∀ θ ∈ ThetaH ×ˢ ThetaC, ∀ ν₁ ν₂ : PH → Fin K → ℝ → ℝ,
      (∀ θH k x, |ν₁ θH k x - G θH k x| ≤ δ) →
      (∀ θH k x, |ν₂ θH k x - G θH k x| ≤ δ) →
      (∀ k x, Differentiable ℝ (fun θH ↦ ν₁ θH k x)) →
      (∀ k x, Differentiable ℝ (fun θH ↦ ν₂ θH k x)) →
      ∀ supDiff derivDiff : ℝ,
        (∀ θH k x, |ν₁ θH k x - ν₂ θH k x| ≤ supDiff) →
        (∀ θH k x, ‖fderiv ℝ (fun θ' ↦ ν₁ θ' k x) θH -
          fderiv ℝ (fun θ' ↦ ν₂ θ' k x) θH‖ ≤ derivDiff) →
        ∀ ω : Ω,
          DifferentiableAt ℝ (fun θ' ↦
            phi θ' ν₁ (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l)) θ ∧
          DifferentiableAt ℝ (fun θ' ↦
            phi θ' ν₂ (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l)) θ ∧
          ‖fderiv ℝ (fun θ' ↦
              phi θ' ν₁ (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l)) θ -
            fderiv ℝ (fun θ' ↦
              phi θ' ν₂ (fun s k ↦ ∑ l : Fin K, R0 k l * F ((s.1 : ℤ) + 1) ω l)) θ‖ ≤
            derivLipEnv ω * (supDiff + derivDiff)

theorem Assumption3.phi_continuous {Ω PH PC : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup PH] [NormedSpace ℝ PH]
    [NormedAddCommGroup PC] [NormedSpace ℝ PC]
    {μ : Measure Ω} {K p d : ℕ} {F : ℤ → Ω → Fin K → ℝ} {R0 : Matrix (Fin K) (Fin K) ℝ}
    {ThetaH : Set PH} {ThetaC : Set PC} {thetaStar : PH × PC}
    {G : PH → Fin K → ℝ → ℝ}
    {phi : PH × PC → (PH → Fin K → ℝ → ℝ) → (Fin (p + 1) → Fin K → ℝ) → Fin d → ℝ}
    {psi : PH → Fin d → ℝ}
    (h : Assumption3 μ F R0 ThetaH ThetaC thetaStar G phi psi) :
    Continuous (fun z : (PH × PC) × (Fin (p + 1) → Fin K → ℝ) ↦ phi z.1 G z.2) :=
  h.phi_contDiff.continuous

end Papers.arxiv_2508_11619
