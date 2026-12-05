module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul A. Sanders, Robbin Bastiaansen, "Early
   warning of critical transitions: distinguishing tipping points from Turing destabilizations",
   arXiv:2510.01959, https://arxiv.org/abs/2510.01959. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2510_01959.DispersionTheory

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spatial Early-Warning Methodology: Equilibrium Centering, PDE Regression, and Mode Tracking

This module formalizes under standard Lean axioms the six-step data-driven spatial stability
inference methodology introduced by Paul A. Sanders and Robbin Bastiaansen (`arXiv:2510.01959`,
Section 2.2, Section 3.2 finite-difference estimators, and Appendix B two-species specialization):

1. **Equilibrium estimation, centered spatial fluctuations, and time-window slicing**:
   empirical spatial average `spatialEquilibrium` on discrete spatio-temporal data
   `Y : Fin γ → Fin β → Fin α → ℝ`, centered perturbation field `spatialFluctuation` with zero
   spatial sum, idempotence, spatial-shift invariance, and orthogonal `L²` variance decomposition,
   and contiguous window extraction `timeWindowSlice` commuting with centering.
2. **Multi-species linear reaction-diffusion PDE and finite-difference regression**:
   classical `C^{1,2}` complex solution predicate `IsMultiSpeciesLinearRDSol` on
   `EuclideanSpace ℝ (Fin d)` with exact two-species specialization
   `isMultiSpeciesLinearRDSol_fin_two_iff` to `IsLinearizedRD1DSol`, block parameter matrix
   `blockParameterMatrix` (`Θ = [A  D]`), stacked feature vector `stackedFeature`
   (`F = [z; z_{xx}]`), forward-Euler time and central second-order spatial finite-difference
   estimators `forwardTimeDiff` and `centralSecondSpaceDiff` with polynomial exactness and
   derivative convergence, and global minimizer existence plus exact identifiability for both
   `normSumLoss` and `leastSquaresLoss`.
3. **Multi-species dispersion matrix, Fourier plane-wave reduction, and mode tracking**:
   diffusive Jacobian `multiDispersionMatrix` (`A - |k|^2 D`), exact multidimensional complex
   plane-wave equivalence `isMultiSpeciesLinearRDSol_exp_fourier_iff` and characteristic-polynomial
   criterion `exists_ne_zero_isMultiSpeciesLinearRDSol_exp_fourier_iff`, spectral set
   `multiSpectrum`, maximal real growth rate `maxEigenvalueRealPart`, Gershgorin high-wavenumber
   decay `tendsto_maxEigenvalueRealPart_atTop_atBot`, most unstable mode predicate
   `IsMostUnstableMultiMode`, two-species bridges to `DispersionTheory`, and concrete end-to-end
   pre-tipping (`k_* = 0`) and pre-Turing (`k_* > 0`) pipeline witnesses.

## Main declarations

* `spatialEquilibrium`, `spatialEquilibrium_const`, `spatialEquilibrium_add_zeroMean`,
  `spatialFluctuation`, `sum_spatialFluctuation_eq_zero`, `spatialEquilibrium_spatialFluctuation`,
  `spatialFluctuation_idem`, `spatialFluctuation_add_spatial_const`, `timeWindowSlice`,
  `spatialEquilibrium_timeWindowSlice`, `spatialFluctuation_timeWindowSlice`.
* `IsMultiSpeciesLinearRDSol`, `isMultiSpeciesLinearRDSol_fin_two_iff`, `blockParameterMatrix`,
  `stackedFeature`, `blockParameterMatrix_mulVec_stackedFeature`, `forwardTimeDiff`,
  `centralSecondSpaceDiff`, `normSumLoss`, `leastSquaresLoss`, `exists_minimizer_normSumLoss`,
  `exists_minimizer_leastSquaresLoss`, `unique_minimizer_of_exact_linearRD`.
* `multiDispersionMatrix`, `isMultiSpeciesLinearRDSol_exp_fourier_iff`,
  `exists_ne_zero_isMultiSpeciesLinearRDSol_exp_fourier_iff`, `multiSpectrum`,
  `maxEigenvalueRealPart`, `isGreatest_maxEigenvalueRealPart`,
  `tendsto_maxEigenvalueRealPart_atTop_atBot`, `IsMostUnstableMultiMode`,
  `multiDispersionMatrix_fin_two`, `maxEigenvalueRealPart_fin_two`,
  `isMostUnstableMultiMode_fin_two_iff`, `exists_isMostUnstableMultiMode_fin_two`.

## Source correspondence

- `main.tex`, Section 2.2 (`\label{sec:methodology}`,
  lines 192–265): input data array `Y(x_j, t_i)` (line 196), Step 1 spatial mean equilibrium
  (line 207), Step 2 centered fluctuations `Z(x_j, t_i)` (line 214), Step 3 time windows
  (lines 217–220), Step 4 linear reaction-diffusion PDE `\label{eq:linearPDE}` (lines 225–235),
  block regression form `Θ F` and parameter estimation objective (lines 238–243), Step 5 Fourier
  dispersion matrix `A - |k|^2 D` (lines 246–255), and Step 6 tracking `(k_*, λ_*)` (lines 258–265).
- `main.tex`, Section 3.2 (`\label{sec:method_experiments}`,
  line 293): central spatial difference and forward time discretization with steps `dx`, `dt`.
- `main.tex`, Appendix B (`\label{Appendix:Supp_Data}`, lines 513–519): two-species fitted
  linear PDE `(ū, v̄)` with
  diffusivity vector `(1, δ)`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Gradient InnerProductSpace Laplacian Matrix Metric Polynomial Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2510_01959

/-! ### 1. Steps 1–3: Equilibrium Estimation, Centered Fluctuations, and Time Windows -/

/-- Empirical spatial equilibrium estimate `(∑ j : Fin γ, Y j i m) / γ` of discrete spatio-temporal
data `Y : Fin γ → Fin β → Fin α → ℝ` at time index `i` and state component `m`. -/
noncomputable def spatialEquilibrium {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (i : Fin β) (m : Fin α) : ℝ :=
  (∑ j : Fin γ, Y j i m) / (γ : ℝ)

theorem spatialEquilibrium_def {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (i : Fin β) (m : Fin α) :
    spatialEquilibrium Y i m = (∑ j : Fin γ, Y j i m) / (γ : ℝ) := rfl

@[simp, grind =] theorem spatialEquilibrium_apply {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (i : Fin β) (m : Fin α) :
    spatialEquilibrium Y i m = (∑ j : Fin γ, Y j i m) / (γ : ℝ) := rfl

/-- Additivity of `spatialEquilibrium` with respect to spatio-temporal data arrays. -/
theorem spatialEquilibrium_add {γ β α : ℕ} (Y₁ Y₂ : Fin γ → Fin β → Fin α → ℝ) :
    spatialEquilibrium (Y₁ + Y₂) = spatialEquilibrium Y₁ + spatialEquilibrium Y₂ := by
  ext i m
  simp [spatialEquilibrium_apply, Finset.sum_add_distrib, add_div]

/-- Compatibility of `spatialEquilibrium` with subtraction of data arrays. -/
theorem spatialEquilibrium_sub {γ β α : ℕ} (Y₁ Y₂ : Fin γ → Fin β → Fin α → ℝ) :
    spatialEquilibrium (Y₁ - Y₂) = spatialEquilibrium Y₁ - spatialEquilibrium Y₂ := by
  ext i m
  simp [spatialEquilibrium_apply, Finset.sum_sub_distrib, sub_div]

/-- Homogeneity of `spatialEquilibrium` under real scalar multiplication. -/
theorem spatialEquilibrium_smul {γ β α : ℕ} (c : ℝ) (Y : Fin γ → Fin β → Fin α → ℝ) :
    spatialEquilibrium (c • Y) = c • spatialEquilibrium Y := by
  ext i m
  simp [spatialEquilibrium_apply, ← Finset.mul_sum, mul_div_assoc]

/-- On a nonempty spatial grid (`[NeZero γ]`), `spatialEquilibrium` recovers any spatially
homogeneous trajectory `y : Fin β → Fin α → ℝ` exactly. -/
theorem spatialEquilibrium_const {γ β α : ℕ} [NeZero γ] (y : Fin β → Fin α → ℝ) :
    spatialEquilibrium (fun (_ : Fin γ) i ↦ y i) = y := by
  have hγ : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne γ)
  ext i m
  simp [spatialEquilibrium_apply, mul_div_cancel_left₀ _ hγ]

/-- On a nonempty spatial grid (`[NeZero γ]`), adding zero-spatial-sum perturbations `η` to a
spatially homogeneous trajectory `y` leaves `spatialEquilibrium` unchanged. -/
theorem spatialEquilibrium_add_zeroMean {γ β α : ℕ} [NeZero γ] (y : Fin β → Fin α → ℝ)
    (η : Fin γ → Fin β → Fin α → ℝ) (hη : ∀ i m, ∑ j : Fin γ, η j i m = 0) :
    spatialEquilibrium (fun j i ↦ y i + η j i) = y := by
  have hγ : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne γ)
  ext i m
  simp [spatialEquilibrium_apply, Finset.sum_add_distrib, hη i m, mul_div_cancel_left₀ _ hγ]

/-- Spatially centered fluctuation array `Z(x_j, t_i) = Y(x_j, t_i) - Y^*(t_i)` around the
empirical spatial equilibrium `spatialEquilibrium Y`. -/
noncomputable def spatialFluctuation {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (j : Fin γ) (i : Fin β) (m : Fin α) : ℝ :=
  Y j i m - spatialEquilibrium Y i m

theorem spatialFluctuation_def {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (j : Fin γ) (i : Fin β) (m : Fin α) :
    spatialFluctuation Y j i m = Y j i m - spatialEquilibrium Y i m := rfl

@[simp, grind =] theorem spatialFluctuation_apply {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (j : Fin γ) (i : Fin β) (m : Fin α) :
    spatialFluctuation Y j i m = Y j i m - (∑ j' : Fin γ, Y j' i m) / (γ : ℝ) := rfl

/-- Linearity of `spatialFluctuation` under addition of spatio-temporal data arrays. -/
theorem spatialFluctuation_add {γ β α : ℕ} (Y₁ Y₂ : Fin γ → Fin β → Fin α → ℝ) :
    spatialFluctuation (Y₁ + Y₂) = spatialFluctuation Y₁ + spatialFluctuation Y₂ := by
  ext j i m
  rw [spatialFluctuation_def, Pi.add_apply, spatialEquilibrium_add]
  simp only [Pi.add_apply, spatialFluctuation_def]
  ring

/-- Homogeneity of `spatialFluctuation` under real scalar multiplication. -/
theorem spatialFluctuation_smul {γ β α : ℕ} (c : ℝ) (Y : Fin γ → Fin β → Fin α → ℝ) :
    spatialFluctuation (c • Y) = c • spatialFluctuation Y := by
  ext j i m
  rw [spatialFluctuation_def, Pi.smul_apply, spatialEquilibrium_smul]
  simp only [Pi.smul_apply, smul_eq_mul, spatialFluctuation_def]
  ring

/-- On a nonempty spatial grid (`[NeZero γ]`), the centered fluctuations sum to zero across space
at every time step `i` and component `m`. -/
theorem sum_spatialFluctuation_eq_zero {γ β α : ℕ} [NeZero γ]
    (Y : Fin γ → Fin β → Fin α → ℝ) (i : Fin β) (m : Fin α) :
    ∑ j : Fin γ, spatialFluctuation Y j i m = 0 := by
  have hγ : (γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne γ)
  simp only [spatialFluctuation_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, spatialEquilibrium_apply]
  rw [mul_div_cancel₀ _ hγ, sub_self]

/-- On a nonempty spatial grid (`[NeZero γ]`), the empirical spatial equilibrium of
`spatialFluctuation Y` vanishes identically. -/
theorem spatialEquilibrium_spatialFluctuation {γ β α : ℕ} [NeZero γ]
    (Y : Fin γ → Fin β → Fin α → ℝ) (i : Fin β) (m : Fin α) :
    spatialEquilibrium (spatialFluctuation Y) i m = 0 := by
  rw [spatialEquilibrium_def, sum_spatialFluctuation_eq_zero, zero_div]

/-- Centering fluctuations around the spatial equilibrium is idempotent (`[NeZero γ]`). -/
theorem spatialFluctuation_idem {γ β α : ℕ} [NeZero γ] (Y : Fin γ → Fin β → Fin α → ℝ) :
    spatialFluctuation (spatialFluctuation Y) = spatialFluctuation Y := by
  ext j i m
  rw [spatialFluctuation_def, spatialEquilibrium_spatialFluctuation, sub_zero]

/-- Invariance of `spatialFluctuation` under adding any spatially uniform baseline `c`. -/
theorem spatialFluctuation_add_spatial_const {γ β α : ℕ} [NeZero γ]
    (Y : Fin γ → Fin β → Fin α → ℝ) (c : Fin β → Fin α → ℝ) :
    spatialFluctuation (fun j i ↦ Y j i + c i) = spatialFluctuation Y := by
  have heq : (fun j i ↦ Y j i + c i) = Y + fun _ i ↦ c i := rfl
  rw [heq, spatialFluctuation_add]
  ext j i m
  simp only [Pi.add_apply]
  rw [spatialFluctuation_def (fun _ i ↦ c i), spatialEquilibrium_const, sub_self, add_zero]

/-- On a nonempty spatial grid (`[NeZero γ]`), centered fluctuations satisfy the exact orthogonal
sum-of-squares decomposition `∑_j Y_{j,i,m}^2 = ∑_j Z_{j,i,m}^2 + γ (Y^*_{i,m})^2`. -/
theorem sum_sq_eq_sum_sq_spatialFluctuation_add {γ β α : ℕ} [NeZero γ]
    (Y : Fin γ → Fin β → Fin α → ℝ) (i : Fin β) (m : Fin α) :
    ∑ j : Fin γ, (Y j i m) ^ 2 =
      (∑ j : Fin γ, (spatialFluctuation Y j i m) ^ 2) +
        (γ : ℝ) * (spatialEquilibrium Y i m) ^ 2 := by
  have hdecomp : ∀ j : Fin γ,
      (Y j i m) ^ 2 = (spatialFluctuation Y j i m) ^ 2 +
        2 * spatialEquilibrium Y i m * spatialFluctuation Y j i m +
        (spatialEquilibrium Y i m) ^ 2 := fun j ↦ by
    rw [spatialFluctuation_def]; ring
  simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_spatialFluctuation_eq_zero Y i m, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Contiguous time-window slice of length `w` starting at index `t₀` (`t₀ + w ≤ β`) extracted
from spatio-temporal data `Y : Fin γ → Fin β → Fin α → ℝ`. -/
def timeWindowSlice {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ) (t₀ w : ℕ)
    (hw : t₀ + w ≤ β) (j : Fin γ) (k : Fin w) : Fin α → ℝ :=
  Y j ⟨t₀ + k.1, by omega⟩

theorem timeWindowSlice_def {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ) (t₀ w : ℕ)
    (hw : t₀ + w ≤ β) (j : Fin γ) (k : Fin w) :
    timeWindowSlice Y t₀ w hw j k = Y j ⟨t₀ + k.1, by omega⟩ := rfl

@[simp, grind =] theorem timeWindowSlice_apply {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (t₀ w : ℕ) (hw : t₀ + w ≤ β) (j : Fin γ) (k : Fin w) :
    timeWindowSlice Y t₀ w hw j k = Y j ⟨t₀ + k.1, by omega⟩ := rfl

/-- Extracting a contiguous time window commutes pointwise with `spatialEquilibrium`. -/
theorem spatialEquilibrium_timeWindowSlice {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (t₀ w : ℕ) (hw : t₀ + w ≤ β) (k : Fin w) (m : Fin α) :
    spatialEquilibrium (timeWindowSlice Y t₀ w hw) k m =
      spatialEquilibrium Y ⟨t₀ + k.1, by omega⟩ m := rfl

/-- Extracting a contiguous time window commutes identically with `spatialFluctuation`. -/
theorem spatialFluctuation_timeWindowSlice {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (t₀ w : ℕ) (hw : t₀ + w ≤ β) :
    spatialFluctuation (timeWindowSlice Y t₀ w hw) =
      timeWindowSlice (spatialFluctuation Y) t₀ w hw := rfl

/-- Nested time-window slicing composes by adding starting offsets. -/
theorem timeWindowSlice_timeWindowSlice {γ β α : ℕ} (Y : Fin γ → Fin β → Fin α → ℝ)
    (t₀ w₁ t₁ w₂ : ℕ) (hw₁ : t₀ + w₁ ≤ β) (hw₂ : t₁ + w₂ ≤ w₁) :
    timeWindowSlice (timeWindowSlice Y t₀ w₁ hw₁) t₁ w₂ hw₂ =
      timeWindowSlice Y (t₀ + t₁) w₂ (by omega) := by
  ext j k m
  simp only [timeWindowSlice_apply]
  exact congr_arg (fun t ↦ Y j t m) (Fin.ext (Nat.add_assoc t₀ t₁ k.1).symm)

/-! ### 2. Step 4: Multi-Species Linear Reaction-Diffusion PDE and 2-Species Specialization -/

/-- Classical `C^{1,2}` complex solution predicate for the `α`-species linear reaction-diffusion
system `∂_t z_m = ∑_n A_{m,n} z_n + δ_m Δ z_m` on `I × EuclideanSpace ℝ (Fin d)`. -/
def IsMultiSpeciesLinearRDSol {α d : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (I : Set ℝ) (z : ℝ → EuclideanSpace ℝ (Fin d) → Fin α → ℂ) : Prop :=
  ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), ∀ m : Fin α,
    DifferentiableAt ℝ (fun s ↦ z s x m) t ∧
    ContDiffAt ℝ 2 (fun y ↦ z t y m) x ∧
    deriv (fun s ↦ z s x m) t =
      (∑ n : Fin α, (A m n : ℂ) * z t x n) + (δ m : ℂ) * Δ (fun y ↦ z t y m) x

theorem isMultiSpeciesLinearRDSol_def {α d : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (I : Set ℝ) (z : ℝ → EuclideanSpace ℝ (Fin d) → Fin α → ℂ) :
    IsMultiSpeciesLinearRDSol A δ I z =
      (∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), ∀ m : Fin α,
        DifferentiableAt ℝ (fun s ↦ z s x m) t ∧
        ContDiffAt ℝ 2 (fun y ↦ z t y m) x ∧
        deriv (fun s ↦ z s x m) t =
          (∑ n : Fin α, (A m n : ℂ) * z t x n) + (δ m : ℂ) * Δ (fun y ↦ z t y m) x) := rfl

@[simp, grind =] theorem isMultiSpeciesLinearRDSol_iff {α d : ℕ}
    {A : Matrix (Fin α) (Fin α) ℝ} {δ : Fin α → ℝ} {I : Set ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin d) → Fin α → ℂ} :
    IsMultiSpeciesLinearRDSol A δ I z ↔
      ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d), ∀ m : Fin α,
        DifferentiableAt ℝ (fun s ↦ z s x m) t ∧
        ContDiffAt ℝ 2 (fun y ↦ z t y m) x ∧
        deriv (fun s ↦ z s x m) t =
          (∑ n : Fin α, (A m n : ℂ) * z t x n) + (δ m : ℂ) * Δ (fun y ↦ z t y m) x := Iff.rfl

/-- Restriction of `IsMultiSpeciesLinearRDSol` to a smaller time domain `I ⊆ J`. -/
theorem IsMultiSpeciesLinearRDSol.mono {α d : ℕ} {A : Matrix (Fin α) (Fin α) ℝ} {δ : Fin α → ℝ}
    {I J : Set ℝ} {z : ℝ → EuclideanSpace ℝ (Fin d) → Fin α → ℂ}
    (hz : IsMultiSpeciesLinearRDSol A δ J z) (hIJ : I ⊆ J) :
    IsMultiSpeciesLinearRDSol A δ I z :=
  fun t ht x m ↦ hz t (hIJ ht) x m

/-- The identically zero field solves `IsMultiSpeciesLinearRDSol` for every `(A, δ, I)`. -/
theorem isMultiSpeciesLinearRDSol_zero {α d : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (I : Set ℝ) :
    IsMultiSpeciesLinearRDSol A δ I (0 : ℝ → EuclideanSpace ℝ (Fin d) → Fin α → ℂ) := by
  intro t _ x m
  refine ⟨differentiableAt_const 0, contDiffAt_const, ?_⟩
  simp [InnerProductSpace.laplacian_const]

/-- Superposition of two solutions of `IsMultiSpeciesLinearRDSol`. -/
theorem IsMultiSpeciesLinearRDSol.add {α d : ℕ} {A : Matrix (Fin α) (Fin α) ℝ} {δ : Fin α → ℝ}
    {I : Set ℝ} {z₁ z₂ : ℝ → EuclideanSpace ℝ (Fin d) → Fin α → ℂ}
    (h₁ : IsMultiSpeciesLinearRDSol A δ I z₁) (h₂ : IsMultiSpeciesLinearRDSol A δ I z₂) :
    IsMultiSpeciesLinearRDSol A δ I (z₁ + z₂) := by
  intro t ht x m
  obtain ⟨hd₁, hc₁, heq₁⟩ := h₁ t ht x m
  obtain ⟨hd₂, hc₂, heq₂⟩ := h₂ t ht x m
  refine ⟨hd₁.add hd₂, hc₁.add hc₂, ?_⟩
  have hsum_add : (fun y ↦ (z₁ + z₂) t y m) = (fun y ↦ z₁ t y m) + (fun y ↦ z₂ t y m) := rfl
  have htime_add : (fun s ↦ (z₁ + z₂) s x m) = (fun s ↦ z₁ s x m) + (fun s ↦ z₂ s x m) := rfl
  rw [htime_add, deriv_add hd₁ hd₂, hsum_add, hc₁.laplacian_add hc₂, heq₁, heq₂]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Complex scalar homogeneity of `IsMultiSpeciesLinearRDSol`. -/
theorem IsMultiSpeciesLinearRDSol.smul {α d : ℕ} {A : Matrix (Fin α) (Fin α) ℝ} {δ : Fin α → ℝ}
    {I : Set ℝ} {z : ℝ → EuclideanSpace ℝ (Fin d) → Fin α → ℂ} (c : ℂ)
    (hz : IsMultiSpeciesLinearRDSol A δ I z) :
    IsMultiSpeciesLinearRDSol A δ I (c • z) := by
  intro t ht x m
  obtain ⟨hd, hc, heq⟩ := hz t ht x m
  refine ⟨hd.const_mul c, hc.const_smul c, ?_⟩
  have hspace : (fun y ↦ (c • z) t y m) = c • fun y ↦ z t y m := rfl
  have htime : (fun s ↦ (c • z) s x m) = fun s ↦ c * z s x m := rfl
  rw [htime, deriv_const_mul c hd, hspace, InnerProductSpace.laplacian_smul c hc, heq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
  ring_nf

/-- Spatially homogeneous profiles `z(t, x) = ζ(t)` solve `IsMultiSpeciesLinearRDSol` iff `ζ`
solves the complex linear ODE system `ζ'_m(t) = ∑_n A_{m,n} ζ_n(t)` on `I`. -/
theorem isMultiSpeciesLinearRDSol_const_space_iff {α d : ℕ} {A : Matrix (Fin α) (Fin α) ℝ}
    {δ : Fin α → ℝ} {I : Set ℝ} {ζ : ℝ → Fin α → ℂ} :
    IsMultiSpeciesLinearRDSol A δ I (fun t (_ : EuclideanSpace ℝ (Fin d)) ↦ ζ t) ↔
      ∀ t ∈ I, ∀ m : Fin α,
        DifferentiableAt ℝ (fun s ↦ ζ s m) t ∧
        deriv (fun s ↦ ζ s m) t = ∑ n : Fin α, (A m n : ℂ) * ζ t n := by
  rw [isMultiSpeciesLinearRDSol_iff]
  refine ⟨fun h t ht m ↦ ?_, fun h t ht _ m ↦ ?_⟩
  · obtain ⟨hd, _, heq⟩ := h t ht 0 m
    simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, add_zero] at heq
    exact ⟨hd, heq⟩
  · obtain ⟨hd, heq⟩ := h t ht m
    exact ⟨hd, contDiffAt_const, by simp [InnerProductSpace.laplacian_const, heq]⟩

private lemma single_zero_eq_self_fin_one (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single (0 : Fin 1) (x 0) = x := by
  ext i; fin_cases i; simp

private lemma contDiffAt_fin_one_slice_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EuclideanSpace ℝ (Fin 1) → F) (x : EuclideanSpace ℝ (Fin 1)) :
    ContDiffAt ℝ 2 g x ↔
      ContDiffAt ℝ 2 (fun r : ℝ ↦ g (EuclideanSpace.single (0 : Fin 1) r)) (x 0) := by
  have hsingle_smooth : ContDiff ℝ ⊤
      (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r : EuclideanSpace ℝ (Fin 1))) := by
    have heq : (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r : EuclideanSpace ℝ (Fin 1))) =
        fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      funext r; ext i; fin_cases i; simp
    rw [heq]; fun_prop
  have hproj_smooth : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hg' : ContDiffAt ℝ 2 g (EuclideanSpace.single (0 : Fin 1) (x 0)) :=
      (single_zero_eq_self_fin_one x).symm ▸ hg
    exact hg'.comp (x 0) (hsingle_smooth.of_le le_top).contDiffAt
  · have hcomp := hg.comp x (hproj_smooth.of_le le_top).contDiffAt
    simpa only [Function.comp_def, single_zero_eq_self_fin_one] using hcomp

private lemma laplacian_fin_one_complex_eq_deriv_deriv
    {g : EuclideanSpace ℝ (Fin 1) → ℂ} {x : EuclideanSpace ℝ (Fin 1)}
    (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = deriv (deriv (fun s : ℝ ↦ g (EuclideanSpace.single (0 : Fin 1) s))) (x 0) := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hx_eq := single_zero_eq_self_fin_one x
  have hdf2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdf2, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, show b 0 = EuclideanSpace.single 0 1 by simp [b]]
  have hsmul : (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r) =
      fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    funext r; ext i; fin_cases i; simp
  have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ EuclideanSpace.single (0 : Fin 1) r)
      (EuclideanSpace.single 0 1) s := fun s ↦ by
    rw [hsmul]
    simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have hgd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hderiv1 : deriv (fun s : ℝ ↦ g (EuclideanSpace.single (0 : Fin 1) s)) =ᶠ[𝓝 (x 0)]
      fun s : ℝ ↦ fderiv ℝ g (EuclideanSpace.single (0 : Fin 1) s) (EuclideanSpace.single 0 1) := by
    have hcont : Continuous (fun r : ℝ ↦ (EuclideanSpace.single (0 : Fin 1) r :
        EuclideanSpace ℝ (Fin 1))) := by rw [hsmul]; fun_prop
    filter_upwards [(hcont.tendsto (x 0)).eventually (hx_eq.symm ▸ hgd)] with s hs
    exact (hs.hasFDerivAt.comp s (hline s).hasFDerivAt).hasDerivAt.deriv.trans (by simp)
  rw [hderiv1.deriv_eq]
  have hdiff_eval : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y (EuclideanSpace.single 0 1))
      (EuclideanSpace.single (0 : Fin 1) (x 0)) := by
    rw [hx_eq]; exact hdf2.clm_apply (differentiableAt_const _)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, hx_eq] using
      (hdiff_eval.hasFDerivAt.comp (x 0) (hline (x 0)).hasFDerivAt).hasDerivAt.deriv.symm

/-- **Two-Species 1D Specialization of `IsMultiSpeciesLinearRDSol`**: at `α = 2`, `d = 1`, and
diffusivity vector `![1, δ₂]`, `z` solves `IsMultiSpeciesLinearRDSol A ![1, δ₂] I` on
`EuclideanSpace ℝ (Fin 1)` iff its coordinate slices solve `IsLinearizedRD1DSol A δ₂ I`. -/
theorem isMultiSpeciesLinearRDSol_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (δ₂ : ℝ)
    (I : Set ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 1) → Fin 2 → ℂ) :
    IsMultiSpeciesLinearRDSol A ![1, δ₂] I z ↔
      IsLinearizedRD1DSol A δ₂ I
        (fun t r ↦ z t (EuclideanSpace.single 0 r) 0)
        (fun t r ↦ z t (EuclideanSpace.single 0 r) 1) := by
  rw [isMultiSpeciesLinearRDSol_iff, isLinearizedRD1DSol_iff]
  refine ⟨fun h t ht r ↦ ?_, fun h t ht x ↦ Fin.forall_fin_two.mpr ?_⟩
  · let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
    have hx0 : x 0 = r := by simp [x]
    obtain ⟨hd0, hc0, heq0⟩ := h t ht x 0
    obtain ⟨hd1, hc1, heq1⟩ := h t ht x 1
    rw [laplacian_fin_one_complex_eq_deriv_deriv hc0] at heq0
    rw [laplacian_fin_one_complex_eq_deriv_deriv hc1] at heq1
    have hc0' : ContDiffAt ℝ 2 (fun s ↦ z t (EuclideanSpace.single 0 s) 0) r :=
      hx0 ▸ (contDiffAt_fin_one_slice_iff (fun y ↦ z t y 0) x).mp hc0
    have hc1' : ContDiffAt ℝ 2 (fun s ↦ z t (EuclideanSpace.single 0 s) 1) r :=
      hx0 ▸ (contDiffAt_fin_one_slice_iff (fun y ↦ z t y 1) x).mp hc1
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.ofReal_one, one_mul, hx0] at heq0 heq1
    exact ⟨hd0, hd1, hc0', hc1', by linear_combination heq0, by linear_combination heq1⟩
  · obtain ⟨hd0, hd1, hc0', hc1', heq0, heq1⟩ := h t ht (x 0)
    have hx_eq := single_zero_eq_self_fin_one x
    have hc0 : ContDiffAt ℝ 2 (fun y ↦ z t y 0) x :=
      (contDiffAt_fin_one_slice_iff (fun y ↦ z t y 0) x).mpr hc0'
    have hc1 : ContDiffAt ℝ 2 (fun y ↦ z t y 1) x :=
      (contDiffAt_fin_one_slice_iff (fun y ↦ z t y 1) x).mpr hc1'
    simp only [hx_eq] at hd0 hd1 heq0 heq1
    refine ⟨⟨hd0, hc0, ?_⟩, ⟨hd1, hc1, ?_⟩⟩
    · rw [laplacian_fin_one_complex_eq_deriv_deriv hc0]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, one_mul, Complex.ofReal_one]
      linear_combination heq0
    · rw [laplacian_fin_one_complex_eq_deriv_deriv hc1]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination heq1

/-- Lifting scalar profiles `(Ψ₁, Ψ₂)` to `EuclideanSpace ℝ (Fin 1)` turns `IsLinearizedRD1DSol`
into `IsMultiSpeciesLinearRDSol A ![1, δ₂] I`. -/
theorem isMultiSpeciesLinearRDSol_fin_two_lift_iff (A : Matrix (Fin 2) (Fin 2) ℝ) (δ₂ : ℝ)
    (I : Set ℝ) (Ψ₁ Ψ₂ : ℝ → ℝ → ℂ) :
    IsMultiSpeciesLinearRDSol A ![1, δ₂] I
      (fun t (x : EuclideanSpace ℝ (Fin 1)) ↦ ![Ψ₁ t (x 0), Ψ₂ t (x 0)]) ↔
      IsLinearizedRD1DSol A δ₂ I Ψ₁ Ψ₂ := by
  rw [isMultiSpeciesLinearRDSol_fin_two_iff]
  simp

/-! ### 3. Block Parameter Matrix, Finite Differences, and Regression Parameter Estimation -/

/-- Block parameter matrix `Θ = [A  diag(δ)] : Matrix (Fin α) (Fin α ⊕ Fin α) ℝ` combining the
reaction Jacobian `A` and diagonal diffusivity entries `δ`. -/
def blockParameterMatrix {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    Matrix (Fin α) (Fin α ⊕ Fin α) ℝ :=
  Matrix.of fun m col ↦ Sum.elim (A m) (Matrix.diagonal δ m) col

theorem blockParameterMatrix_def {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    blockParameterMatrix A δ =
      Matrix.of fun m col ↦ Sum.elim (A m) (Matrix.diagonal δ m) col := rfl

@[simp, grind =] theorem blockParameterMatrix_inl {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (m n : Fin α) :
    blockParameterMatrix A δ m (Sum.inl n) = A m n := rfl

@[simp, grind =] theorem blockParameterMatrix_inr {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (m n : Fin α) :
    blockParameterMatrix A δ m (Sum.inr n) = if m = n then δ m else 0 := by
  simp [blockParameterMatrix_def, Matrix.diagonal_apply]

/-- Stacked state-and-curvature feature vector `F = [z; z_{xx}] : Fin α ⊕ Fin α → ℝ`. -/
def stackedFeature {α : ℕ} (z z_xx : Fin α → ℝ) : Fin α ⊕ Fin α → ℝ :=
  Sum.elim z z_xx

theorem stackedFeature_def {α : ℕ} (z z_xx : Fin α → ℝ) :
    stackedFeature z z_xx = Sum.elim z z_xx := rfl

@[simp, grind =] theorem stackedFeature_inl {α : ℕ} (z z_xx : Fin α → ℝ) (n : Fin α) :
    stackedFeature z z_xx (Sum.inl n) = z n := rfl

@[simp, grind =] theorem stackedFeature_inr {α : ℕ} (z z_xx : Fin α → ℝ) (n : Fin α) :
    stackedFeature z z_xx (Sum.inr n) = z_xx n := rfl

/-- Block matrix-vector factorization `Θ [z; z_{xx}] = A z + diag(δ) z_{xx}`. -/
theorem blockParameterMatrix_mulVec_stackedFeature {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ z z_xx : Fin α → ℝ) :
    (blockParameterMatrix A δ).mulVec (stackedFeature z z_xx) =
      A.mulVec z + (Matrix.diagonal δ).mulVec z_xx := by
  ext m
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, blockParameterMatrix_def,
    stackedFeature_def]

/-- Componentwise expansion `(Θ [z; z_{xx}])_m = (A z)_m + δ_m (z_{xx})_m`. -/
theorem blockParameterMatrix_mulVec_stackedFeature_apply {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ z z_xx : Fin α → ℝ) (m : Fin α) :
    (blockParameterMatrix A δ).mulVec (stackedFeature z z_xx) m =
      A.mulVec z m + δ m * z_xx m := by
  rw [blockParameterMatrix_mulVec_stackedFeature, Pi.add_apply, Matrix.mulVec_diagonal]

/-- Injectivity of `blockParameterMatrix` in both `(A, δ)`. -/
theorem blockParameterMatrix_eq_iff {α : ℕ} {A₁ A₂ : Matrix (Fin α) (Fin α) ℝ}
    {δ₁ δ₂ : Fin α → ℝ} :
    blockParameterMatrix A₁ δ₁ = blockParameterMatrix A₂ δ₂ ↔ A₁ = A₂ ∧ δ₁ = δ₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hδ⟩ ↦ hA ▸ hδ ▸ rfl⟩
  · ext m n
    simpa only [blockParameterMatrix_inl] using congr_fun (congr_fun h m) (Sum.inl n)
  · ext m
    simpa only [blockParameterMatrix_inr, ↓reduceIte] using congr_fun (congr_fun h m) (Sum.inr m)

/-- Forward-Euler finite-difference time derivative estimator `(f(t + dt) - f(t)) / dt`. -/
noncomputable def forwardTimeDiff {α : ℕ} (dt : ℝ) (f : ℝ → Fin α → ℝ) (t : ℝ) (m : Fin α) : ℝ :=
  (f (t + dt) m - f t m) / dt

theorem forwardTimeDiff_def {α : ℕ} (dt : ℝ) (f : ℝ → Fin α → ℝ) (t : ℝ) (m : Fin α) :
    forwardTimeDiff dt f t m = (f (t + dt) m - f t m) / dt := rfl

@[simp, grind =] theorem forwardTimeDiff_apply {α : ℕ} (dt : ℝ) (f : ℝ → Fin α → ℝ) (t : ℝ)
    (m : Fin α) :
    forwardTimeDiff dt f t m = (f (t + dt) m - f t m) / dt := rfl

/-- Central second-order spatial finite-difference estimator
`(g(x + dx) - 2 g(x) + g(x - dx)) / dx^2`. -/
noncomputable def centralSecondSpaceDiff {α : ℕ} (dx : ℝ) (g : ℝ → Fin α → ℝ) (x : ℝ)
    (m : Fin α) : ℝ :=
  (g (x + dx) m - 2 * g x m + g (x - dx) m) / (dx ^ 2)

theorem centralSecondSpaceDiff_def {α : ℕ} (dx : ℝ) (g : ℝ → Fin α → ℝ) (x : ℝ) (m : Fin α) :
    centralSecondSpaceDiff dx g x m = (g (x + dx) m - 2 * g x m + g (x - dx) m) / (dx ^ 2) := rfl

@[simp, grind =] theorem centralSecondSpaceDiff_apply {α : ℕ} (dx : ℝ) (g : ℝ → Fin α → ℝ)
    (x : ℝ) (m : Fin α) :
    centralSecondSpaceDiff dx g x m = (g (x + dx) m - 2 * g x m + g (x - dx) m) / (dx ^ 2) := rfl

/-- For any nonzero step `dt ≠ 0`, `forwardTimeDiff` recovers the exact derivative `c₁` of any
affine vector trajectory `t ↦ c₀ + t • c₁`. -/
theorem forwardTimeDiff_affine {α : ℕ} {dt : ℝ} (hdt : dt ≠ 0) (c₀ c₁ : Fin α → ℝ) (t : ℝ) :
    forwardTimeDiff dt (fun s ↦ c₀ + s • c₁) t = c₁ ∧
      ∀ m : Fin α, forwardTimeDiff dt (fun s ↦ c₀ + s • c₁) t m =
        deriv (fun s ↦ (c₀ + s • c₁) m) t := by
  have heval : forwardTimeDiff dt (fun s ↦ c₀ + s • c₁) t = c₁ := by
    ext m
    simp only [forwardTimeDiff_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hdt]
    ring
  refine ⟨heval, fun m ↦ ?_⟩
  rw [congr_fun heval m]
  have hd : HasDerivAt (fun s : ℝ ↦ c₀ m + s * c₁ m) (c₁ m) t := by
    simpa using ((hasDerivAt_id t).mul_const (c₁ m)).const_add (c₀ m)
  exact hd.deriv.symm

/-- For any nonzero grid spacing `dx ≠ 0`, `centralSecondSpaceDiff` is exact on every quadratic
spatial profile `x ↦ c₀ + x • c₁ + x^2 • c₂`, matching `2 • c₂` and `deriv (deriv ...) x`. -/
theorem centralSecondSpaceDiff_quadratic {α : ℕ} {dx : ℝ} (hdx : dx ≠ 0)
    (c₀ c₁ c₂ : Fin α → ℝ) (x : ℝ) :
    centralSecondSpaceDiff dx (fun y ↦ c₀ + y • c₁ + (y ^ 2) • c₂) x = (2 : ℝ) • c₂ ∧
      ∀ m : Fin α, centralSecondSpaceDiff dx (fun y ↦ c₀ + y • c₁ + (y ^ 2) • c₂) x m =
        deriv (deriv (fun y ↦ (c₀ + y • c₁ + (y ^ 2) • c₂) m)) x := by
  have heval : centralSecondSpaceDiff dx (fun y ↦ c₀ + y • c₁ + (y ^ 2) • c₂) x = (2 : ℝ) • c₂ := by
    ext m
    simp only [centralSecondSpaceDiff_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [pow_ne_zero 2 hdx]
    ring
  refine ⟨heval, fun m ↦ ?_⟩
  rw [congr_fun heval m, Pi.smul_apply, smul_eq_mul]
  have hd1 : deriv (fun y : ℝ ↦ c₀ m + y * c₁ m + y ^ 2 * c₂ m) =
      fun y : ℝ ↦ c₁ m + 2 * y * c₂ m := funext fun y ↦ by
    have hq : HasDerivAt (fun z : ℝ ↦ c₀ m + z * c₁ m + z ^ 2 * c₂ m)
        (c₁ m + 2 * y * c₂ m) y :=
      ((((hasDerivAt_id y).mul_const (c₁ m)).const_add (c₀ m)).add
        ((hasDerivAt_pow 2 y).mul_const (c₂ m))).congr_deriv (by ring)
    exact hq.deriv
  have hd2 : HasDerivAt (fun y : ℝ ↦ c₁ m + 2 * y * c₂ m) (2 * c₂ m) x :=
    (((hasDerivAt_id x).const_mul 2 |>.mul_const (c₂ m)).const_add (c₁ m)).congr_deriv (by ring)
  exact (congr_arg (fun h ↦ deriv h x) hd1 |>.trans hd2.deriv).symm

/-- Filter convergence of `forwardTimeDiff dt f t m` to `f'` as `dt → 0` (`dt ≠ 0`) whenever
`HasDerivAt (fun s ↦ f s m) f' t`. -/
theorem tendsto_forwardTimeDiff_nhdsWithin_zero_apply {α : ℕ} {f : ℝ → Fin α → ℝ} {t : ℝ}
    {m : Fin α} {f' : ℝ} (hf : HasDerivAt (fun s ↦ f s m) f' t) :
    Tendsto (fun dt ↦ forwardTimeDiff dt f t m) (𝓝[≠] 0) (𝓝 f') := by
  have hslope := hf.tendsto_slope_zero
  refine hslope.congr fun dt ↦ ?_
  simp [forwardTimeDiff_apply, smul_eq_mul, div_eq_inv_mul]

/-- Joint vector filter convergence of `forwardTimeDiff dt f t` to `f'` as `dt → 0` (`dt ≠ 0`). -/
theorem tendsto_forwardTimeDiff_nhdsWithin_zero {α : ℕ} {f : ℝ → Fin α → ℝ} {t : ℝ}
    {f' : Fin α → ℝ} (hf : ∀ m : Fin α, HasDerivAt (fun s ↦ f s m) (f' m) t) :
    Tendsto (fun dt ↦ forwardTimeDiff dt f t) (𝓝[≠] 0) (𝓝 f') :=
  tendsto_pi_nhds.mpr fun m ↦ tendsto_forwardTimeDiff_nhdsWithin_zero_apply (hf m)

/-- Unsquared Euclidean residual-norm sum regression objective
`∑_{i, j} ‖Z_t(x_j, t_i) - Θ [Z(x_j, t_i); Z_{xx}(x_j, t_i)]‖₂`. -/
noncomputable def normSumLoss {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ)
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) : ℝ :=
  ∑ i : Fin β, ∑ j : Fin γ,
    ‖(WithLp.toLp 2
      (Z_t j i - (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i))) :
      EuclideanSpace ℝ (Fin α))‖

theorem normSumLoss_def {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ)
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    normSumLoss Z_t Z Z_xx A δ =
      ∑ i : Fin β, ∑ j : Fin γ,
        ‖(WithLp.toLp 2
          (Z_t j i - (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i))) :
          EuclideanSpace ℝ (Fin α))‖ := rfl

@[simp, grind =] theorem normSumLoss_apply {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ)
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    normSumLoss Z_t Z Z_xx A δ =
      ∑ i : Fin β, ∑ j : Fin γ,
        ‖(WithLp.toLp 2
          (Z_t j i - (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i))) :
          EuclideanSpace ℝ (Fin α))‖ := rfl

/-- Squared Euclidean residual least-squares regression objective
`∑_{i, j} ‖Z_t(x_j, t_i) - Θ [Z(x_j, t_i); Z_{xx}(x_j, t_i)]‖₂^2`. -/
noncomputable def leastSquaresLoss {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ)
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) : ℝ :=
  ∑ i : Fin β, ∑ j : Fin γ,
    ‖(WithLp.toLp 2
      (Z_t j i - (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i))) :
      EuclideanSpace ℝ (Fin α))‖ ^ 2

theorem leastSquaresLoss_def {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ)
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    leastSquaresLoss Z_t Z Z_xx A δ =
      ∑ i : Fin β, ∑ j : Fin γ,
        ‖(WithLp.toLp 2
          (Z_t j i - (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i))) :
          EuclideanSpace ℝ (Fin α))‖ ^ 2 := rfl

@[simp, grind =] theorem leastSquaresLoss_apply {γ β α : ℕ}
    (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ) (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    leastSquaresLoss Z_t Z Z_xx A δ =
      ∑ i : Fin β, ∑ j : Fin γ,
        ‖(WithLp.toLp 2
          (Z_t j i - (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i))) :
          EuclideanSpace ℝ (Fin α))‖ ^ 2 := rfl

/-- Nonnegativity of `normSumLoss`. -/
theorem normSumLoss_nonneg {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ)
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    0 ≤ normSumLoss Z_t Z Z_xx A δ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Nonnegativity of `leastSquaresLoss`. -/
theorem leastSquaresLoss_nonneg {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ)
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    0 ≤ leastSquaresLoss Z_t Z Z_xx A δ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private noncomputable def predictionLinearMap {γ β α : ℕ} (Z Z_xx : Fin γ → Fin β → Fin α → ℝ) :
    (Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ)) →ₗ[ℝ]
      (Fin γ → Fin β → EuclideanSpace ℝ (Fin α)) where
  toFun p j i := WithLp.toLp 2
    ((blockParameterMatrix p.1 p.2).mulVec (stackedFeature (Z j i) (Z_xx j i)))
  map_add' p q := by
    ext j i m
    have hadd : blockParameterMatrix (p.1 + q.1) (p.2 + q.2) =
        blockParameterMatrix p.1 p.2 + blockParameterMatrix q.1 q.2 := by
      ext r c; cases c <;> simp; split_ifs <;> simp
    simp [hadd, Matrix.add_mulVec]
  map_smul' c p := by
    ext j i m
    have hsmul : blockParameterMatrix (c • p.1) (c • p.2) = c • blockParameterMatrix p.1 p.2 := by
      ext r col; cases col <;> simp
    simp [hsmul, Matrix.smul_mulVec]

private lemma exists_min_on_prediction_range {γ β α : ℕ} (Z Z_xx : Fin γ → Fin β → Fin α → ℝ)
    {L : (Fin γ → Fin β → EuclideanSpace ℝ (Fin α)) → ℝ} (hL_cont : Continuous L)
    {R : ℝ} (hR : 0 ≤ R)
    (hcoerc : ∀ y : Fin γ → Fin β → EuclideanSpace ℝ (Fin α), L y ≤ L 0 → ‖y‖ ≤ R) :
    ∃ p_star : Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ),
      ∀ p : Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ),
        L (predictionLinearMap Z Z_xx p_star) ≤ L (predictionLinearMap Z Z_xx p) := by
  let T := predictionLinearMap Z Z_xx
  let S : Submodule ℝ (Fin γ → Fin β → EuclideanSpace ℝ (Fin α)) := LinearMap.range T
  let K : Set (Fin γ → Fin β → EuclideanSpace ℝ (Fin α)) := Metric.closedBall 0 R ∩ (S : Set _)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall 0 R).inter_right S.isClosed_of_finiteDimensional
  have h0_mem : (0 : Fin γ → Fin β → EuclideanSpace ℝ (Fin α)) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr (by rwa [norm_zero]), S.zero_mem⟩
  obtain ⟨y_star, hy_mem, hy_min⟩ := hK_compact.exists_isMinOn ⟨0, h0_mem⟩ hL_cont.continuousOn
  obtain ⟨p_star, rfl⟩ := hy_mem.2
  have hy_min' := isMinOn_iff.mp hy_min
  refine ⟨p_star, fun p ↦ ?_⟩
  by_cases hle : L (T p) ≤ L 0
  · exact hy_min' (T p) ⟨mem_closedBall_zero_iff.mpr (hcoerc (T p) hle),
      LinearMap.mem_range_self T p⟩
  · push Not at hle
    exact (hy_min' 0 h0_mem).trans hle.le

/-- **Global Existence of Optimal Parameter Fit (`normSumLoss`)**: for any grid sizes `γ, β, α : ℕ`
and any spatio-temporal arrays `Z_t, Z, Z_xx`, there exists `(A_star, δ_star)` globally minimizing
`normSumLoss Z_t Z Z_xx` over all `Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ)`. -/
theorem exists_minimizer_normSumLoss {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ) :
    ∃ p_star : Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ),
      ∀ A : Matrix (Fin α) (Fin α) ℝ, ∀ δ : Fin α → ℝ,
        normSumLoss Z_t Z Z_xx p_star.1 p_star.2 ≤ normSumLoss Z_t Z Z_xx A δ := by
  let y₀ : Fin γ → Fin β → EuclideanSpace ℝ (Fin α) := fun j i ↦ WithLp.toLp 2 (Z_t j i)
  let L : (Fin γ → Fin β → EuclideanSpace ℝ (Fin α)) → ℝ :=
    fun y ↦ ∑ i : Fin β, ∑ j : Fin γ, ‖y₀ j i - y j i‖
  have hL_cont : Continuous L := by dsimp [L]; fun_prop
  have hL0_nn : 0 ≤ L 0 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let R : ℝ := ‖y₀‖ + L 0
  have hR_nn : 0 ≤ R := add_nonneg (norm_nonneg y₀) hL0_nn
  have hcoerc : ∀ y : Fin γ → Fin β → EuclideanSpace ℝ (Fin α), L y ≤ L 0 → ‖y‖ ≤ R := by
    intro y hle
    refine (pi_norm_le_iff_of_nonneg hR_nn).mpr fun j ↦
      (pi_norm_le_iff_of_nonneg hR_nn).mpr fun i ↦ ?_
    have hterm_j : ‖y₀ j i - y j i‖ ≤ ∑ j' : Fin γ, ‖y₀ j' i - y j' i‖ :=
      Finset.single_le_sum (f := fun j' : Fin γ ↦ ‖y₀ j' i - y j' i‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have hterm_ij : ∑ j' : Fin γ, ‖y₀ j' i - y j' i‖ ≤ L y :=
      Finset.single_le_sum (f := fun i' : Fin β ↦ ∑ j' : Fin γ, ‖y₀ j' i' - y j' i'‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    have hy₀_le : ‖y₀ j i‖ ≤ ‖y₀‖ := (norm_le_pi_norm (y₀ j) i).trans (norm_le_pi_norm y₀ j)
    have htri : ‖y j i‖ - ‖y₀ j i‖ ≤ ‖y₀ j i - y j i‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le (y j i) (y₀ j i)
    dsimp [R]; linarith
  obtain ⟨p_star, hp_star⟩ := exists_min_on_prediction_range Z Z_xx hL_cont hR_nn hcoerc
  have hL_eq : ∀ p : Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ),
      L (predictionLinearMap Z Z_xx p) = normSumLoss Z_t Z Z_xx p.1 p.2 := fun p ↦ by
    simp only [L, normSumLoss_apply, y₀, predictionLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  exact ⟨p_star, fun A δ ↦ by simpa only [hL_eq] using hp_star (A, δ)⟩

/-- **Global Existence of Optimal Parameter Fit (`leastSquaresLoss`)**: for any grid sizes
`γ, β, α : ℕ` and any arrays `Z_t, Z, Z_xx`, there exists `(A_star, δ_star)` globally minimizing
`leastSquaresLoss Z_t Z Z_xx` over all `Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ)`. -/
theorem exists_minimizer_leastSquaresLoss {γ β α : ℕ} (Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ) :
    ∃ p_star : Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ),
      ∀ A : Matrix (Fin α) (Fin α) ℝ, ∀ δ : Fin α → ℝ,
        leastSquaresLoss Z_t Z Z_xx p_star.1 p_star.2 ≤ leastSquaresLoss Z_t Z Z_xx A δ := by
  let y₀ : Fin γ → Fin β → EuclideanSpace ℝ (Fin α) := fun j i ↦ WithLp.toLp 2 (Z_t j i)
  let L : (Fin γ → Fin β → EuclideanSpace ℝ (Fin α)) → ℝ :=
    fun y ↦ ∑ i : Fin β, ∑ j : Fin γ, ‖y₀ j i - y j i‖ ^ 2
  have hL_cont : Continuous L := by dsimp [L]; fun_prop
  have hL0_nn : 0 ≤ L 0 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let R : ℝ := ‖y₀‖ + L 0 + 1
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hcoerc : ∀ y : Fin γ → Fin β → EuclideanSpace ℝ (Fin α), L y ≤ L 0 → ‖y‖ ≤ R := by
    intro y hle
    refine (pi_norm_le_iff_of_nonneg hR_nn).mpr fun j ↦
      (pi_norm_le_iff_of_nonneg hR_nn).mpr fun i ↦ ?_
    have hterm_j : ‖y₀ j i - y j i‖ ^ 2 ≤ ∑ j' : Fin γ, ‖y₀ j' i - y j' i‖ ^ 2 :=
      Finset.single_le_sum (f := fun j' : Fin γ ↦ ‖y₀ j' i - y j' i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hterm_ij : ∑ j' : Fin γ, ‖y₀ j' i - y j' i‖ ^ 2 ≤ L y :=
      Finset.single_le_sum (f := fun i' : Fin β ↦ ∑ j' : Fin γ, ‖y₀ j' i' - y j' i'‖ ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hd_le : ‖y₀ j i - y j i‖ ≤ ‖y₀ j i - y j i‖ ^ 2 + 1 := by
      nlinarith [sq_nonneg (‖y₀ j i - y j i‖ - 1 / 2)]
    have hy₀_le : ‖y₀ j i‖ ≤ ‖y₀‖ := (norm_le_pi_norm (y₀ j) i).trans (norm_le_pi_norm y₀ j)
    have htri : ‖y j i‖ - ‖y₀ j i‖ ≤ ‖y₀ j i - y j i‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le (y j i) (y₀ j i)
    dsimp [R]; linarith
  obtain ⟨p_star, hp_star⟩ := exists_min_on_prediction_range Z Z_xx hL_cont hR_nn hcoerc
  have hL_eq : ∀ p : Matrix (Fin α) (Fin α) ℝ × (Fin α → ℝ),
      L (predictionLinearMap Z Z_xx p) = leastSquaresLoss Z_t Z Z_xx p.1 p.2 := fun p ↦ by
    simp only [L, leastSquaresLoss_apply, y₀, predictionLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  exact ⟨p_star, fun A δ ↦ by simpa only [hL_eq] using hp_star (A, δ)⟩

private lemma eq_of_mulVec_stackedFeature_span_top {γ β α : ℕ}
    {Z Z_xx : Fin γ → Fin β → Fin α → ℝ}
    (hspan : Submodule.span ℝ
      (Set.range fun p : Fin γ × Fin β ↦ stackedFeature (Z p.1 p.2) (Z_xx p.1 p.2)) = ⊤)
    {A A₀ : Matrix (Fin α) (Fin α) ℝ} {δ δ₀ : Fin α → ℝ}
    (heq : ∀ j : Fin γ, ∀ i : Fin β,
      (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i)) =
        (blockParameterMatrix A₀ δ₀).mulVec (stackedFeature (Z j i) (Z_xx j i))) :
    A = A₀ ∧ δ = δ₀ := by
  let L₁ := Matrix.toLin' (blockParameterMatrix A δ)
  let L₂ := Matrix.toLin' (blockParameterMatrix A₀ δ₀)
  have hsub : Set.range (fun p : Fin γ × Fin β ↦ stackedFeature (Z p.1 p.2) (Z_xx p.1 p.2)) ⊆
      (LinearMap.eqLocus L₁ L₂ : Set (Fin α ⊕ Fin α → ℝ)) := by
    rintro _ ⟨⟨j, i⟩, rfl⟩
    exact heq j i
  have htop : LinearMap.eqLocus L₁ L₂ = ⊤ :=
    top_unique (hspan ▸ Submodule.span_le.mpr hsub)
  have hL : L₁ = L₂ := LinearMap.ext fun v ↦
    LinearMap.mem_eqLocus.mp (htop.symm ▸ Submodule.mem_top)
  exact blockParameterMatrix_eq_iff.mp (Matrix.toLin'.injective hL)

/-- **Exact Zero-Residual & Unique Parameter Recovery**: when noiseless derivative data `Z_t` is
generated by `(A₀, δ₀)` and the observed stacked features `[Z(x_j, t_i); Z_{xx}(x_j, t_i)]` span
`Fin α ⊕ Fin α → ℝ`, `(A, δ)` globally minimizes `normSumLoss` (and `leastSquaresLoss`) if and
only if `(A, δ) = (A₀, δ₀)`, with zero optimal residual. -/
theorem unique_minimizer_of_exact_linearRD {γ β α : ℕ}
    {Z_t Z Z_xx : Fin γ → Fin β → Fin α → ℝ}
    {A₀ : Matrix (Fin α) (Fin α) ℝ} {δ₀ : Fin α → ℝ}
    (hexact : ∀ j : Fin γ, ∀ i : Fin β,
      Z_t j i = (blockParameterMatrix A₀ δ₀).mulVec (stackedFeature (Z j i) (Z_xx j i)))
    (hspan : Submodule.span ℝ
      (Set.range fun p : Fin γ × Fin β ↦ stackedFeature (Z p.1 p.2) (Z_xx p.1 p.2)) = ⊤)
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) :
    normSumLoss Z_t Z Z_xx A₀ δ₀ = 0 ∧ leastSquaresLoss Z_t Z Z_xx A₀ δ₀ = 0 ∧
      ((∀ A' δ', normSumLoss Z_t Z Z_xx A δ ≤ normSumLoss Z_t Z Z_xx A' δ') ↔
        (A, δ) = (A₀, δ₀)) ∧
      ((∀ A' δ', leastSquaresLoss Z_t Z Z_xx A δ ≤ leastSquaresLoss Z_t Z Z_xx A' δ') ↔
        (A, δ) = (A₀, δ₀)) := by
  have h0_norm : normSumLoss Z_t Z Z_xx A₀ δ₀ = 0 := by
    simp [normSumLoss_apply, hexact]
  have h0_ls : leastSquaresLoss Z_t Z Z_xx A₀ δ₀ = 0 := by
    simp [leastSquaresLoss_apply, hexact]
  refine ⟨h0_norm, h0_ls, ⟨fun hmin ↦ ?_, ?_⟩, ⟨fun hmin ↦ ?_, ?_⟩⟩
  · have hzero : normSumLoss Z_t Z Z_xx A δ = 0 :=
      le_antisymm ((hmin A₀ δ₀).trans_eq h0_norm) (normSumLoss_nonneg Z_t Z Z_xx A δ)
    have hall : ∀ i : Fin β, ∀ j : Fin γ,
        (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i)) =
          (blockParameterMatrix A₀ δ₀).mulVec (stackedFeature (Z j i) (Z_xx j i)) := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mp hzero i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ norm_nonneg _)).mp hi j
        (Finset.mem_univ j)
      have hsub0 : Z_t j i -
          (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i)) = 0 :=
        congr_arg WithLp.ofLp (norm_eq_zero.mp hij)
      rw [← hexact j i]
      exact (sub_eq_zero.mp hsub0).symm
    obtain ⟨rfl, rfl⟩ := eq_of_mulVec_stackedFeature_span_top hspan (fun j i ↦ hall i j)
    rfl
  · rintro ⟨rfl, rfl⟩ A' δ'
    rw [h0_norm]
    exact normSumLoss_nonneg Z_t Z Z_xx A' δ'
  · have hzero : leastSquaresLoss Z_t Z Z_xx A δ = 0 :=
      le_antisymm ((hmin A₀ δ₀).trans_eq h0_ls) (leastSquaresLoss_nonneg Z_t Z Z_xx A δ)
    have hall : ∀ i : Fin β, ∀ j : Fin γ,
        (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i)) =
          (blockParameterMatrix A₀ δ₀).mulVec (stackedFeature (Z j i) (Z_xx j i)) := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hzero i (Finset.mem_univ i)
      have hij := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ j))
      have hsub0 : Z_t j i -
          (blockParameterMatrix A δ).mulVec (stackedFeature (Z j i) (Z_xx j i)) = 0 :=
        congr_arg WithLp.ofLp (norm_eq_zero.mp hij)
      rw [← hexact j i]
      exact (sub_eq_zero.mp hsub0).symm
    obtain ⟨rfl, rfl⟩ := eq_of_mulVec_stackedFeature_span_top hspan (fun j i ↦ hall i j)
    rfl
  · rintro ⟨rfl, rfl⟩ A' δ'
    rw [h0_ls]
    exact leastSquaresLoss_nonneg Z_t Z Z_xx A' δ'

/-! ### 4. Step 5: Multi-Species Dispersion Matrix and Fourier Mode Reduction -/

/-- Wavenumber-dependent `α × α` dispersion matrix `A - κ^2 diag(δ)`. -/
def multiDispersionMatrix {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) (κ : ℝ) :
    Matrix (Fin α) (Fin α) ℝ :=
  A - κ ^ 2 • Matrix.diagonal δ

theorem multiDispersionMatrix_def {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (κ : ℝ) :
    multiDispersionMatrix A δ κ = A - κ ^ 2 • Matrix.diagonal δ := rfl

@[simp, grind =] theorem multiDispersionMatrix_apply_diag {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (κ : ℝ) (m : Fin α) :
    multiDispersionMatrix A δ κ m m = A m m - κ ^ 2 * δ m := by
  simp [multiDispersionMatrix_def]

@[simp, grind =] theorem multiDispersionMatrix_apply_of_ne {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (κ : ℝ) {m n : Fin α} (hmn : m ≠ n) :
    multiDispersionMatrix A δ κ m n = A m n := by
  simp [multiDispersionMatrix_def, hmn]

@[simp, grind =] theorem multiDispersionMatrix_zero {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) :
    multiDispersionMatrix A δ 0 = A := by
  simp [multiDispersionMatrix_def]

@[simp, grind =] theorem multiDispersionMatrix_neg {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (κ : ℝ) :
    multiDispersionMatrix A δ (-κ) = multiDispersionMatrix A δ κ := by
  simp [multiDispersionMatrix_def]

/-- Trace formula `trace (A - κ^2 diag(δ)) = trace A - κ^2 ∑_m δ_m`. -/
theorem trace_multiDispersionMatrix {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (κ : ℝ) :
    (multiDispersionMatrix A δ κ).trace = A.trace - κ ^ 2 * ∑ m : Fin α, δ m := by
  simp [multiDispersionMatrix_def, Matrix.trace, Matrix.diag_apply, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

private lemma laplacian_sin_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ξ x : E) :
    Δ (fun y : E ↦ Real.sin ⟪ξ, y⟫_ℝ) x = -‖ξ‖ ^ 2 * Real.sin ⟪ξ, x⟫_ℝ := by
  let q : E → ℝ := innerSL ℝ ξ
  have hcomp := (Real.contDiff_sin.of_le (m := 2) le_top).contDiffAt.laplacian_comp
    (q := q) (x := x) ((innerSL ℝ ξ).contDiff.of_le le_top).contDiffAt
  have hgrad : ∇ q x = ξ := ext_inner_right ℝ fun v ↦ by
    rw [inner_gradient_left, (innerSL ℝ ξ).fderiv, innerSL_apply_apply]
  have hfq : fderiv ℝ q = fun _ ↦ innerSL ℝ ξ := funext fun _ ↦ (innerSL ℝ ξ).fderiv
  have hlap_q : Δ q x = 0 := by rw [TauCeti.laplacian_eq_traceL, hfq, fderiv_const_apply, map_zero]
  have hd2 : deriv (deriv Real.sin) (q x) = -Real.sin (q x) := by
    rw [Real.deriv_sin, Real.deriv_cos]
  change Δ (Real.sin ∘ q) x = -‖ξ‖ ^ 2 * Real.sin (q x)
  rw [hcomp, hgrad, hlap_q, hd2]; ring

private lemma contDiff_and_laplacian_cexp_inner {d : ℕ} (a c : ℂ)
    (ξ x : EuclideanSpace ℝ (Fin d)) :
    ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦ a * Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * c) x ∧
    Δ (fun y : EuclideanSpace ℝ (Fin d) ↦ a * Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * c) x =
      a * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (-(‖ξ‖ : ℂ) ^ 2 * c) := by
  let f_cos : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.cos ⟪ξ, y⟫_ℝ
  let f_sin : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.sin ⟪ξ, y⟫_ℝ
  let ℓ₁ : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight (a * c)
  let ℓ₂ : ℝ →L[ℝ] ℂ := (1 : ℝ →L[ℝ] ℝ).smulRight (a * Complex.I * c)
  have hcos_c : ContDiff ℝ ⊤ f_cos := TauCeti.PDE.contDiff_cos_inner ξ
  have hsin_c : ContDiff ℝ ⊤ f_sin := Real.contDiff_sin.comp (innerSL ℝ ξ).contDiff
  have hdecomp : (fun y : EuclideanSpace ℝ (Fin d) ↦
      a * Complex.exp (Complex.I * (⟪ξ, y⟫_ℝ : ℂ)) * c) =
      (ℓ₁ ∘ f_cos) + (ℓ₂ ∘ f_sin) := by
    funext y
    simp only [Pi.add_apply, Function.comp_apply, ℓ₁, ℓ₂, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, Complex.real_smul, f_cos, f_sin]
    rw [mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have hc1 : ContDiffAt ℝ 2 (ℓ₁ ∘ f_cos) x :=
    (ℓ₁.contDiff.comp (hcos_c.of_le le_top)).contDiffAt
  have hc2 : ContDiffAt ℝ 2 (ℓ₂ ∘ f_sin) x :=
    (ℓ₂.contDiff.comp (hsin_c.of_le le_top)).contDiffAt
  refine ⟨hdecomp ▸ hc1.add hc2, ?_⟩
  rw [hdecomp, hc1.laplacian_add hc2,
    (hcos_c.of_le (m := 2) le_top).contDiffAt.laplacian_CLM_comp_left,
    (hsin_c.of_le (m := 2) le_top).contDiffAt.laplacian_CLM_comp_left]
  simp only [Function.comp_apply, f_cos, f_sin, TauCeti.PDE.laplacian_cos_inner,
    laplacian_sin_inner, ℓ₁, ℓ₂, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, Complex.real_smul]
  push_cast
  rw [mul_comm Complex.I, Complex.exp_mul_I]
  ring

private lemma hasDerivAt_planeWave_time {d : ℕ} (lam c : ℂ) (ξ x : EuclideanSpace ℝ (Fin d))
    (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * c)
      (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * (lam * c)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul lam
  exact ((hlin.cexp.mul_const _).mul_const c).congr_deriv (by ring)

private lemma multiDispersionMatrix_map_mulVec_apply {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (κ : ℝ) (w : Fin α → ℂ) (m : Fin α) :
    ((multiDispersionMatrix A δ κ).map Complex.ofReal).mulVec w m =
      (∑ n : Fin α, (A m n : ℂ) * w n) - (δ m : ℂ) * (κ : ℂ) ^ 2 * w m := by
  rw [Matrix.mulVec, dotProduct, multiDispersionMatrix_def]
  have hsplit : ∀ n : Fin α, ((A - κ ^ 2 • Matrix.diagonal δ).map Complex.ofReal m n) * w n =
      (A m n : ℂ) * w n - ((κ ^ 2 • Matrix.diagonal δ m n : ℝ) : ℂ) * w n := fun n ↦ by
    simp [sub_mul]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single m]
  · simp only [Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul]
    push_cast; ring
  · intro n _ hnm; simp [Ne.symm hnm]
  · intro hm; exact False.elim (hm (Finset.mem_univ m))

/-- **Multi-Species Fourier Plane-Wave Reduction**: the multidimensional plane wave
`z(t, x) = exp(lam * t) exp(i ⟪ξ, x⟫) w` solves `IsMultiSpeciesLinearRDSol A δ univ` if and only
if `((multiDispersionMatrix A δ ‖ξ‖).map Complex.ofReal).mulVec w = lam • w`. -/
theorem isMultiSpeciesLinearRDSol_exp_fourier_iff {α d : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (lam : ℂ) (w : Fin α → ℂ) :
    IsMultiSpeciesLinearRDSol A δ Set.univ
      (fun t x m ↦ Complex.exp (lam * (t : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * w m) ↔
      ((multiDispersionMatrix A δ ‖ξ‖).map Complex.ofReal).mulVec w = lam • w := by
  rw [isMultiSpeciesLinearRDSol_iff, funext_iff]
  refine ⟨fun h m ↦ ?_, fun heig t _ x m ↦ ?_⟩
  · obtain ⟨_, _, heq⟩ := h 0 (mem_univ 0) 0 m
    rw [(hasDerivAt_planeWave_time lam (w m) ξ 0 0).deriv,
      (contDiff_and_laplacian_cexp_inner (Complex.exp (lam * (0 : ℝ))) (w m) ξ 0).2] at heq
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, inner_zero_right, one_mul] at heq
    rw [multiDispersionMatrix_map_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -heq
  · have hm := heig m
    rw [multiDispersionMatrix_map_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hm
    refine ⟨(hasDerivAt_planeWave_time lam (w m) ξ x t).differentiableAt,
      (contDiff_and_laplacian_cexp_inner (Complex.exp (lam * (t : ℂ))) (w m) ξ x).1, ?_⟩
    rw [(hasDerivAt_planeWave_time lam (w m) ξ x t).deriv,
      (contDiff_and_laplacian_cexp_inner (Complex.exp (lam * (t : ℂ))) (w m) ξ x).2]
    have hfactor : ∀ n : Fin α, (A m n : ℂ) *
        (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * w n) =
        (Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) *
          ((A m n : ℂ) * w n) := fun n ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum]
    linear_combination
      -(Complex.exp (lam * (t : ℂ)) * Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) * hm

private lemma exists_ne_zero_mulVec_eq_smul_iff_eval_charpoly {α : ℕ}
    (B : Matrix (Fin α) (Fin α) ℂ) (lam : ℂ) :
    (∃ w : Fin α → ℂ, w ≠ 0 ∧ B.mulVec w = lam • w) ↔ B.charpoly.eval lam = 0 := by
  let N : Matrix (Fin α) (Fin α) ℂ := Matrix.scalar (Fin α) lam - B
  have hker : ∀ w : Fin α → ℂ, B.mulVec w = lam • w ↔ N.mulVec w = 0 := fun w ↦ by
    have hN : N.mulVec w = lam • w - B.mulVec w := by
      ext m; simp [N, Matrix.sub_mulVec, Matrix.scalar_apply]
    rw [hN, sub_eq_zero, eq_comm]
  simp_rw [hker, Matrix.eval_charpoly]
  change (∃ w : Fin α → ℂ, w ≠ 0 ∧ N.mulVec w = 0) ↔ N.det = 0
  have hdet : N.det = 0 ↔ ¬ IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hinj : Function.Injective N.mulVec ↔ ∀ w : Fin α → ℂ, N.mulVec w = 0 → w = 0 :=
    (LinearMap.ker_eq_bot (f := N.mulVecLin)).symm.trans Matrix.ker_mulVecLin_eq_bot_iff
  rw [hdet, ← Matrix.mulVec_injective_iff_isUnit, hinj, not_forall]
  refine ⟨fun ⟨w, hw, hNw⟩ ↦ ⟨w, fun h ↦ hw (h hNw)⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  push Not at hw
  exact ⟨w, hw.2, hw.1⟩

/-- Nontrivial complex eigenvectors `w ≠ 0` of `multiDispersionMatrix A δ κ` with eigenvalue `lam`
exist iff `lam` is a root of `((multiDispersionMatrix A δ κ).map Complex.ofReal).charpoly`. -/
theorem exists_ne_zero_mulVec_multiDispersionMatrix_iff {α : ℕ}
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) (κ : ℝ) (lam : ℂ) :
    (∃ w : Fin α → ℂ, w ≠ 0 ∧
      ((multiDispersionMatrix A δ κ).map Complex.ofReal).mulVec w = lam • w) ↔
      ((multiDispersionMatrix A δ κ).map Complex.ofReal).charpoly.eval lam = 0 :=
  exists_ne_zero_mulVec_eq_smul_iff_eval_charpoly _ lam

/-- **Characteristic-Polynomial Criterion for Multi-Species Fourier Modes**: a nonzero Fourier
plane wave `exp(lam * t) exp(i ⟪ξ, x⟫) w` (`w ≠ 0`) solves `IsMultiSpeciesLinearRDSol A δ univ`
if and only if `((multiDispersionMatrix A δ ‖ξ‖).map Complex.ofReal).charpoly.eval lam = 0`. -/
theorem exists_ne_zero_isMultiSpeciesLinearRDSol_exp_fourier_iff {α d : ℕ}
    (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (lam : ℂ) :
    (∃ w : Fin α → ℂ, w ≠ 0 ∧ IsMultiSpeciesLinearRDSol A δ Set.univ
      (fun t x m ↦ Complex.exp (lam * (t : ℂ)) *
        Complex.exp (Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) * w m)) ↔
      ((multiDispersionMatrix A δ ‖ξ‖).map Complex.ofReal).charpoly.eval lam = 0 := by
  simp_rw [isMultiSpeciesLinearRDSol_exp_fourier_iff]
  exact exists_ne_zero_mulVec_multiDispersionMatrix_iff A δ ‖ξ‖ lam

/-! ### 5. Step 6: Multi-Species Spectrum, Gershgorin Decay, and Most Unstable Mode -/

/-- Complex eigenvalue set `{lam | charpoly(A - κ^2 diag(δ))(lam) = 0}` at wavenumber `κ`. -/
def multiSpectrum {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) (κ : ℝ) : Set ℂ :=
  {lam : ℂ | ((multiDispersionMatrix A δ κ).map Complex.ofReal).charpoly.eval lam = 0}

theorem multiSpectrum_def {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) (κ : ℝ) :
    multiSpectrum A δ κ =
      {lam : ℂ | ((multiDispersionMatrix A δ κ).map Complex.ofReal).charpoly.eval lam = 0} := rfl

@[simp, grind =] theorem mem_multiSpectrum_iff {α : ℕ} {A : Matrix (Fin α) (Fin α) ℝ}
    {δ : Fin α → ℝ} {κ : ℝ} {lam : ℂ} :
    lam ∈ multiSpectrum A δ κ ↔
      ((multiDispersionMatrix A δ κ).map Complex.ofReal).charpoly.eval lam = 0 := Iff.rfl

@[simp, grind =] theorem multiSpectrum_neg {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (κ : ℝ) :
    multiSpectrum A δ (-κ) = multiSpectrum A δ κ := by
  simp [multiSpectrum_def]

/-- Finiteness of `multiSpectrum A δ κ` for every dimension `α : ℕ`. -/
theorem multiSpectrum_finite {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ) (κ : ℝ) :
    (multiSpectrum A δ κ).Finite := by
  let p := ((multiDispersionMatrix A δ κ).map Complex.ofReal).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  refine p.roots.toFinset.finite_toSet.subset fun lam hlam ↦ ?_
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr hlam)

/-- For `[NeZero α]`, `multiSpectrum A δ κ` is nonempty by the fundamental theorem of algebra. -/
theorem multiSpectrum_nonempty {α : ℕ} [NeZero α] (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (κ : ℝ) :
    (multiSpectrum A δ κ).Nonempty := by
  let p := ((multiDispersionMatrix A δ κ).map Complex.ofReal).charpoly
  have hdeg : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic _).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne α))
  obtain ⟨lam, hlam⟩ := Complex.exists_root hdeg
  exact ⟨lam, hlam⟩

/-- Maximal eigenvalue real part `max_{lam ∈ multiSpectrum A δ κ} Re(lam)` at wavenumber `κ`. -/
noncomputable def maxEigenvalueRealPart {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (κ : ℝ) : ℝ :=
  sSup (Complex.re '' multiSpectrum A δ κ)

theorem maxEigenvalueRealPart_def {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (κ : ℝ) :
    maxEigenvalueRealPart A δ κ = sSup (Complex.re '' multiSpectrum A δ κ) := rfl

@[simp, grind =] theorem maxEigenvalueRealPart_neg {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (κ : ℝ) :
    maxEigenvalueRealPart A δ (-κ) = maxEigenvalueRealPart A δ κ := by
  simp [maxEigenvalueRealPart_def]

/-- Evenness symmetry `maxEigenvalueRealPart A δ |κ| = maxEigenvalueRealPart A δ κ`. -/
theorem maxEigenvalueRealPart_abs {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (κ : ℝ) :
    maxEigenvalueRealPart A δ |κ| = maxEigenvalueRealPart A δ κ := by
  rcases le_or_gt 0 κ with hκ | hκ <;> [rw [abs_of_nonneg hκ]; rw [abs_of_neg hκ]]
  exact maxEigenvalueRealPart_neg A δ κ

/-- For `[NeZero α]`, `maxEigenvalueRealPart A δ κ` is the attained greatest element of
`Complex.re '' multiSpectrum A δ κ`. -/
theorem isGreatest_maxEigenvalueRealPart {α : ℕ} [NeZero α] (A : Matrix (Fin α) (Fin α) ℝ)
    (δ : Fin α → ℝ) (κ : ℝ) :
    IsGreatest (Complex.re '' multiSpectrum A δ κ) (maxEigenvalueRealPart A δ κ) := by
  have hfin : (Complex.re '' multiSpectrum A δ κ).Finite := (multiSpectrum_finite A δ κ).image _
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ((multiSpectrum_nonempty A δ κ).image _)
  have hgreat : IsGreatest (Complex.re '' multiSpectrum A δ κ) (hfin.toFinset.max' hne) :=
    ⟨hfin.mem_toFinset.mp (Finset.max'_mem _ hne),
      fun r hr ↦ Finset.le_max' _ r (hfin.mem_toFinset.mpr hr)⟩
  rwa [maxEigenvalueRealPart_def, hgreat.csSup_eq]

/-- Every eigenvalue `lam ∈ multiSpectrum A δ κ` satisfies
`lam.re ≤ maxEigenvalueRealPart A δ κ`. -/
theorem re_le_maxEigenvalueRealPart {α : ℕ} {A : Matrix (Fin α) (Fin α) ℝ} {δ : Fin α → ℝ}
    {κ : ℝ} {lam : ℂ} (hlam : lam ∈ multiSpectrum A δ κ) :
    lam.re ≤ maxEigenvalueRealPart A δ κ :=
  le_csSup ((multiSpectrum_finite A δ κ).image Complex.re).bddAbove ⟨lam, hlam, rfl⟩

/-- **Gershgorin Row Bound on Dispersion Eigenvalues**: every `lam ∈ multiSpectrum A δ κ` lies in
at least one row disc `Re(lam) ≤ A m m - δ m * κ^2 + ∑_{n ≠ m} |A m n|`. -/
theorem exists_row_gershgorin_bound_of_mem_multiSpectrum {α : ℕ} {A : Matrix (Fin α) (Fin α) ℝ}
    {δ : Fin α → ℝ} {κ : ℝ} {lam : ℂ} (hlam : lam ∈ multiSpectrum A δ κ) :
    ∃ m : Fin α, lam.re ≤ A m m - δ m * κ ^ 2 + ∑ n ∈ Finset.univ.erase m, |A m n| := by
  obtain ⟨w, hw_ne, hBw⟩ :=
    (exists_ne_zero_mulVec_multiDispersionMatrix_iff A δ κ lam).mpr hlam
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : Fin α, w n₀ ≠ 0 := Function.ne_iff.mp hw_ne
  have huniv_ne : (Finset.univ : Finset (Fin α)).Nonempty := ⟨n₀, Finset.mem_univ n₀⟩
  obtain ⟨m, _, hm_max⟩ := Finset.exists_max_image Finset.univ (fun n ↦ ‖w n‖) huniv_ne
  have hwm_pos : 0 < ‖w m‖ := (norm_pos_iff.mpr hn₀).trans_le (hm_max n₀ (Finset.mem_univ n₀))
  have hwm_ne : w m ≠ 0 := norm_ne_zero_iff.mp hwm_pos.ne'
  have hrow := congr_fun hBw m
  rw [multiDispersionMatrix_map_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hrow
  have hdiff : (lam - ((A m m - δ m * κ ^ 2 : ℝ) : ℂ)) * w m =
      ∑ n ∈ Finset.univ.erase m, (A m n : ℂ) * w n := by
    push_cast; linear_combination -hrow
  have hquot : lam - ((A m m - δ m * κ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.univ.erase m, (A m n : ℂ) * (w n / w m) := by
    apply mul_right_cancel₀ hwm_ne
    rw [hdiff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, div_mul_cancel₀ _ hwm_ne]
  have hre_sub : lam.re - (A m m - δ m * κ ^ 2) ≤
      ‖lam - ((A m m - δ m * κ ^ 2 : ℝ) : ℂ)‖ := by
    have h := Complex.re_le_norm (lam - ((A m m - δ m * κ ^ 2 : ℝ) : ℂ))
    rwa [Complex.sub_re, Complex.ofReal_re] at h
  have hnorm_sum : ‖∑ n ∈ Finset.univ.erase m, (A m n : ℂ) * (w n / w m)‖ ≤
      ∑ n ∈ Finset.univ.erase m, |A m n| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div]
    have hdiv_le : ‖w n‖ / ‖w m‖ ≤ 1 :=
      div_le_one_of_le₀ (hm_max n (Finset.mem_univ n)) hwm_pos.le
    nlinarith [abs_nonneg (A m n)]
  refine ⟨m, ?_⟩
  rw [hquot] at hre_sub
  linarith

/-- **Gershgorin High-Wavenumber Decay**: for `[NeZero α]` and strictly positive diffusivities
`∀ m, 0 < δ m`, `maxEigenvalueRealPart A δ κ → -∞` as `κ → +∞`. -/
theorem tendsto_maxEigenvalueRealPart_atTop_atBot {α : ℕ} [NeZero α]
    (A : Matrix (Fin α) (Fin α) ℝ) {δ : Fin α → ℝ} (hδ : ∀ m : Fin α, 0 < δ m) :
    Tendsto (maxEigenvalueRealPart A δ) atTop atBot := by
  have huniv : (Finset.univ : Finset (Fin α)).Nonempty := Finset.univ_nonempty
  let rowBound : Fin α → ℝ := fun m ↦ A m m + ∑ n ∈ Finset.univ.erase m, |A m n|
  let C : ℝ := (Finset.univ.image rowBound).max' (huniv.image rowBound)
  let δ_min : ℝ := (Finset.univ.image δ).min' (huniv.image δ)
  have hδ_min_pos : 0 < δ_min := by
    rw [Finset.lt_min'_iff]
    rintro _ hx
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    exact hδ m
  have hupper : ∀ κ : ℝ, maxEigenvalueRealPart A δ κ ≤ C - δ_min * κ ^ 2 := fun κ ↦ by
    obtain ⟨⟨lam, hlam, hre⟩, _⟩ := isGreatest_maxEigenvalueRealPart A δ κ
    obtain ⟨m, hm_bound⟩ := exists_row_gershgorin_bound_of_mem_multiSpectrum hlam
    have hC_le : rowBound m ≤ C :=
      Finset.le_max' _ _ (Finset.mem_image_of_mem rowBound (Finset.mem_univ m))
    have hδ_le : δ_min ≤ δ m :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem δ (Finset.mem_univ m))
    dsimp [rowBound] at hC_le
    rw [← hre]
    nlinarith [sq_nonneg κ]
  have hsq : Tendsto (fun κ : ℝ ↦ δ_min * κ ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hδ_min_pos
  have hquad : Tendsto (fun κ : ℝ ↦ C - δ_min * κ ^ 2) atTop atBot := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hsq)
  exact tendsto_atBot_mono hupper hquad

/-- Predicate characterizing `(k_star, lam_star)` as a **most unstable spatial mode** of `(A, δ)`:
`0 ≤ k_star`, `lam_star = maxEigenvalueRealPart A δ k_star`, and `lam_star` globally maximizes
`maxEigenvalueRealPart A δ` across all nonnegative wavenumbers `κ ≥ 0`. -/
def IsMostUnstableMultiMode {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (k_star lam_star : ℝ) : Prop :=
  0 ≤ k_star ∧ lam_star = maxEigenvalueRealPart A δ k_star ∧
    ∀ κ ≥ 0, maxEigenvalueRealPart A δ κ ≤ lam_star

theorem isMostUnstableMultiMode_def {α : ℕ} (A : Matrix (Fin α) (Fin α) ℝ) (δ : Fin α → ℝ)
    (k_star lam_star : ℝ) :
    IsMostUnstableMultiMode A δ k_star lam_star =
      (0 ≤ k_star ∧ lam_star = maxEigenvalueRealPart A δ k_star ∧
        ∀ κ ≥ 0, maxEigenvalueRealPart A δ κ ≤ lam_star) := rfl

@[simp, grind =] theorem isMostUnstableMultiMode_iff {α : ℕ} {A : Matrix (Fin α) (Fin α) ℝ}
    {δ : Fin α → ℝ} {k_star lam_star : ℝ} :
    IsMostUnstableMultiMode A δ k_star lam_star ↔
      0 ≤ k_star ∧ lam_star = maxEigenvalueRealPart A δ k_star ∧
        ∀ κ ≥ 0, maxEigenvalueRealPart A δ κ ≤ lam_star := Iff.rfl

/-- By evenness of `maxEigenvalueRealPart`, a most unstable mode dominates all `κ : ℝ`. -/
theorem IsMostUnstableMultiMode.le_all {α : ℕ} {A : Matrix (Fin α) (Fin α) ℝ} {δ : Fin α → ℝ}
    {k_star lam_star : ℝ} (h : IsMostUnstableMultiMode A δ k_star lam_star) (κ : ℝ) :
    maxEigenvalueRealPart A δ κ ≤ lam_star := by
  rw [← maxEigenvalueRealPart_abs A δ κ]
  exact h.2.2 |κ| (abs_nonneg κ)

/-- Uniqueness of the maximal growth rate `lam_star` across all most unstable modes of `(A, δ)`. -/
theorem IsMostUnstableMultiMode.lam_eq {α : ℕ} {A : Matrix (Fin α) (Fin α) ℝ} {δ : Fin α → ℝ}
    {k₁ lam₁ k₂ lam₂ : ℝ} (h₁ : IsMostUnstableMultiMode A δ k₁ lam₁)
    (h₂ : IsMostUnstableMultiMode A δ k₂ lam₂) :
    lam₁ = lam₂ :=
  le_antisymm (h₁.2.1 ▸ h₂.2.2 k₁ h₁.1) (h₂.2.1 ▸ h₁.2.2 k₂ h₂.1)

/-! ### 6. Two-Component Specialization Bridges to Section 2.1 (`DispersionTheory`) -/

/-- Exact agreement between `multiDispersionMatrix A ![1, δ₂] k` and `dispersionMatrix2D A δ₂ k`. -/
@[simp, grind =] theorem multiDispersionMatrix_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ)
    (δ₂ k : ℝ) :
    multiDispersionMatrix A ![1, δ₂] k = dispersionMatrix2D A δ₂ k := rfl

/-- At `α = 2` and `δ = ![1, δ₂]`, `multiSpectrum` consists of `dispersionEigenvaluePlus` and
`dispersionEigenvalueMinus`. -/
theorem multiSpectrum_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (δ₂ k : ℝ) :
    multiSpectrum A ![1, δ₂] k =
      {dispersionEigenvaluePlus A δ₂ k, dispersionEigenvalueMinus A δ₂ k} := by
  ext lam
  simp [mem_multiSpectrum_iff, multiDispersionMatrix_fin_two,
    charpoly_dispersionMatrix2D_eq_zero_iff_eq_eigenvalues]

/-- Exact agreement between `maxEigenvalueRealPart A ![1, δ₂] k` and
`dominantGrowthRate2D A δ₂ k`. -/
@[simp, grind =] theorem maxEigenvalueRealPart_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ)
    (δ₂ k : ℝ) :
    maxEigenvalueRealPart A ![1, δ₂] k = dominantGrowthRate2D A δ₂ k := by
  have h1 := isGreatest_maxEigenvalueRealPart A ![1, δ₂] k
  have h2 := isGreatest_re_charpoly_dispersionMatrix2D A δ₂ k
  have hset : Complex.re '' multiSpectrum A ![1, δ₂] k =
      {r : ℝ | ∃ lam : ℂ,
        ((dispersionMatrix2D A δ₂ k).map Complex.ofReal).charpoly.eval lam = 0 ∧ lam.re = r} :=
    rfl
  rw [hset] at h1
  exact h1.unique h2

/-- Equivalence between `IsMostUnstableMultiMode A ![1, δ₂] k_star lam_star` and
`IsDominantWavenumber2D A δ₂ k_star ∧ lam_star = dominantGrowthRate2D A δ₂ k_star`. -/
theorem isMostUnstableMultiMode_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ)
    (δ₂ k_star lam_star : ℝ) :
    IsMostUnstableMultiMode A ![1, δ₂] k_star lam_star ↔
      IsDominantWavenumber2D A δ₂ k_star ∧ lam_star = dominantGrowthRate2D A δ₂ k_star := by
  rw [isMostUnstableMultiMode_iff, isDominantWavenumber2D_iff]
  simp only [maxEigenvalueRealPart_fin_two]
  refine ⟨fun ⟨hk, hlam, hall⟩ ↦ ⟨⟨hk, hlam ▸ hall⟩, hlam⟩,
    fun ⟨⟨hk, hall⟩, hlam⟩ ↦ ⟨hk, hlam, hlam.symm ▸ hall⟩⟩

/-- **Existence of Most Unstable Mode in Two-Component Systems**: for every `2 × 2` Jacobian `A`
and `0 < δ₂`, there exists `(k_star, lam_star)` satisfying `IsMostUnstableMultiMode A ![1, δ₂]`. -/
theorem exists_isMostUnstableMultiMode_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) {δ₂ : ℝ}
    (hδ₂ : 0 < δ₂) :
    ∃ k_star lam_star : ℝ, IsMostUnstableMultiMode A ![1, δ₂] k_star lam_star := by
  obtain ⟨k_star, hk⟩ := exists_isDominantWavenumber2D A hδ₂
  exact ⟨k_star, dominantGrowthRate2D A δ₂ k_star,
    (isMostUnstableMultiMode_fin_two_iff A δ₂ k_star _).mpr ⟨hk, rfl⟩⟩

/-! ### 7. End-to-End Pipeline Non-Vacuity: Pre-Tipping vs. Pre-Turing Recovery -/

private def witnessFluctuationZ : Fin 3 → Fin 4 → Fin 2 → ℝ
  | 0, 0 => ![1, 0]
  | 1, 0 => ![-1, 0]
  | 0, 1 => ![0, 1]
  | 1, 1 => ![0, -1]
  | _, _ => ![0, 0]

private def witnessCurvatureZxx : Fin 3 → Fin 4 → Fin 2 → ℝ
  | 0, 2 => ![1, 0]
  | 1, 2 => ![-1, 0]
  | 0, 3 => ![0, 1]
  | 1, 3 => ![0, -1]
  | _, _ => ![0, 0]

private lemma sum_witnessFluctuationZ_eq_zero (i : Fin 4) (m : Fin 2) :
    ∑ j : Fin 3, witnessFluctuationZ j i m = 0 := by
  fin_cases i <;> fin_cases m <;> simp [Fin.sum_univ_three, witnessFluctuationZ]

private lemma span_stackedFeature_witness_eq_top :
    Submodule.span ℝ (Set.range fun p : Fin 3 × Fin 4 ↦
      stackedFeature (witnessFluctuationZ p.1 p.2) (witnessCurvatureZxx p.1 p.2)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let S := Submodule.span ℝ (Set.range fun p : Fin 3 × Fin 4 ↦
    stackedFeature (witnessFluctuationZ p.1 p.2) (witnessCurvatureZxx p.1 p.2))
  have hmem : ∀ j : Fin 3, ∀ i : Fin 4,
      stackedFeature (witnessFluctuationZ j i) (witnessCurvatureZxx j i) ∈ S :=
    fun j i ↦ Submodule.subset_span ⟨(j, i), rfl⟩
  have hv_decomp : v =
      v (Sum.inl 0) • stackedFeature (witnessFluctuationZ 0 0) (witnessCurvatureZxx 0 0) +
      v (Sum.inl 1) • stackedFeature (witnessFluctuationZ 0 1) (witnessCurvatureZxx 0 1) +
      v (Sum.inr 0) • stackedFeature (witnessFluctuationZ 0 2) (witnessCurvatureZxx 0 2) +
      v (Sum.inr 1) • stackedFeature (witnessFluctuationZ 0 3) (witnessCurvatureZxx 0 3) := by
    ext col
    rcases col with m | m <;> fin_cases m <;>
      simp [stackedFeature_def, witnessFluctuationZ, witnessCurvatureZxx]
  rw [hv_decomp]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem _ (hmem 0 0)) (S.smul_mem _ (hmem 0 1)))
    (S.smul_mem _ (hmem 0 2))) (S.smul_mem _ (hmem 0 3))

/-- **End-to-End Methodology Verification (Pre-Tipping vs. Pre-Turing Regimes)**: for any
homogeneous trajectory `y_eq`, there exist nonzero centered fluctuations `Z` and curvatures `Z_xx`
on a 3-site, 4-time, 2-species grid such that centering `Y = y_eq + Z` recovers `(y_eq, Z)`,
regression uniquely identifies `(A₀, δ₀)`, and mode tracking distinguishes pre-tipping (`k_* = 0`,
`λ_* < 0` for `preTippingMatrix`, `δ = ![1, 1/2]`) from pre-Turing (`k_* > 0`, `λ_* < 0` for
`preTuringMatrix`, `δ = ![1, 6]`). -/
theorem endToEnd_methodology_distinguishes_tipping_and_turing
    (y_eq : Fin 4 → Fin 2 → ℝ) :
    ∃ Z Z_xx : Fin 3 → Fin 4 → Fin 2 → ℝ, Z ≠ 0 ∧
      let Y : Fin 3 → Fin 4 → Fin 2 → ℝ := fun j i ↦ y_eq i + Z j i
      spatialEquilibrium Y = y_eq ∧
      spatialFluctuation Y = Z ∧
      (let Z_t_tip := fun j i ↦ (blockParameterMatrix preTippingMatrix ![1, 1 / 2]).mulVec
          (stackedFeature (spatialFluctuation Y j i) (Z_xx j i))
       (∀ A δ, (∀ A' δ', normSumLoss Z_t_tip (spatialFluctuation Y) Z_xx A δ ≤
          normSumLoss Z_t_tip (spatialFluctuation Y) Z_xx A' δ') ↔
          (A, δ) = (preTippingMatrix, ![1, 1 / 2])) ∧
       ∃ lam_star < 0, IsMostUnstableMultiMode preTippingMatrix ![1, 1 / 2] 0 lam_star ∧
         ∀ k_star lam', IsMostUnstableMultiMode preTippingMatrix ![1, 1 / 2] k_star lam' →
           k_star = 0) ∧
      (let Z_t_tur := fun j i ↦ (blockParameterMatrix preTuringMatrix ![1, 6]).mulVec
          (stackedFeature (spatialFluctuation Y j i) (Z_xx j i))
       (∀ A δ, (∀ A' δ', leastSquaresLoss Z_t_tur (spatialFluctuation Y) Z_xx A δ ≤
          leastSquaresLoss Z_t_tur (spatialFluctuation Y) Z_xx A' δ') ↔
          (A, δ) = (preTuringMatrix, ![1, 6])) ∧
       ∃ k_star > 0, ∃ lam_star < 0,
         IsMostUnstableMultiMode preTuringMatrix ![1, 6] k_star lam_star) := by
  have hZ_ne : witnessFluctuationZ ≠ 0 := fun h0 ↦
    (one_ne_zero (α := ℝ)) (by
      simpa [witnessFluctuationZ] using
        congr_fun (congr_fun (congr_fun h0 (0 : Fin 3)) (0 : Fin 4)) (0 : Fin 2))
  have heq_rec : spatialEquilibrium (fun j i ↦ y_eq i + witnessFluctuationZ j i) = y_eq :=
    spatialEquilibrium_add_zeroMean y_eq witnessFluctuationZ sum_witnessFluctuationZ_eq_zero
  have hfluc_rec : spatialFluctuation (fun j i ↦ y_eq i + witnessFluctuationZ j i) =
      witnessFluctuationZ := by
    ext j i m
    rw [spatialFluctuation_def, heq_rec]
    simp
  refine ⟨witnessFluctuationZ, witnessCurvatureZxx, hZ_ne, heq_rec, hfluc_rec, ?_, ?_⟩
  · dsimp only
    rw [hfluc_rec]
    refine ⟨fun A δ ↦ (unique_minimizer_of_exact_linearRD
      (A₀ := preTippingMatrix) (δ₀ := ![1, 1 / 2]) (fun _ _ ↦ rfl)
      span_stackedFeature_witness_eq_top A δ).2.2.1, ?_⟩
    obtain ⟨hstab, hdom0, huniq0⟩ := isDispersionStable_and_dominant_zero_preTippingMatrix
    refine ⟨dominantGrowthRate2D preTippingMatrix (1 / 2) 0,
      (isDispersionStable_iff_dominantGrowthRate2D_neg preTippingMatrix (1 / 2)).mp hstab 0 le_rfl,
      (isMostUnstableMultiMode_fin_two_iff preTippingMatrix (1 / 2) 0 _).mpr ⟨hdom0, rfl⟩,
      fun k_star lam' hm ↦ huniq0 k_star
        ((isMostUnstableMultiMode_fin_two_iff preTippingMatrix (1 / 2) k_star lam').mp hm).1⟩
  · dsimp only
    rw [hfluc_rec]
    refine ⟨fun A δ ↦ (unique_minimizer_of_exact_linearRD
      (A₀ := preTuringMatrix) (δ₀ := ![1, 6]) (fun _ _ ↦ rfl)
      span_stackedFeature_witness_eq_top A δ).2.2.2, ?_⟩
    obtain ⟨_, k_star, hk_dom, hk_pos, hlam_neg, _, _⟩ :=
      exists_pos_dominantWavenumber_preTuringMatrix
    exact ⟨k_star, hk_pos, dominantGrowthRate2D preTuringMatrix 6 k_star, hlam_neg,
      (isMostUnstableMultiMode_fin_two_iff preTuringMatrix 6 k_star _).mpr ⟨hk_dom, rfl⟩⟩

end Papers.arxiv_2510_01959
end
