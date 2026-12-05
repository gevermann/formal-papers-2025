module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxin Liu, Yisheng Song, "An Image Noise
   Level Estimation Based on Tensor T-Product", arXiv:2507.20515,
   https://arxiv.org/abs/2507.20515. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.FieldTheory.Minpoly.Charpoly
public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.Defs
public import PaperLib.Optimization.Conic.CuttingPlane
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import TauCeti.Analysis.Convex.FiniteMean
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gamma.Cdf

import PaperLib.Analysis.Matrix.AscendingWeyl

/-!
# Tensor T-Product Patch Model, Covariance Tensor, and Block-Diagonal Spectrum

Formalization of Sections 2.1, 2.2, and 3.1 (model construction and spectral decomposition) of
Hanxin Liu and Yisheng Song, *An Image Noise Level Estimation Based on Tensor T-Product*
(`arXiv:2507.20515`, `20250728-T-Product.tex`):

1. **Sample covariance and additive noise eigenvalue shift**: centered sample covariance
   `patchSampleCov` (centering columns via `TauCeti.finiteMean ℝ`), its identification with
   `Matrix.sampleCovariance` and `TauCeti.sampleSecondMoment`, positive semidefiniteness, population
   eigenvalue shift `λ_min(Σ_x + σ^2 I) = λ_min(Σ_x) + σ^2`, a finite-sample counterexample to
   literal exact shift for non-isotropic sample realizations, and existence/uniqueness/non-vacuity
   of the gamma-quantile weak-texture threshold `IsWeakTextureThreshold`.
2. **Vector circulant and third-order tensor T-product**: vector circulant matrix
   `Matrix.circulant` (including the explicit `4 × 4` example `circulant_four_eq`), mode-3
   unfolding `Matrix.tUnfold`, folding `Matrix.tFold`, block-circulant operator `Matrix.tCirc`,
   T-product `Matrix.tMul`, the fold/unfold inversion law, and the explicit `p = 3` block-circulant
   matrix layout.
3. **Color-image sliding-window model and block-diagonal spectrum**: sliding-window patch
   extraction `extractPatchTensor` sending an `n₁ × n₂ × 3` color image to an `M₁^2 × s × 3`
   tensor (`s = (n₁ - M₁ + 1) * (n₂ - M₁ + 1)`), slice covariance tensor `sliceCovTensor`,
   shift-identity tensor `shiftIdentity2`, exact identity `unfold (ℬ * ℐ₂) = [Σ_3; Σ_1; Σ_2]`,
   and block-diagonal matrix `bdiagCov` with symmetry, positive semidefiniteness (via
   `Matrix.posSemidef_blockDiagonal_iff`), characteristic polynomial factorization, and exact
   eigenvalue multiset and spectrum decomposition.
4. **Non-vacuous concrete witness**: explicit `4 × 4 × 3` color image with `M₁ = 2` (`s = 9`)
   verifying positive semidefiniteness and slice eigenvalue membership.

## Source correspondence

- `20250728-T-Product.tex:116-143`, Eqs. `\ref{M1}`, `\ref{M2}`, `\ref{M4}`, `\ref{M5}`:
  `centerPatches`, `patchSampleCov`, `patchSampleCov_eq_sampleCovariance`,
  `patchSampleCov_posSemidef`, `eigenvaluesInc_zero_add_smul_one`,
  `sampleCov_add_minEigenvalue_counterexample`, `IsWeakTextureThreshold`,
  `existsUnique_isWeakTextureThreshold`, `isWeakTextureThreshold_nonvacuous` (Eq. `\ref{M6}`
  writes `\hat{\sigma}^2 = g(\lambda_{\min})` schematically with unspecified `g`; the explicit
  linear estimator is developed in Sections 3.1–3.2).
- `20250728-T-Product.tex:144-176`, Definition `\label{M7}`:
  `Matrix.circulant`, `circulant_four_eq`, `tFold_tUnfold_eq`, `tMul_eq_fold_circ_unfold`,
  `tCirc_three_eq`.
- `20250728-T-Product.tex:178-208`, Eq. `\ref{M8}` and Section 3.1:
  `patchCount`, `extractPatchTensor`, `sliceCovTensor`, `shiftIdentity2`, `shiftedCovUnfold`,
  `shiftedCovUnfold_block_eq`, `bdiagCov`, `bdiagCov_isHermitian`, `bdiagCov_posSemidef_iff`,
  `bdiagCov_charpoly`, `eigenvalues_blockDiagonal_multiset`, `bdiagCov_eigenvalues_range`.
- Concrete non-vacuity: `colorImagePatch_nonvacuous`.

## Formalization Notes

- In Eq. `\ref{M8}` (`20250728-T-Product.tex:181`), `u` is written without superscript `j`,
  whereas line 179 defines `u^j` as the mean of `{y_i^j}`; `sliceCovTensor` uses the slice-wise
  mean `fun k ↦ TauCeti.finiteMean ℝ (𝒜 j k)`.
- Eq. `\ref{M4}` (`20250728-T-Product.tex:134`) holds for the population covariance
  `Σ_x + σ^2 I` of signal-independent isotropic noise, not for arbitrary finite-sample empirical
  realizations (`sampleCov_add_minEigenvalue_counterexample`).
-/

public section

namespace Papers.arxiv_2507_20515

open scoped Matrix ComplexOrder
open Matrix TauCeti ProbabilityTheory

/-! ### 1. Patch Sample Covariance and Population Eigenvalue Shift -/

section PatchCovariance

/-- Centered patch matrix obtained by subtracting the column sample mean
`TauCeti.finiteMean ℝ (Y k)` from every column of `Y` (totalized to `0` at `s = 0`). -/
@[expose] noncomputable def centerPatches {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    Matrix (Fin d) (Fin s) ℝ :=
  Matrix.of fun k i ↦ Y k i - TauCeti.finiteMean ℝ (Y k)

/-- Definitional expansion of `centerPatches`. -/
theorem centerPatches_def {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    centerPatches Y = Matrix.of fun k i ↦ Y k i - TauCeti.finiteMean ℝ (Y k) := rfl

@[simp]
theorem centerPatches_apply {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) (k : Fin d) (i : Fin s) :
    centerPatches Y k i = Y k i - TauCeti.finiteMean ℝ (Y k) := rfl

/-- Sample covariance matrix `Σ_y = (1 / s) ∑_{i=1}^s (y_i - u)(y_i - u)ᵀ` of vectorized
patches `Y : Matrix (Fin d) (Fin s) ℝ`, where `u_k = TauCeti.finiteMean ℝ (Y k)`. -/
@[expose] noncomputable def patchSampleCov {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 / (s : ℝ)) • ∑ i : Fin s,
    Matrix.vecMulVec (fun k ↦ Y k i - TauCeti.finiteMean ℝ (Y k))
      (fun k ↦ Y k i - TauCeti.finiteMean ℝ (Y k))

/-- Definitional expansion of `patchSampleCov`. -/
theorem patchSampleCov_def {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    patchSampleCov Y = (1 / (s : ℝ)) • ∑ i : Fin s,
      Matrix.vecMulVec (fun k ↦ Y k i - TauCeti.finiteMean ℝ (Y k))
        (fun k ↦ Y k i - TauCeti.finiteMean ℝ (Y k)) := rfl

/-- Entrywise expansion of `patchSampleCov`. -/
theorem patchSampleCov_apply {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) (a b : Fin d) :
    patchSampleCov Y a b =
      (1 / (s : ℝ)) * ∑ i : Fin s,
        (Y a i - TauCeti.finiteMean ℝ (Y a)) * (Y b i - TauCeti.finiteMean ℝ (Y b)) := by
  simp [patchSampleCov_def, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]

/-- `patchSampleCov Y` coincides with `Matrix.sampleCovariance (centerPatches Y)`. -/
theorem patchSampleCov_eq_sampleCovariance {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    patchSampleCov Y = Matrix.sampleCovariance (centerPatches Y) := by
  ext a b
  rw [patchSampleCov_apply, Matrix.sampleCovariance_apply]
  simp [Fintype.card_fin, smul_eq_mul]

/-- `patchSampleCov Y` coincides with `TauCeti.sampleSecondMoment` of the centered columns. -/
theorem patchSampleCov_eq_sampleSecondMoment {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    patchSampleCov Y = TauCeti.sampleSecondMoment (fun i k ↦ centerPatches Y k i) := by
  rw [patchSampleCov_eq_sampleCovariance, Matrix.sampleCovariance_eq_sampleSecondMoment]

/-- The patch sample covariance matrix is Hermitian (real symmetric). -/
theorem patchSampleCov_isHermitian {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    (patchSampleCov Y).IsHermitian := by
  rw [patchSampleCov_eq_sampleCovariance]
  exact Matrix.isHermitian_sampleCovariance (centerPatches Y)

/-- The patch sample covariance matrix is symmetric. -/
theorem patchSampleCov_isSymm {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    (patchSampleCov Y).IsSymm :=
  (patchSampleCov_isHermitian Y).isSymm

/-- The patch sample covariance matrix is positive semidefinite. -/
theorem patchSampleCov_posSemidef {d s : ℕ} (Y : Matrix (Fin d) (Fin s) ℝ) :
    (patchSampleCov Y).PosSemidef := by
  rw [patchSampleCov_eq_sampleCovariance]
  exact Matrix.posSemidef_sampleCovariance (centerPatches Y)

/-- Population covariance shift: for any real Hermitian matrix `covX` and scalar `c`, adding `c • 1`
shifts every ascending eigenvalue by `c`. -/
theorem eigenvaluesInc_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {covX : Matrix n n ℝ} (hcovX : covX.IsHermitian) (c : ℝ)
    (hcovY : (covX + c • (1 : Matrix n n ℝ)).IsHermitian) (i : Fin (Fintype.card n)) :
    hcovY.eigenvaluesInc i = hcovX.eigenvaluesInc i + c := by
  have heq : covX + c • (1 : Matrix n n ℝ) =
      ((c : ℝ) • (1 : Matrix n n ℝ) + ((1 : ℝ) : ℝ) • covX) := by
    rw [one_smul, add_comm]
  have hAff : ((c : ℝ) • (1 : Matrix n n ℝ) + ((1 : ℝ) : ℝ) • covX).IsHermitian :=
    hcovX.smul_one_add_smul_real c 1
  rw [IsHermitian.eigenvaluesInc_congr heq hcovY hAff,
    hcovX.eigenvaluesInc_smul_one_add_of_nonneg c zero_le_one hAff i]
  ring

/-- In particular, when `n` is nonempty, the minimum eigenvalue shifts by `σ ^ 2` under isotropic
noise covariance `covX + σ ^ 2 • 1`. -/
theorem eigenvaluesInc_zero_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {covX : Matrix n n ℝ} (hcovX : covX.IsHermitian) (σ : ℝ)
    (hcovY : (covX + σ ^ 2 • (1 : Matrix n n ℝ)).IsHermitian) :
    hcovY.eigenvaluesInc ⟨0, Fintype.card_pos⟩ =
      hcovX.eigenvaluesInc ⟨0, Fintype.card_pos⟩ + σ ^ 2 :=
  eigenvaluesInc_add_smul_one hcovX (σ ^ 2) hcovY ⟨0, Fintype.card_pos⟩

/-- Finite-sample counterexample showing that for a literal finite sample `y = x + e` (with
non-isotropic sample noise `e` of empirical variance `1`), the sample minimum eigenvalue satisfies
`λ_min(Σ_y) ≠ λ_min(Σ_x) + σ^2`. -/
theorem sampleCov_add_minEigenvalue_counterexample :
    ∃ (x e : Matrix (Fin 1) (Fin 2) ℝ) (σ : ℝ), σ = 1 ∧
      (patchSampleCov e) 0 0 = σ ^ 2 ∧
      (patchSampleCov_isHermitian (x + e)).eigenvaluesInc ⟨0, by decide⟩ ≠
        (patchSampleCov_isHermitian x).eigenvaluesInc ⟨0, by decide⟩ + σ ^ 2 := by
  refine ⟨Matrix.of ![![1, -1]], Matrix.of ![![-1, 1]], 1, rfl, ?_, ?_⟩
  · simp [patchSampleCov_apply, TauCeti.finiteMean_eq_inv_smul_sum]
    ring
  · have hxy : Matrix.of ![![(1 : ℝ), -1]] + Matrix.of ![![-1, 1]] = 0 := by
      ext i j; fin_cases i; fin_cases j <;> norm_num
    have hcovY0 : patchSampleCov (Matrix.of ![![(1 : ℝ), -1]] + Matrix.of ![![-1, 1]]) = 0 := by
      rw [hxy]; ext i j; simp [patchSampleCov_apply, TauCeti.finiteMean_eq_inv_smul_sum]
    have hcovX1 : patchSampleCov (Matrix.of ![![(1 : ℝ), -1]]) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [patchSampleCov_apply, TauCeti.finiteMean_eq_inv_smul_sum]; ring
    have heig_y : (patchSampleCov_isHermitian
        (Matrix.of ![![(1 : ℝ), -1]] + Matrix.of ![![-1, 1]])).eigenvaluesInc ⟨0, by decide⟩ =
        0 := by
      rw [IsHermitian.eigenvaluesInc_congr hcovY0 (patchSampleCov_isHermitian _) isHermitian_zero]
      exact (isHermitian_zero (n := Fin 1) (α := ℝ)).eigenvaluesInc_zero ⟨0, by decide⟩
    have heig_x : (patchSampleCov_isHermitian
        (Matrix.of ![![(1 : ℝ), -1]])).eigenvaluesInc ⟨0, by decide⟩ = 1 := by
      rw [IsHermitian.eigenvaluesInc_congr hcovX1 (patchSampleCov_isHermitian _) isHermitian_one]
      exact (isHermitian_one (n := Fin 1) (α := ℝ)).eigenvaluesInc_one ⟨0, by decide⟩
    rw [heig_y, heig_x]
    norm_num

/-- Weak-texture quantile threshold predicate matching the regularized gamma CDF relation
`P(X ≤ τ / σ^2) = δ` for shape `α = N / 2` and scale `β = (2 / N) * tr(D_hᵀ D_h + D_vᵀ D_v)`
(rate `1 / β`). -/
@[expose] noncomputable def IsWeakTextureThreshold {N q : ℕ}
    (Dh Dv : Matrix (Fin q) (Fin N) ℝ) (σ δ τ : ℝ) : Prop :=
  let α : ℝ := (N : ℝ) / 2
  let β : ℝ := (2 / (N : ℝ)) * (Dhᵀ * Dh + Dvᵀ * Dv).trace
  0 < σ ∧ 0 < α ∧ 0 < β ∧ 0 ≤ τ ∧
    cdf (gammaMeasure α (1 / β)) (τ / σ ^ 2) = δ

/-- Definitional expansion of `IsWeakTextureThreshold`. -/
theorem isWeakTextureThreshold_def {N q : ℕ} (Dh Dv : Matrix (Fin q) (Fin N) ℝ) (σ δ τ : ℝ) :
    IsWeakTextureThreshold Dh Dv σ δ τ ↔
      let α : ℝ := (N : ℝ) / 2
      let β : ℝ := (2 / (N : ℝ)) * (Dhᵀ * Dh + Dvᵀ * Dv).trace
      0 < σ ∧ 0 < α ∧ 0 < β ∧ 0 ≤ τ ∧
        cdf (gammaMeasure α (1 / β)) (τ / σ ^ 2) = δ := Iff.rfl

/-- Whenever `0 < δ`, any weak-texture threshold `τ` is strictly positive. -/
theorem isWeakTextureThreshold_pos_of_pos {N q : ℕ} {Dh Dv : Matrix (Fin q) (Fin N) ℝ}
    {σ δ τ : ℝ} (hδ : 0 < δ) (hτ : IsWeakTextureThreshold Dh Dv σ δ τ) : 0 < τ := by
  rw [isWeakTextureThreshold_def] at hτ
  rcases hτ with ⟨_, hα, hβ, hτ0, hcdf⟩
  rcases lt_or_eq_of_le hτ0 with hpos | rfl
  · exact hpos
  · exfalso
    have hrate : 0 < 1 / ((2 / (N : ℝ)) * (Dhᵀ * Dh + Dvᵀ * Dv).trace) := div_pos one_pos hβ
    rw [zero_div, TauCeti.Probability.cdf_gammaMeasure_eq hα hrate 0, mul_zero,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl] at hcdf
    linarith

/-- Existence and uniqueness of the weak-texture quantile threshold `τ` (Eq. `\ref{M5}`): for any
`1 ≤ N`, `0 < σ`, positive total filter energy `0 < tr(D_hᵀ D_h + D_vᵀ D_v)`, and `δ ∈ (0, 1)`,
there exists a unique `τ` satisfying `IsWeakTextureThreshold Dh Dv σ δ τ` (and `0 < τ`). -/
theorem existsUnique_isWeakTextureThreshold {N q : ℕ} (hN : 1 ≤ N)
    (Dh Dv : Matrix (Fin q) (Fin N) ℝ) (htr : 0 < (Dhᵀ * Dh + Dvᵀ * Dv).trace)
    {σ δ : ℝ} (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃! τ : ℝ, IsWeakTextureThreshold Dh Dv σ δ τ := by
  let α : ℝ := (N : ℝ) / 2
  let β : ℝ := (2 / (N : ℝ)) * (Dhᵀ * Dh + Dvᵀ * Dv).trace
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hα : 0 < α := by dsimp [α]; positivity
  have hβ : 0 < β := by dsimp [β]; positivity
  have hrate : 0 < 1 / β := div_pos one_pos hβ
  have htend : Filter.Tendsto (TauCeti.regularizedGamma α) Filter.atTop (nhds 1) :=
    TauCeti.tendsto_regularizedGamma_atTop hα
  obtain ⟨b, hb_pos, hb_ge⟩ :=
    ((Filter.eventually_gt_atTop (0 : ℝ)).and (htend.eventually (Ici_mem_nhds hδ1))).exists
  have h0 : TauCeti.regularizedGamma α 0 = 0 :=
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right α le_rfl
  have hmem : δ ∈ Set.Icc (TauCeti.regularizedGamma α 0) (TauCeti.regularizedGamma α b) := by
    rw [h0]
    exact ⟨hδ0.le, hb_ge⟩
  obtain ⟨y, hyIcc, hy⟩ := intermediate_value_Icc hb_pos.le
    (TauCeti.continuous_regularizedGamma α).continuousOn hmem
  let τ : ℝ := β * σ ^ 2 * y
  have hτ_nonneg : 0 ≤ τ := mul_nonneg (mul_nonneg hβ.le (sq_nonneg σ)) hyIcc.1
  have hτ_sat : IsWeakTextureThreshold Dh Dv σ δ τ := by
    rw [isWeakTextureThreshold_def]
    refine ⟨hσ, hα, hβ, hτ_nonneg, ?_⟩
    rw [TauCeti.Probability.cdf_gammaMeasure_eq hα hrate]
    have harg : (1 / β) * (τ / σ ^ 2) = y := by
      dsimp [τ]
      field_simp [hβ.ne', hσ.ne']
    rw [harg, hy]
  refine ⟨τ, hτ_sat, fun τ' hτ' ↦ ?_⟩
  dsimp only at hτ'
  rw [isWeakTextureThreshold_def] at hτ'
  rcases hτ' with ⟨_, _, _, hτ'_nn, hcdf'⟩
  rw [TauCeti.Probability.cdf_gammaMeasure_eq hα hrate] at hcdf'
  have hcdf_eq : TauCeti.regularizedGamma α ((1 / β) * (τ' / σ ^ 2)) =
      TauCeti.regularizedGamma α ((1 / β) * (τ / σ ^ 2)) := by
    rw [hcdf']
    have hτcdf := hτ_sat.2.2.2.2
    rw [TauCeti.Probability.cdf_gammaMeasure_eq hα hrate] at hτcdf
    exact hτcdf.symm
  have harg_eq := (TauCeti.strictMonoOn_regularizedGamma hα).injOn
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) hcdf_eq
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hβinv : 1 / β ≠ 0 := hrate.ne'
  have hdiv_eq := mul_left_cancel₀ hβinv harg_eq
  rw [div_eq_mul_inv, div_eq_mul_inv] at hdiv_eq
  exact mul_right_cancel₀ (inv_ne_zero hσ2) hdiv_eq

/-- Concrete non-vacuity witness for `IsWeakTextureThreshold`: `N = 2`, `q = 1`, `Dh = !![1, 0]`,
`Dv = 0`, `σ = 1`, and `δ = 1 / 2` admit a strictly positive threshold `τ > 0`. -/
theorem isWeakTextureThreshold_nonvacuous :
    let Dh : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let Dv : Matrix (Fin 1) (Fin 2) ℝ := 0
    ∃ τ : ℝ, 0 < τ ∧ IsWeakTextureThreshold Dh Dv 1 (1 / 2) τ := by
  let Dh : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let Dv : Matrix (Fin 1) (Fin 2) ℝ := 0
  have htr : 0 < (Dhᵀ * Dh + Dvᵀ * Dv).trace := by
    simp [Dh, Dv, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨τ, hτ, _⟩ :=
    existsUnique_isWeakTextureThreshold (N := 2) (q := 1) (by decide) Dh Dv htr
      one_pos (δ := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  exact ⟨τ, isWeakTextureThreshold_pos_of_pos (by norm_num) hτ, hτ⟩

end PatchCovariance

/-! ### 2. Vector Circulant and Third-Order Tensor T-Product -/

section TensorTProduct

/-- Explicit `4 × 4` circulant matrix layout of `Matrix.circulant v`. -/
theorem circulant_four_eq {R : Type*} (v : Fin 4 → R) :
    Matrix.circulant v = Matrix.of ![![v 0, v 3, v 2, v 1], ![v 1, v 0, v 3, v 2],
      ![v 2, v 1, v 0, v 3], ![v 3, v 2, v 1, v 0]] := by
  ext i j
  rw [Matrix.circulant_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- `fold(MatVec(𝒜)) = 𝒜` expressed directly via `Matrix.tFold` and `Matrix.tUnfold`. -/
theorem tFold_tUnfold_eq {m n : Type*} {p : ℕ} {R : Type*}
    (𝒜 : Fin p → Matrix m n R) :
    Matrix.tFold (Matrix.tUnfold 𝒜) = 𝒜 :=
  Matrix.tFold_tUnfold 𝒜

/-- T-product `𝒜 * ℬ = fold(circ(𝒜) * MatVec(ℬ))` expressed directly via `Matrix.tMul`,
`Matrix.tFold`, `Matrix.tCirc`, and `Matrix.tUnfold`. -/
theorem tMul_eq_fold_circ_unfold {m n q : Type*} [Fintype n] {p : ℕ} {R : Type*} [Semiring R]
    (𝒜 : Fin p → Matrix m n R) (ℬ : Fin p → Matrix n q R) :
    Matrix.tMul 𝒜 ℬ = Matrix.tFold (Matrix.tCirc 𝒜 * Matrix.tUnfold ℬ) :=
  Matrix.tMul_eq_tFold_tCirc_tUnfold 𝒜 ℬ

/-- Explicit `3 × 3` block layout of `Matrix.tCirc ℬ` for a three-slice tensor
`ℬ : Fin 3 → Matrix m n R`: rows are `(ℬ 0, ℬ 2, ℬ 1)`, `(ℬ 1, ℬ 0, ℬ 2)`, `(ℬ 2, ℬ 1, ℬ 0)`. -/
theorem tCirc_three_eq {m n : Type*} {R : Type*} (ℬ : Fin 3 → Matrix m n R)
    (k l : Fin 3) (i : m) (j : n) :
    Matrix.tCirc ℬ (k, i) (l, j) =
      (![![ℬ 0, ℬ 2, ℬ 1], ![ℬ 1, ℬ 0, ℬ 2], ![ℬ 2, ℬ 1, ℬ 0]] k l) i j := by
  rw [Matrix.tCirc_apply]
  fin_cases k <;> fin_cases l <;> rfl

end TensorTProduct

/-! ### 3. Color-Image Sliding-Window Tensor, `ℬ * ℐ₂`, and `bdiag(B)` Spectrum -/

section ColorImageModel

/-- Number of `M₁ × M₁ × 3` sliding-window patches extracted from an `n₁ × n₂ × 3` color image:
`s = (n₁ - M₁ + 1) * (n₂ - M₁ + 1)`. -/
@[expose] def patchCount (n₁ n₂ M₁ : ℕ) : ℕ :=
  (n₁ - M₁ + 1) * (n₂ - M₁ + 1)

/-- Definitional expansion of `patchCount`. -/
theorem patchCount_def (n₁ n₂ M₁ : ℕ) :
    patchCount n₁ n₂ M₁ = (n₁ - M₁ + 1) * (n₂ - M₁ + 1) := rfl

/-- Rearrange an `n₁ × n₂ × 3` color image (`Fin 3 → Matrix (Fin n₁) (Fin n₂) ℝ`) via an
`M₁ × M₁ × 3` sliding window into the `M₁^2 × s × 3` third-order patch tensor `𝒜`, where each
column of slice `j : Fin 3` is a vectorized `M₁ × M₁` patch of color channel `j`. -/
@[expose] def extractPatchTensor {n₁ n₂ M₁ : ℕ} (h₁ : M₁ ≤ n₁) (h₂ : M₁ ≤ n₂)
    (img : Fin 3 → Matrix (Fin n₁) (Fin n₂) ℝ) :
    Fin 3 → Matrix (Fin (M₁ * M₁)) (Fin (patchCount n₁ n₂ M₁)) ℝ :=
  fun ch ↦ Matrix.of fun p idx ↦
    let pPos := finProdFinEquiv.symm p
    let wPos := finProdFinEquiv.symm idx
    let r : Fin n₁ := ⟨wPos.1.val + pPos.1.val, by
      have hp := pPos.1.isLt
      have hw := wPos.1.isLt
      omega⟩
    let c : Fin n₂ := ⟨wPos.2.val + pPos.2.val, by
      have hp := pPos.2.isLt
      have hw := wPos.2.isLt
      omega⟩
    img ch r c

/-- Every entry of `extractPatchTensor h₁ h₂ img` equals an entry of the source image `img`. -/
theorem exists_eq_extractPatchTensor {n₁ n₂ M₁ : ℕ} (h₁ : M₁ ≤ n₁) (h₂ : M₁ ≤ n₂)
    (img : Fin 3 → Matrix (Fin n₁) (Fin n₂) ℝ)
    (ch : Fin 3) (p : Fin (M₁ * M₁)) (idx : Fin (patchCount n₁ n₂ M₁)) :
    ∃ r : Fin n₁, ∃ c : Fin n₂, extractPatchTensor h₁ h₂ img ch p idx = img ch r c :=
  ⟨_, _, rfl⟩

/-- Slicewise covariance tensor `ℬ : Fin 3 → Matrix (Fin d) (Fin d) ℝ` whose `j`-th frontal slice
is `Σ_{𝒜^j} = patchSampleCov (𝒜 j)`. -/
@[expose] noncomputable def sliceCovTensor {d s : ℕ}
    (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) :
    Fin 3 → Matrix (Fin d) (Fin d) ℝ :=
  fun j ↦ patchSampleCov (𝒜 j)

/-- Definitional expansion of `sliceCovTensor`. -/
theorem sliceCovTensor_def {d s : ℕ} (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) :
    sliceCovTensor 𝒜 = fun j ↦ patchSampleCov (𝒜 j) := rfl

@[simp]
theorem sliceCovTensor_apply {d s : ℕ} (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) (j : Fin 3) :
    sliceCovTensor 𝒜 j = patchSampleCov (𝒜 j) := rfl

/-- Each frontal slice of `sliceCovTensor 𝒜` is Hermitian. -/
theorem sliceCovTensor_isHermitian {d s : ℕ} (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) (j : Fin 3) :
    (sliceCovTensor 𝒜 j).IsHermitian :=
  patchSampleCov_isHermitian (𝒜 j)

/-- Each frontal slice of `sliceCovTensor 𝒜` is positive semidefinite. -/
theorem sliceCovTensor_posSemidef {d s : ℕ} (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) (j : Fin 3) :
    (sliceCovTensor 𝒜 j).PosSemidef :=
  patchSampleCov_posSemidef (𝒜 j)

/-- The third-order shift-identity tensor `ℐ₂` whose second frontal slice (index `1 : Fin 3`) is
the identity matrix `1` and whose remaining slices (`0` and `2`) are `0`. -/
@[expose] def shiftIdentity2 (m : Type*) [DecidableEq m] (R : Type*) [Zero R] [One R] :
    Fin 3 → Matrix m m R :=
  fun k ↦ if k = 1 then 1 else 0

/-- Definitional expansion of `shiftIdentity2`. -/
theorem shiftIdentity2_def (m : Type*) [DecidableEq m] (R : Type*) [Zero R] [One R] :
    shiftIdentity2 m R = fun k ↦ if k = 1 then 1 else 0 := rfl

@[simp]
theorem shiftIdentity2_apply (m : Type*) [DecidableEq m] (R : Type*) [Zero R] [One R]
    (k : Fin 3) :
    shiftIdentity2 m R k = if k = 1 then 1 else 0 := rfl

/-- The unfolded matrix `B = unfold(ℬ * ℐ₂)` computed from a `3`-slice tensor `ℬ`. -/
@[expose] def shiftedCovUnfold {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Semiring R]
    (ℬ : Fin 3 → Matrix m m R) : Matrix (Fin 3 × m) m R :=
  Matrix.tUnfold (Matrix.tMul ℬ (shiftIdentity2 m R))

/-- Definitional expansion of `shiftedCovUnfold`. -/
theorem shiftedCovUnfold_def {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Semiring R]
    (ℬ : Fin 3 → Matrix m m R) :
    shiftedCovUnfold ℬ = Matrix.tUnfold (Matrix.tMul ℬ (shiftIdentity2 m R)) := rfl

/-- Exact identity `tMul ℬ ℐ₂` permutes the three slices from `(ℬ 0, ℬ 1, ℬ 2)` to
`(ℬ 2, ℬ 0, ℬ 1)`. -/
theorem tMul_shiftIdentity2 {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Semiring R]
    (ℬ : Fin 3 → Matrix m m R) (k : Fin 3) :
    Matrix.tMul ℬ (shiftIdentity2 m R) k = ℬ (k - 1) := by
  rw [Matrix.tMul_apply]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ 1))

/-- Exact block-row identity `B = unfold(ℬ * ℐ₂) = [Σ_3; Σ_1; Σ_2]` for the shifted covariance
tensor. -/
theorem shiftedCovUnfold_block_eq {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Semiring R]
    (ℬ : Fin 3 → Matrix m m R) :
    Matrix.tFold (shiftedCovUnfold ℬ) 0 = ℬ 2 ∧
      Matrix.tFold (shiftedCovUnfold ℬ) 1 = ℬ 0 ∧
      Matrix.tFold (shiftedCovUnfold ℬ) 2 = ℬ 1 := by
  rw [shiftedCovUnfold_def, Matrix.tFold_tUnfold]
  refine ⟨?_, ?_, ?_⟩ <;> rw [tMul_shiftIdentity2] <;> rfl

/-- Block-diagonal covariance matrix `bdiag(B) = diag(Σ_3, Σ_1, Σ_2)` formed from the vertical
block slices `Matrix.tFold B`. -/
@[expose] def bdiagCov {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Semiring R]
    (ℬ : Fin 3 → Matrix m m R) : Matrix (m × Fin 3) (m × Fin 3) R :=
  Matrix.blockDiagonal (Matrix.tFold (shiftedCovUnfold ℬ))

/-- Definitional expansion of `bdiagCov`. -/
theorem bdiagCov_def {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [Semiring R]
    (ℬ : Fin 3 → Matrix m m R) :
    bdiagCov ℬ = Matrix.blockDiagonal (Matrix.tFold (shiftedCovUnfold ℬ)) := rfl

/-- `bdiagCov ℬ` is Hermitian whenever each slice `ℬ j` is Hermitian. -/
theorem bdiagCov_isHermitian {m : Type*} [Fintype m] [DecidableEq m] {R : Type*}
    [Semiring R] [StarRing R] {ℬ : Fin 3 → Matrix m m R} (hℬ : ∀ j, (ℬ j).IsHermitian) :
    (bdiagCov ℬ).IsHermitian := by
  rw [bdiagCov_def, Matrix.isHermitian_blockDiagonal_iff]
  intro k
  rw [shiftedCovUnfold_def, Matrix.tFold_tUnfold, tMul_shiftIdentity2]
  exact hℬ (k - 1)

/-- `bdiagCov ℬ` is positive semidefinite over `ℝ` if and only if every slice `ℬ j` is positive
semidefinite, using `Matrix.posSemidef_blockDiagonal_iff`. -/
theorem bdiagCov_posSemidef_iff {m : Type*} [Fintype m] [DecidableEq m]
    {ℬ : Fin 3 → Matrix m m ℝ} :
    (bdiagCov ℬ).PosSemidef ↔ ∀ j, (ℬ j).PosSemidef := by
  rw [bdiagCov_def, Matrix.posSemidef_blockDiagonal_iff]
  constructor
  · intro h j
    have hj := h (j + 1)
    rw [shiftedCovUnfold_def, Matrix.tFold_tUnfold, tMul_shiftIdentity2,
      add_sub_cancel_right] at hj
    exact hj
  · intro h k
    rw [shiftedCovUnfold_def, Matrix.tFold_tUnfold, tMul_shiftIdentity2]
    exact h (k - 1)

/-- In particular, `bdiagCov (sliceCovTensor 𝒜)` is always Hermitian and positive semidefinite. -/
theorem bdiagCov_sliceCovTensor_posSemidef {d s : ℕ} (𝒜 : Fin 3 → Matrix (Fin d) (Fin s) ℝ) :
    (bdiagCov (sliceCovTensor 𝒜)).PosSemidef :=
  bdiagCov_posSemidef_iff.mpr (sliceCovTensor_posSemidef 𝒜)

/-- Characteristic polynomial of `bdiagCov ℬ` factors as `(ℬ 2).charpoly * (ℬ 0).charpoly *
(ℬ 1).charpoly`. -/
theorem bdiagCov_charpoly {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (ℬ : Fin 3 → Matrix m m R) :
    (bdiagCov ℬ).charpoly = (ℬ 2).charpoly * (ℬ 0).charpoly * (ℬ 1).charpoly := by
  rw [bdiagCov_def, Matrix.charpoly_blockDiagonal, Fin.prod_univ_three]
  obtain ⟨h0, h1, h2⟩ := shiftedCovUnfold_block_eq ℬ
  rw [h0, h1, h2]

/-- **Eigenvalue multiset decomposition for uniform block-diagonal real Hermitian matrices**:
the multiset of eigenvalues of `Matrix.blockDiagonal M` equals the sum of the eigenvalue multisets
of the blocks `M i`. -/
theorem eigenvalues_blockDiagonal_multiset {m o : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] {M : o → Matrix m m ℝ}
    (hM : ∀ i, (M i).IsHermitian)
    (hBD : (Matrix.blockDiagonal M).IsHermitian) :
    Multiset.map hBD.eigenvalues Finset.univ.val =
      ∑ i : o, Multiset.map (hM i).eigenvalues Finset.univ.val := by
  have hroots : (Matrix.blockDiagonal M).charpoly.roots =
      (∏ i : o, (M i).charpoly).roots := by
    rw [Matrix.charpoly_blockDiagonal]
  rw [Polynomial.roots_prod] at hroots
  · have hbind : ∀ (s : Finset o) (g : o → Multiset ℝ), s.val.bind g = ∑ i ∈ s, g i := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.insert_val_of_notMem ha, ih, Finset.sum_insert ha]
    rw [hBD.roots_charpoly_eq_eigenvalues] at hroots
    simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots
    have hroots' : Multiset.map hBD.eigenvalues Finset.univ.val =
        Finset.univ.val.bind fun i ↦ Multiset.map (hM i).eigenvalues Finset.univ.val := by
      rw [hroots]
      congr 1
      funext i
      simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
        (hM i).roots_charpoly_eq_eigenvalues
    rw [hbind] at hroots'
    exact hroots'
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (M i).charpoly_monic.ne_zero

/-- Exact eigenvalue multiset of `bdiagCov ℬ` is the sum of the eigenvalue multisets of the three
slices `ℬ 0`, `ℬ 1`, and `ℬ 2`. -/
theorem bdiagCov_eigenvalues_multiset {m : Type*} [Fintype m] [DecidableEq m]
    {ℬ : Fin 3 → Matrix m m ℝ} (hℬ : ∀ j, (ℬ j).IsHermitian)
    (hBD : (bdiagCov ℬ).IsHermitian) :
    Multiset.map hBD.eigenvalues Finset.univ.val =
      Multiset.map (hℬ 2).eigenvalues Finset.univ.val +
        Multiset.map (hℬ 0).eigenvalues Finset.univ.val +
        Multiset.map (hℬ 1).eigenvalues Finset.univ.val := by
  have hfold : ∀ k : Fin 3, (Matrix.tFold (shiftedCovUnfold ℬ) k).IsHermitian := fun k ↦ by
    rw [shiftedCovUnfold_def, Matrix.tFold_tUnfold, tMul_shiftIdentity2]
    exact hℬ (k - 1)
  have hmult := eigenvalues_blockDiagonal_multiset hfold hBD
  rw [Fin.sum_univ_three] at hmult
  obtain ⟨h0, h1, h2⟩ := shiftedCovUnfold_block_eq ℬ
  have e0 : (hfold 0).eigenvalues = (hℬ 2).eigenvalues :=
    (IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [h0])
  have e1 : (hfold 1).eigenvalues = (hℬ 0).eigenvalues :=
    (IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [h1])
  have e2 : (hfold 2).eigenvalues = (hℬ 1).eigenvalues :=
    (IsHermitian.eigenvalues_eq_eigenvalues_iff _ _).mpr (by rw [h2])
  rw [e0, e1, e2] at hmult
  exact hmult

/-- Set-level eigenvalue decomposition `{λ_{bdiag(B)}} = {λ_{Σ_3}} ∪ {λ_{Σ_1}} ∪ {λ_{Σ_2}}`. -/
theorem bdiagCov_eigenvalues_range {m : Type*} [Fintype m] [DecidableEq m]
    {ℬ : Fin 3 → Matrix m m ℝ} (hℬ : ∀ j, (ℬ j).IsHermitian)
    (hBD : (bdiagCov ℬ).IsHermitian) :
    Set.range hBD.eigenvalues =
      Set.range (hℬ 2).eigenvalues ∪ Set.range (hℬ 0).eigenvalues ∪
        Set.range (hℬ 1).eigenvalues := by
  have hmult := bdiagCov_eigenvalues_multiset hℬ hBD
  ext μ
  have hmem := congrArg (fun ms : Multiset ℝ ↦ μ ∈ ms) hmult
  simpa only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Multiset.mem_add,
    Set.mem_union, Set.mem_range, eq_iff_iff] using hmem

end ColorImageModel

/-! ### 4. Non-Vacuous Color-Image Patch Witness -/

section ConcreteWitness

/-- Non-vacuous witness: a `4 × 4 × 3` color image with `M₁ = 2` (`s = 9` patches, `d = 4`)
yields a positive-semidefinite block-diagonal covariance matrix `bdiagCov (sliceCovTensor 𝒜)`
whose eigenvalue set decomposes as the union of the three slice spectra. -/
theorem colorImagePatch_nonvacuous :
    ∃ (img : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ),
      let 𝒜 := extractPatchTensor (n₁ := 4) (n₂ := 4) (M₁ := 2) (by decide) (by decide) img
      let ℬ := sliceCovTensor 𝒜
      patchCount 4 4 2 = 9 ∧
      (bdiagCov ℬ).PosSemidef ∧
      (Matrix.tFold (shiftedCovUnfold ℬ) 0 = ℬ 2 ∧
        Matrix.tFold (shiftedCovUnfold ℬ) 1 = ℬ 0 ∧
        Matrix.tFold (shiftedCovUnfold ℬ) 2 = ℬ 1) ∧
      Set.range (bdiagCov_isHermitian (sliceCovTensor_isHermitian 𝒜)).eigenvalues =
        Set.range (sliceCovTensor_isHermitian 𝒜 2).eigenvalues ∪
          Set.range (sliceCovTensor_isHermitian 𝒜 0).eigenvalues ∪
          Set.range (sliceCovTensor_isHermitian 𝒜 1).eigenvalues := by
  let img : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ :=
    fun ch ↦ Matrix.of fun i j ↦ ((ch.val + 1 : ℕ) : ℝ) * (i.val : ℝ) + (j.val : ℝ)
  refine ⟨img, ?_⟩
  dsimp only
  refine ⟨rfl, bdiagCov_sliceCovTensor_posSemidef _, shiftedCovUnfold_block_eq _,
    bdiagCov_eigenvalues_range (sliceCovTensor_isHermitian _)
      (bdiagCov_isHermitian (sliceCovTensor_isHermitian _))⟩

end ConcreteWitness

end Papers.arxiv_2507_20515
