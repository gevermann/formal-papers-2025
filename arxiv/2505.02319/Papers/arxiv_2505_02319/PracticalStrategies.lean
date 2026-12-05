module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael F. Herbst, Bonan Sun, "Efficient
   Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations",
   arXiv:2505.02319, https://arxiv.org/abs/2505.02319, DOI: https://doi.org/10.1137/25m1759033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.InexactGMRES
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2505_02319.KerkerPreconditioning
public import Papers.arxiv_2505_02319.SternheimerError

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Practical Adaptive Tolerance Strategies, Supercell Scaling, and Solver Efficiency

Formalizes the practical adaptive and static inner conjugate-gradient tolerance strategies
(`grt`, `bal`, `agr`, `D10`, `D100`, `D10n`), static-tolerance GMRES residual stagnation,
real-part and gap-free Schur-complement error bounds, kernel and orbital lower-bound prefactor
reductions, `O(1 / √ℓ)` supercell scaling laws, Brillouin-zone `k`-point crystal strategies, and
logarithmic solver efficiency and superlinear inner-iteration convergence for Michael F. Herbst and
Bonan Sun, *Efficient Krylov methods for linear response in plane-wave electronic structure
calculations* (`arXiv:2505.02319`, DOI: `10.1137/25m1759033`), under standard Lean axioms.

## Main declarations

- **Adaptive & static tolerance strategies**: `adaptiveGMRESFactor`, `adaptiveGMRESFactor_pos`,
  `grtPrefactor`, `grtPrefactor_pos`, `grtTolerance`, `balPrefactor`, `balPrefactor_eq`,
  `balPrefactor_pos`, `balTolerance`, `agrPrefactor`, `agrTolerance`, `agrTolerance_eq`,
  `d10Tolerance`, `d100Tolerance`, `d100Tolerance_lt_d10Tolerance`, `d10nTolerance`,
  `exists_static_tolerance_amplification_fin_two`, `exists_d10Tolerance_stagnation_fin_two`,
  `exists_d100Tolerance_stagnation_fin_two`.
- **Approximation derivations & error bounds**: `gaplessExactPrefactor`,
  `grtPrefactor_eq_of_imagPart_eq_zero`, `gaplessExactPrefactor_le_grtPrefactor`,
  `grtPrefactor_le_sqrt_two_mul_gaplessExactPrefactor`, `grtPrefactor_sqrt_two_bounds`,
  `norm_sternheimer_error_le_of_one_le_gap`,
  `norm_dielectricAdjoint_sub_inexact_le_of_direct_error`,
  `norm_dielectricAdjoint_sub_inexact_le_of_grtPrefactor`,
  `norm_dielectricAdjoint_sub_inexact_le_of_grtPrefactor_real`,
  `norm_dielectricAdjoint_sub_inexact_le_of_grtTolerance`,
  `norm_dyson_residual_le_sqrt_two_of_grt`, `norm_dyson_residual_le_of_grt_real`,
  `grtPrefactor_eq_balPrefactor`, `gaplessExactPrefactor_balPrefactor_bounds`,
  `gaplessExactPrefactor_le_balPrefactor_of_one_le_norm`.
- **Supercell system-size scaling**: `orbital_bound_supercell_invariant`, `balScalePrefactor`,
  `exactScalePrefactor`, `grtScalePrefactor`, `exactScalePrefactor_supercell`,
  `grtScalePrefactor_supercell`, `balScalePrefactor_supercell`, `balPrefactor_supercell_nat`,
  `agrPrefactor_div_balScalePrefactor_supercell`,
  `exists_supercell_lt_agrPrefactor_div_balScalePrefactor`.
- **Perfect-crystal strategies**: `crystalGrtPrefactor`, `crystalGrtTolerance`,
  `crystalBalPrefactor`, `crystalBalTolerance`, `crystalBalPrefactor_eq`,
  `crystalBalPrefactor_eq_of_const_nocc`, `crystalGrtPrefactor_mul_sqrt_nmp_of_const_nocc`.
- **Efficiency metrics & superlinear inner-CG scaling**: `solverEfficiency`,
  `solverEfficiency_pos`, `rpow_neg_solverEfficiency_mul`, `relativeEfficiency`,
  `relativeEfficiency_solverEfficiency_eq`, `one_lt_relativeEfficiency_iff_lt`,
  `relativeEfficiency_eq_two_iff`, `adaptiveGMRESFactor_mul_inv_pow_le`,
  `cg_linear_step_decrease_le_adaptive`, `adaptive_cg_ham_lt_and_one_lt_relativeEfficiency`,
  `practical_strategies_fin_two_nonvacuous`.

## Source correspondence

- `maintext_arxiv.tex` (`arXiv:2505.02319`):
  - Section 3.1 (`sec:gmres_fail`), lines 817–904: static inner tolerances `τ / 10` (`D10`) and
    `τ / 100` (`D100`) and three-order-of-magnitude true-residual stagnation when `‖r̃_i‖ ≤ τ`.
  - Remark 3.8 (`rmk:superlinear_convergence`), lines 1144–1167: geometric growth `~ K⁻ⁱ` of
    adaptive inner tolerances under linear outer GMRES contraction, linear decrease of inner CG
    step counts, and superlinear convergence in total Hamiltonian applications.
  - Section 3.4 & Table 1 (`sec:practical`, `tab:strategies`), lines 1300–1559: practical adaptive
    strategies `grt`, `bal`, `agr`, baseline strategies `D10`, `D100`, `D10n`, real-part `√2`
    comparison (`sec:approx_real`), gap-free Schur-complement error analysis (`sec:approx_gap`),
    kernel screening (`sec:approx_kernel`), and orbital lower-bound substitution
    (`sec:approx_orbital`, `prop:FinvPhi_bound`).
  - Remark 3.11 (`rmk:scaling`), lines 1560–1607: `ℓ`-fold supercell invariance of orbital row-norm
    bounds, `O(1 / √ℓ)` scaling of exact/`grt`/`bal` prefactors, and `√ℓ` divergence of `agr`.
  - Section 4.1.3 (`sec:experiments`), lines 1805–1826: logarithmic solver efficiency `η` and
    relative efficiency `η_rel`.
- `supplement_main_arxiv.tex` (`arXiv:2505.02319`):
  - Appendix B (`supp:approx_gap`), lines 67–106: direct Sternheimer `ℓ²` error vs residual bounds
    without eigenvalue gaps.
  - Appendix F & Table 6 (`supp:perfect_crystals`, `tab:strategies_k`), lines 366–393:
    Brillouin-zone `k`-point `grt` and `bal` strategies and equal-`N_{occ,k}` simplifications.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_02319

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### 1. Practical Adaptive and Static Inner-Tolerance Strategies -/

/-- Common outer-iteration GMRES factor `(σ / (3 * m)) * (τ / r_prev)` shared across adaptive
inner conjugate-gradient tolerance rules. -/
noncomputable def adaptiveGMRESFactor (m : ℕ) (σ τ r_prev : ℝ) : ℝ :=
  (σ / (3 * (m : ℝ))) * (τ / r_prev)
theorem adaptiveGMRESFactor_def (m : ℕ) (σ τ r_prev : ℝ) :
    adaptiveGMRESFactor m σ τ r_prev = (σ / (3 * (m : ℝ))) * (τ / r_prev) := by rfl
@[simp, grind =] theorem adaptiveGMRESFactor_zero_tol (m : ℕ) (σ r_prev : ℝ) :
    adaptiveGMRESFactor m σ 0 r_prev = 0 := by rw [adaptiveGMRESFactor_def, zero_div, mul_zero]
@[simp, grind =] theorem adaptiveGMRESFactor_zero_sigma (m : ℕ) (τ r_prev : ℝ) :
    adaptiveGMRESFactor m 0 τ r_prev = 0 := by rw [adaptiveGMRESFactor_def, zero_div, zero_mul]

/-- Nonnegativity of `adaptiveGMRESFactor` for nonnegative `σ`, `τ`, and `r_prev`. -/
theorem adaptiveGMRESFactor_nonneg {m : ℕ} {σ τ r_prev : ℝ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hr : 0 ≤ r_prev) : 0 ≤ adaptiveGMRESFactor m σ τ r_prev := by
  rw [adaptiveGMRESFactor_def]; positivity

/-- Strict positivity of `adaptiveGMRESFactor` when `0 < m`, `0 < σ`, `0 < τ`, and `0 < r_prev`. -/
theorem adaptiveGMRESFactor_pos {m : ℕ} {σ τ r_prev : ℝ}
    (hm : 0 < m) (hσ : 0 < σ) (hτ : 0 < τ) (hr : 0 < r_prev) :
    0 < adaptiveGMRESFactor m σ τ r_prev := by
  rw [adaptiveGMRESFactor_def]; have : 0 < (m : ℝ) := Nat.cast_pos.mpr hm; positivity

section Strategies
variable {Ng Nb Nocc : ℕ} (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
  (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)

/-- Gap-free real-part prefactor for the conservative (`grt`) inner-tolerance strategy:
`(1 / (‖K v‖ * ‖Re(F⁻¹ Φ)‖_{2,∞})) * (√Ωvol / (2 * f_n * √(Ng * Nocc)))`. -/
noncomputable def grtPrefactor (f : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) : ℝ :=
  (1 / (‖K.toEuclideanLin v‖ *
      (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)) *
    (Real.sqrt Ωvol / (2 * f n * Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))))
theorem grtPrefactor_def (f : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) : grtPrefactor Ωvol W Z Φ f K v n =
      (1 / (‖K.toEuclideanLin v‖ *
          (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)) *
        (Real.sqrt Ωvol / (2 * f n * Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)))) := by rfl

/-- Nonnegativity of `grtPrefactor` when `0 ≤ f n`. -/
theorem grtPrefactor_nonneg {f : Fin Nocc → ℝ} (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) {n : Fin Nocc} (hf : 0 ≤ f n) :
    0 ≤ grtPrefactor Ωvol W Z Φ f K v n := by
  rw [grtPrefactor_def]
  have hre := (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm_nonneg
  positivity

variable {Ωvol} in
/-- Strict positivity of `grtPrefactor` for positive cell volume, grid size, occupation, active
kernel action, and nonzero real-part orbital row norm. -/
theorem grtPrefactor_pos (hΩ : 0 < Ωvol) (hNg : 0 < Ng) {f : Fin Nocc → ℝ}
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) {n : Fin Nocc}
    (hf : 0 < f n) (hKv : K.toEuclideanLin v ≠ 0)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm) :
    0 < grtPrefactor Ωvol W Z Φ f K v n := by
  rw [grtPrefactor_def]
  have h1 : 0 < (Ng : ℝ) := Nat.cast_pos.mpr hNg
  have h2 : 0 < (Nocc : ℝ) := Nat.cast_pos.mpr (Fin.pos n)
  have h3 : 0 < ‖K.toEuclideanLin v‖ := norm_pos_iff.mpr hKv
  positivity

/-- Adaptive inner conjugate-gradient tolerance for the `grt` strategy. -/
noncomputable def grtTolerance (f : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) (m : ℕ) (σ τ r_prev : ℝ) : ℝ :=
  grtPrefactor Ωvol W Z Φ f K v n * adaptiveGMRESFactor m σ τ r_prev
theorem grtTolerance_def (f : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) (m : ℕ) (σ τ r_prev : ℝ) :
    grtTolerance Ωvol W Z Φ f K v n m σ τ r_prev =
      grtPrefactor Ωvol W Z Φ f K v n * adaptiveGMRESFactor m σ τ r_prev := by rfl

end Strategies

/-- Balanced (`bal`) strategy prefactor `(√Ωvol / √Nocc) * (√Ωvol / (2 * f_n * √(Ng * Nocc)))`. -/
noncomputable def balPrefactor (Ωvol : ℝ) (Ng Nocc : ℕ) (f : Fin Nocc → ℝ) (n : Fin Nocc) : ℝ :=
  (Real.sqrt Ωvol / Real.sqrt (Nocc : ℝ)) *
    (Real.sqrt Ωvol / (2 * f n * Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))))
theorem balPrefactor_def (Ωvol : ℝ) (Ng Nocc : ℕ) (f : Fin Nocc → ℝ) (n : Fin Nocc) :
    balPrefactor Ωvol Ng Nocc f n = (Real.sqrt Ωvol / Real.sqrt (Nocc : ℝ)) *
      (Real.sqrt Ωvol / (2 * f n * Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)))) := by rfl
@[simp, grind =] theorem balPrefactor_zero_vol (Ng Nocc : ℕ) (f : Fin Nocc → ℝ) (n : Fin Nocc) :
    balPrefactor 0 Ng Nocc f n = 0 := by rw [balPrefactor_def, Real.sqrt_zero, zero_div, zero_mul]

/-- Closed-form algebraic simplification `balPrefactor = Ωvol / (2 * f n * Nocc * √Ng)` when
`0 ≤ Ωvol`. -/
theorem balPrefactor_eq {Ωvol : ℝ} (hΩ : 0 ≤ Ωvol) (Ng Nocc : ℕ) (f : Fin Nocc → ℝ)
    (n : Fin Nocc) :
    balPrefactor Ωvol Ng Nocc f n = Ωvol / (2 * f n * (Nocc : ℝ) * Real.sqrt (Ng : ℝ)) := by
  rw [balPrefactor_def, div_mul_div_comm, Real.mul_self_sqrt hΩ,
    Real.sqrt_mul (Nat.cast_nonneg Ng)]
  congr 1
  calc Real.sqrt (Nocc : ℝ) * (2 * f n * (Real.sqrt (Ng : ℝ) * Real.sqrt (Nocc : ℝ)))
      = 2 * f n * (Real.sqrt (Nocc : ℝ) * Real.sqrt (Nocc : ℝ)) * Real.sqrt (Ng : ℝ) := by ring
    _ = 2 * f n * (Nocc : ℝ) * Real.sqrt (Ng : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg Nocc)]

/-- Nonnegativity of `balPrefactor` when `0 ≤ f n`. -/
theorem balPrefactor_nonneg (Ωvol : ℝ) (Ng Nocc : ℕ) {f : Fin Nocc → ℝ} {n : Fin Nocc}
    (hf : 0 ≤ f n) : 0 ≤ balPrefactor Ωvol Ng Nocc f n := by rw [balPrefactor_def]; positivity

/-- Strict positivity of `balPrefactor` when `0 < Ωvol`, `0 < Ng`, and `0 < f n`. -/
theorem balPrefactor_pos {Ωvol : ℝ} (hΩ : 0 < Ωvol) {Ng Nocc : ℕ} (hNg : 0 < Ng)
    {f : Fin Nocc → ℝ} {n : Fin Nocc} (hf : 0 < f n) : 0 < balPrefactor Ωvol Ng Nocc f n := by
  rw [balPrefactor_eq hΩ.le]
  have : 0 < (Ng : ℝ) := Nat.cast_pos.mpr hNg
  have : 0 < (Nocc : ℝ) := Nat.cast_pos.mpr (Fin.pos n)
  positivity

/-- Adaptive inner conjugate-gradient tolerance for the `bal` strategy. -/
noncomputable def balTolerance (Ωvol : ℝ) (Ng Nocc : ℕ) (f : Fin Nocc → ℝ) (n : Fin Nocc)
    (m : ℕ) (σ τ r_prev : ℝ) : ℝ :=
  balPrefactor Ωvol Ng Nocc f n * adaptiveGMRESFactor m σ τ r_prev
theorem balTolerance_def (Ωvol : ℝ) (Ng Nocc : ℕ) (f : Fin Nocc → ℝ) (n : Fin Nocc)
    (m : ℕ) (σ τ r_prev : ℝ) : balTolerance Ωvol Ng Nocc f n m σ τ r_prev =
      balPrefactor Ωvol Ng Nocc f n * adaptiveGMRESFactor m σ τ r_prev := by rfl

/-- Unit prefactor `1` for the aggressive (`agr`) adaptive tolerance strategy. -/
def agrPrefactor : ℝ := 1
theorem agrPrefactor_def : agrPrefactor = 1 := by rfl
@[simp, grind =] theorem agrPrefactor_eq_one : agrPrefactor = 1 := by rfl

/-- Adaptive inner conjugate-gradient tolerance for the `agr` strategy. -/
noncomputable def agrTolerance (m : ℕ) (σ τ r_prev : ℝ) : ℝ :=
  agrPrefactor * adaptiveGMRESFactor m σ τ r_prev
theorem agrTolerance_def (m : ℕ) (σ τ r_prev : ℝ) :
    agrTolerance m σ τ r_prev = agrPrefactor * adaptiveGMRESFactor m σ τ r_prev := by rfl
@[simp, grind =] theorem agrTolerance_eq (m : ℕ) (σ τ r_prev : ℝ) :
    agrTolerance m σ τ r_prev = adaptiveGMRESFactor m σ τ r_prev := by
  rw [agrTolerance_def, agrPrefactor_def, one_mul]

/-- Baseline static inner tolerance `τ / 10`. -/
noncomputable def d10Tolerance (τ : ℝ) : ℝ := τ / 10
theorem d10Tolerance_def (τ : ℝ) : d10Tolerance τ = τ / 10 := by rfl
@[simp, grind =] theorem d10Tolerance_zero : d10Tolerance 0 = 0 := by
  rw [d10Tolerance_def, zero_div]

/-- Strict positivity of `d10Tolerance` for `0 < τ`. -/
theorem d10Tolerance_pos {τ : ℝ} (hτ : 0 < τ) : 0 < d10Tolerance τ := by
  rw [d10Tolerance_def]; positivity

/-- Baseline static inner tolerance `τ / 100`. -/
noncomputable def d100Tolerance (τ : ℝ) : ℝ := τ / 100
theorem d100Tolerance_def (τ : ℝ) : d100Tolerance τ = τ / 100 := by rfl
@[simp, grind =] theorem d100Tolerance_zero : d100Tolerance 0 = 0 := by
  rw [d100Tolerance_def, zero_div]

/-- Strict positivity of `d100Tolerance` for `0 < τ`. -/
theorem d100Tolerance_pos {τ : ℝ} (hτ : 0 < τ) : 0 < d100Tolerance τ := by
  rw [d100Tolerance_def]; positivity

/-- Strict ordering `d100Tolerance τ < d10Tolerance τ` for `0 < τ`. -/
theorem d100Tolerance_lt_d10Tolerance {τ : ℝ} (hτ : 0 < τ) :
    d100Tolerance τ < d10Tolerance τ := by rw [d100Tolerance_def, d10Tolerance_def]; linarith

/-- Right-hand-side-normalized static inner tolerance `τ / (10 * ‖δρ₀‖)`. -/
noncomputable def d10nTolerance {Ng : ℕ} (δρ₀ : EuclideanSpace ℝ (Fin Ng)) (τ : ℝ) : ℝ :=
  τ / (10 * ‖δρ₀‖)
theorem d10nTolerance_def {Ng : ℕ} (δρ₀ : EuclideanSpace ℝ (Fin Ng)) (τ : ℝ) :
    d10nTolerance δρ₀ τ = τ / (10 * ‖δρ₀‖) := by rfl
@[simp, grind =] theorem d10nTolerance_zero_tol {Ng : ℕ} (δρ₀ : EuclideanSpace ℝ (Fin Ng)) :
    d10nTolerance δρ₀ 0 = 0 := by rw [d10nTolerance_def, zero_div]
@[simp, grind =] theorem d10nTolerance_zero_rhs {Ng : ℕ} (τ : ℝ) :
    d10nTolerance (0 : EuclideanSpace ℝ (Fin Ng)) τ = 0 := by
  rw [d10nTolerance_def, norm_zero, mul_zero, div_zero]

/-- Strict positivity of `d10nTolerance` when `δρ₀ ≠ 0` and `0 < τ`. -/
theorem d10nTolerance_pos {Ng : ℕ} {δρ₀ : EuclideanSpace ℝ (Fin Ng)} {τ : ℝ}
    (hρ : δρ₀ ≠ 0) (hτ : 0 < τ) : 0 < d10nTolerance δρ₀ τ := by
  rw [d10nTolerance_def]; have : 0 < ‖δρ₀‖ := norm_pos_iff.mpr hρ; positivity

private lemma fgmresCoeff_and_estResidual_unit_col (β : ℝ) :
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    Matrix.fgmresCoeff H β = WithLp.toLp 2 ![β] ∧ Matrix.gmresEstResidual H β = 0 := by
  intro H
  let rhs : EuclideanSpace ℝ (Fin 2) := β • EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![β]
  have hHy : H.toEuclideanLin y = rhs := by
    apply WithLp.ofLp_injective 2; ext i
    fin_cases i <;> simp [H, y, rhs, Matrix.toLpLin_apply, EuclideanSpace.single]
  have hinj : Function.Injective H.toEuclideanLin := fun u w huw ↦ by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j
    simpa [H, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      congr_fun (congr_arg WithLp.ofLp huw) 0
  have hls := Matrix.norm_gmresEstResidual_le H β y
  rw [hHy, sub_self, norm_zero] at hls
  have hest0 : Matrix.gmresEstResidual H β = 0 :=
    norm_eq_zero.mp (le_antisymm hls (norm_nonneg _))
  have hH_coeff : H.toEuclideanLin (Matrix.fgmresCoeff H β) = rhs :=
    (sub_eq_zero.mp (Matrix.gmresEstResidual_def H β ▸ hest0)).symm
  exact ⟨hinj (hH_coeff.trans hHy.symm), hest0⟩

/-- General static-tolerance stagnation theorem on `ℝ²`: for any `0 < tol`, `0 < τ`, and `1 < M`,
there exists a `1`-step inexact Arnoldi decomposition starting from `x₀ = 0` with `e₀ = 0`,
`‖F_{·, 0}‖ = tol`, and `‖gmresEstResidual H β‖ = 0 ≤ τ`, whose GMRES update has true residual
norm `M * τ > τ`. -/
theorem exists_static_tolerance_amplification_fin_two {tol τ M : ℝ}
    (htol : 0 < tol) (hτ : 0 < τ) (hM : 1 < M) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 1) ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
      A.IsInexactSquareArnoldi F V H ∧
        (b - A.toEuclideanLin 0) - 0 = β • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
        ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ = tol ∧ ‖Matrix.gmresEstResidual H β‖ = 0 ∧
        ‖Matrix.gmresEstResidual H β‖ ≤ τ ∧
        ‖A.linearResidual b (Matrix.fgmresUpdate 0 V.firstCols H β)‖ = M * τ ∧
        τ < ‖A.linearResidual b (Matrix.fgmresUpdate 0 V.firstCols H β)‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 - tol, 1]
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![tol], ![0]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let β : ℝ := (M * τ) / tol
  let b : EuclideanSpace ℝ (Fin 2) := β • EuclideanSpace.single 0 1
  have hinex : A.IsInexactSquareArnoldi F V H := by
    rw [Matrix.isInexactSquareArnoldi_iff]
    refine ⟨Matrix.isUnitaryCols_one,
      Matrix.isRectUpperHessenberg_iff.mpr fun i j hij ↦ by fin_cases i <;> fin_cases j <;> omega,
      ?_⟩
    dsimp only [V]; rw [Matrix.mul_firstCols, Matrix.mul_one, Matrix.one_mul]
    ext i j; fin_cases j; fin_cases i <;> simp [A, F, H, Matrix.firstCols_apply]
  have hres₀ : (b - A.toEuclideanLin 0) - 0 = β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    simp [b, V]
  have hf_norm : ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ = tol := by
    have hsq : ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ ^ 2 = tol ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [F, abs_of_pos htol]
    exact (sq_eq_sq₀ (norm_nonneg _) htol.le).mp hsq
  obtain ⟨hcoeff, hest⟩ := fgmresCoeff_and_estResidual_unit_col β
  have hMτ_pos : 0 < M * τ := mul_pos (zero_lt_one.trans hM) hτ
  have htrue : ‖A.linearResidual b (Matrix.fgmresUpdate 0 V.firstCols H β)‖ = M * τ := by
    rw [hinex.linearResidual_fgmresUpdate_eq hres₀, hest, map_zero, zero_add, zero_add, hcoeff]
    have hFvec : F.toEuclideanLin (WithLp.toLp 2 ![β]) = (M * τ) • EuclideanSpace.single 0 1 := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · simp [F, β, Matrix.toLpLin_apply, EuclideanSpace.single, div_mul_cancel₀ _ htol.ne']
      · simp [F, β, Matrix.toLpLin_apply, EuclideanSpace.single]
    rw [hFvec, norm_smul, Real.norm_of_nonneg hMτ_pos.le, EuclideanSpace.single,
      PiLp.norm_single, norm_one, mul_one]
  refine ⟨A, F, V, H, b, β, hinex, hres₀, hf_norm, by rw [hest, norm_zero],
    by rw [hest, norm_zero]; exact hτ.le, htrue, by rw [htrue]; nlinarith⟩

/-- Static `d10Tolerance` (`τ / 10`) stagnation witness on `ℝ²` with true residual `1000 * τ > τ`
despite `‖gmresEstResidual H β‖ = 0 ≤ τ`. -/
theorem exists_d10Tolerance_stagnation_fin_two {τ : ℝ} (hτ : 0 < τ) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 1) ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
      A.IsInexactSquareArnoldi F V H ∧
        (b - A.toEuclideanLin 0) - 0 = β • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
        ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ ≤ d10Tolerance τ ∧ ‖Matrix.gmresEstResidual H β‖ = 0 ∧
        ‖Matrix.gmresEstResidual H β‖ ≤ τ ∧
        ‖A.linearResidual b (Matrix.fgmresUpdate 0 V.firstCols H β)‖ = 1000 * τ ∧
        τ < ‖A.linearResidual b (Matrix.fgmresUpdate 0 V.firstCols H β)‖ := by
  obtain ⟨A, F, V, H, b, β, hinex, hres₀, hfn, hest0, hest_le, htrue, hgt⟩ :=
    exists_static_tolerance_amplification_fin_two (d10Tolerance_pos hτ) hτ
      (by norm_num : (1 : ℝ) < 1000)
  exact ⟨A, F, V, H, b, β, hinex, hres₀, hfn.le, hest0, hest_le, htrue, hgt⟩

/-- Static `d100Tolerance` (`τ / 100`) stagnation witness on `ℝ²` with true residual
`1000 * τ > τ` despite `‖gmresEstResidual H β‖ = 0 ≤ τ`. -/
theorem exists_d100Tolerance_stagnation_fin_two {τ : ℝ} (hτ : 0 < τ) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 1) ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 2)) (β : ℝ),
      A.IsInexactSquareArnoldi F V H ∧
        (b - A.toEuclideanLin 0) - 0 = β • V.toEuclideanLin (EuclideanSpace.single 0 1) ∧
        ‖WithLp.toLp 2 (fun i ↦ F i 0)‖ ≤ d100Tolerance τ ∧ ‖Matrix.gmresEstResidual H β‖ = 0 ∧
        ‖Matrix.gmresEstResidual H β‖ ≤ τ ∧
        ‖A.linearResidual b (Matrix.fgmresUpdate 0 V.firstCols H β)‖ = 1000 * τ ∧
        τ < ‖A.linearResidual b (Matrix.fgmresUpdate 0 V.firstCols H β)‖ := by
  obtain ⟨A, F, V, H, b, β, hinex, hres₀, hfn, hest0, hest_le, htrue, hgt⟩ :=
    exists_static_tolerance_amplification_fin_two (d100Tolerance_pos hτ) hτ
      (by norm_num : (1 : ℝ) < 1000)
  exact ⟨A, F, V, H, b, β, hinex, hres₀, hfn.le, hest0, hest_le, htrue, hgt⟩

/-! ### 2. Real-Part, Gap-Free, Kernel, and Orbital Approximation Bounds -/

section Approximations
variable {Ng Nb Nocc Nunocc : ℕ}

/-- Complex-orbital gapless prefactor `√Ωvol / (2 * f_n * ‖K v‖ * ‖F⁻¹ Φ‖_{2,∞} * √(Ng * Nocc))`. -/
noncomputable def gaplessExactPrefactor (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (f : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) : ℝ :=
  Real.sqrt Ωvol /
    (2 * f n * ‖K.toEuclideanLin v‖ * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
      Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)))
theorem gaplessExactPrefactor_def (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (f : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) :
    gaplessExactPrefactor Ωvol W Z Φ f K v n = Real.sqrt Ωvol /
      (2 * f n * ‖K.toEuclideanLin v‖ * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
        Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))) := by rfl

/-- Nonnegativity of `gaplessExactPrefactor` when `0 ≤ f n`. -/
theorem gaplessExactPrefactor_nonneg (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) {f : Fin Nocc → ℝ}
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) {n : Fin Nocc}
    (hf : 0 ≤ f n) : 0 ≤ gaplessExactPrefactor Ωvol W Z Φ f K v n := by
  rw [gaplessExactPrefactor_def]
  have horb := (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm_nonneg; positivity

/-- When `imagPartMatrix (F⁻¹ Φ) = 0`, `grtPrefactor` equals `gaplessExactPrefactor` identically. -/
theorem grtPrefactor_eq_of_imagPart_eq_zero (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (f : Fin Nocc → ℝ)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc)
    (him : imagPartMatrix (planeWaveInverse Ωvol W Z * Φ) = 0) :
    grtPrefactor Ωvol W Z Φ f K v n = gaplessExactPrefactor Ωvol W Z Φ f K v n := by
  rw [grtPrefactor_def, gaplessExactPrefactor_def,
    maxRowEuclideanNorm_realPartMatrix_eq_of_imagPart_eq_zero him, div_mul_div_comm, one_mul]
  congr 1; ring

/-- Dropping the imaginary part of `F⁻¹ Φ` never decreases the prefactor when `0 ≤ f n` and
`(realPartMatrix (F⁻¹ Φ)).maxRowEuclideanNorm > 0`. -/
theorem gaplessExactPrefactor_le_grtPrefactor (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) {f : Fin Nocc → ℝ}
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) {n : Fin Nocc} (hf : 0 ≤ f n)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm) :
    gaplessExactPrefactor Ωvol W Z Φ f K v n ≤ grtPrefactor Ωvol W Z Φ f K v n := by
  let M := planeWaveInverse Ωvol W Z * Φ
  let D : ℝ := 2 * f n * ‖K.toEuclideanLin v‖ * Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))
  have hD_nn : 0 ≤ D := by positivity
  rw [show gaplessExactPrefactor Ωvol W Z Φ f K v n = Real.sqrt Ωvol / (D * M.maxRowEuclideanNorm)
        by rw [gaplessExactPrefactor_def]; congr 1; ring,
      show grtPrefactor Ωvol W Z Φ f K v n =
        Real.sqrt Ωvol / (D * (realPartMatrix M).maxRowEuclideanNorm)
        by rw [grtPrefactor_def, div_mul_div_comm, one_mul]; congr 1; ring]
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · simp [← hD0]
  · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg Ωvol) (mul_pos hD_pos hre)
      (mul_le_mul_of_nonneg_left (maxRowEuclideanNorm_realPartMatrix_le M) hD_pos.le)

/-- Under comparable real and imaginary orbital row norms, `grtPrefactor` exceeds
`gaplessExactPrefactor` by at most `√2`. -/
theorem grtPrefactor_le_sqrt_two_mul_gaplessExactPrefactor (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ)
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) {f : Fin Nocc → ℝ} (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) {n : Fin Nocc} (hf : 0 ≤ f n)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (him_le : (imagPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm ≤
      (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm) :
    grtPrefactor Ωvol W Z Φ f K v n ≤ Real.sqrt 2 * gaplessExactPrefactor Ωvol W Z Φ f K v n := by
  let M := planeWaveInverse Ωvol W Z * Φ
  let D : ℝ := 2 * f n * ‖K.toEuclideanLin v‖ * Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))
  have hD_nn : 0 ≤ D := by positivity
  rw [show grtPrefactor Ωvol W Z Φ f K v n =
        Real.sqrt Ωvol / (D * (realPartMatrix M).maxRowEuclideanNorm)
        by rw [grtPrefactor_def, div_mul_div_comm, one_mul]; congr 1; ring,
      show gaplessExactPrefactor Ωvol W Z Φ f K v n = Real.sqrt Ωvol / (D * M.maxRowEuclideanNorm)
        by rw [gaplessExactPrefactor_def]; congr 1; ring]
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · simp [← hD0]
  · have hM_pos : 0 < M.maxRowEuclideanNorm :=
      hre.trans_le (maxRowEuclideanNorm_realPartMatrix_le M)
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    calc Real.sqrt Ωvol / (D * (realPartMatrix M).maxRowEuclideanNorm)
        = (Real.sqrt 2 * Real.sqrt Ωvol) /
            (D * (Real.sqrt 2 * (realPartMatrix M).maxRowEuclideanNorm)) := by
            rw [mul_left_comm D (Real.sqrt 2), mul_div_mul_left _ _ hsqrt2_ne]
      _ ≤ (Real.sqrt 2 * Real.sqrt Ωvol) / (D * M.maxRowEuclideanNorm) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hD_pos hM_pos)
            (mul_le_mul_of_nonneg_left (maxRowEuclideanNorm_le_sqrt_two_mul_realPartMatrix him_le)
              hD_pos.le)
      _ = Real.sqrt 2 * (Real.sqrt Ωvol / (D * M.maxRowEuclideanNorm)) := mul_div_assoc _ _ _

/-- Two-sided `√2` comparison between `gaplessExactPrefactor` and `grtPrefactor`. -/
theorem grtPrefactor_sqrt_two_bounds (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (Z : Matrix (Fin Ng) (Fin Nb) ℂ) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) {f : Fin Nocc → ℝ}
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) {n : Fin Nocc} (hf : 0 ≤ f n)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (him_le : (imagPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm ≤
      (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm) :
    gaplessExactPrefactor Ωvol W Z Φ f K v n ≤ grtPrefactor Ωvol W Z Φ f K v n ∧
      grtPrefactor Ωvol W Z Φ f K v n ≤
        Real.sqrt 2 * gaplessExactPrefactor Ωvol W Z Φ f K v n :=
  ⟨gaplessExactPrefactor_le_grtPrefactor Ωvol W Z Φ K v hf hre,
    grtPrefactor_le_sqrt_two_mul_gaplessExactPrefactor Ωvol W Z Φ K v hf hre him_le⟩

/-- When `1 ≤ ε_next - εn`, unoccupied-subspace Sternheimer residual control `≤ τcg` implies direct
`ℓ²` solution error control `‖A_n⁺ b - x_tilde‖ ≤ τcg`. -/
theorem norm_sternheimer_error_le_of_one_le_gap (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    {Φ_perp : Matrix (Fin Nb) (Fin Nunocc) ℂ} (hΦ_perp : Φ_perp.IsUnitaryCols)
    (hpart : occupiedProj Φ + occupiedProj Φ_perp = 1) {Hρ : Matrix (Fin Nb) (Fin Nb) ℂ}
    {ε_unocc : Fin Nunocc → ℝ}
    (hH_perp : Hρ * Φ_perp = Φ_perp * Matrix.diagonal (fun j ↦ (ε_unocc j : ℂ)))
    {εn ε_next τcg : ℝ} (hgap : 1 ≤ ε_next - εn) (hle : ∀ j : Fin Nunocc, ε_next ≤ ε_unocc j)
    {b x_tilde : EuclideanSpace ℂ (Fin Nb)}
    (hx : (unoccupiedProj Φ).toEuclideanLin x_tilde = x_tilde)
    (hres : ‖b - (sternheimerMatrix Φ Hρ εn).toEuclideanLin x_tilde‖ ≤ τcg) :
    ‖(sternheimerMatrix Φ Hρ εn).pinv.toEuclideanLin b - x_tilde‖ ≤ τcg :=
  (norm_sternheimer_error_le Φ hΦ_perp hpart hH_perp (by linarith) hle hx hres).trans
    ((div_le_div_of_nonneg_left ((norm_nonneg _).trans hres) zero_lt_one hgap).trans_eq (div_one _))

private lemma maxColEuclideanNorm_mul_le_opNorm {m p n : Type*} [Fintype m] [Fintype p]
    [DecidableEq p] [Fintype n] (A : Matrix m p ℂ) (B : Matrix p n ℂ) :
    (A * B).maxColEuclideanNorm ≤ ‖A‖ * B.maxColEuclideanNorm := by
  rw [Matrix.maxColEuclideanNorm_le_iff _ (mul_nonneg (norm_nonneg A) B.maxColEuclideanNorm_nonneg)]
  intro j; let bj : EuclideanSpace ℂ p := WithLp.toLp 2 fun k ↦ B k j
  have hcol : Real.sqrt (∑ i : m, ‖(A * B) i j‖ ^ 2) = ‖A.toEuclideanLin bj‖ := by
    rw [EuclideanSpace.norm_eq]; rfl
  have hbj : ‖bj‖ ≤ B.maxColEuclideanNorm := by
    rw [EuclideanSpace.norm_eq]; exact B.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm j
  exact hcol.trans_le ((A.l2_opNorm_mulVec bj).trans
    (mul_le_mul_of_nonneg_left hbj (norm_nonneg A)))

/-- Direct gap-free inexact dielectric adjoint error bound under preconditioned or Schur-complement
Sternheimer `ℓ²` error control `‖A_n⁺ b_n - δφQ_approx n‖ ≤ τcg n` when `K v ≠ 0`. -/
theorem norm_dielectricAdjoint_sub_inexact_le_of_direct_error [NeZero Nocc] {Ωvol : ℝ}
    (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols) (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) {f fDeriv ε_occ τcg : Fin Nocc → ℝ}
    (hf : ∀ n : Fin Nocc, 0 ≤ f n) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) {δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (herr : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K v n) - δφQ_approx n‖ ≤ τcg n) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ ≤
      2 * ‖K.toEuclideanLin v‖ * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
        (Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)) / Real.sqrt Ωvol) *
        Finset.univ.sup' Finset.univ_nonempty (fun n ↦ f n * τcg n) := by
  rw [norm_dielectricAdjoint_sub_inexact_eq]
  by_cases hKv : K.toEuclideanLin v = 0
  · simp [hKv]
  · let Finv := planeWaveInverse Ωvol W Z
    let z : Fin Nocc → EuclideanSpace ℂ (Fin Nb) := fun n ↦
      (sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
        (rescaledSternheimerRHS Ωvol W Z Φ K v n) - δφQ_approx n
    let Y : Matrix (Fin Nb) (Fin Nocc) ℂ := Matrix.of fun i n ↦ (f n : ℂ) * (z n).ofLp i
    let H : Matrix (Fin Ng) (Fin Nocc) ℂ := ((Finv * Φ).map star) ⊙ (Finv * Y)
    let onesR : EuclideanSpace ℝ (Fin Nocc) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let onesC : EuclideanSpace ℂ (Fin Nocc) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun n ↦ f n * τcg n)
    have hS_nn : 0 ≤ S := (mul_nonneg (hf 0) ((norm_nonneg _).trans (herr 0 hKv))).trans
      (Finset.le_sup' (fun n ↦ f n * τcg n) (Finset.mem_univ 0))
    have hre_le : ‖(realPartMatrix H).toEuclideanLin onesR‖ ≤ ‖H‖ * Real.sqrt Nocc := by
      have hle_c : ‖(realPartMatrix H).toEuclideanLin onesR‖ ≤ ‖H.toEuclideanLin onesC‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ ↦ ?_)
        have hr : ((realPartMatrix H).toEuclideanLin onesR).ofLp r =
            ((H.toEuclideanLin onesC).ofLp r).re := by
          simp [onesR, onesC, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Complex.re_sum]
        rw [hr, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      exact hle_c.trans ((H.l2_opNorm_mulVec onesC).trans_eq
        (by rw [show ‖onesC‖ = Real.sqrt Nocc by rw [EuclideanSpace.norm_eq]; simp [onesC]]))
    have hstar_row : ((Finv * Φ).map star).maxRowEuclideanNorm = (Finv * Φ).maxRowEuclideanNorm :=
      le_antisymm
        ((Matrix.maxRowEuclideanNorm_le_iff _ (Finv * Φ).maxRowEuclideanNorm_nonneg).mpr fun r ↦ by
          simpa using (Finv * Φ).sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm r)
        ((Matrix.maxRowEuclideanNorm_le_iff _
            ((Finv * Φ).map star).maxRowEuclideanNorm_nonneg).mpr fun r ↦ by
          simpa using ((Finv * Φ).map star).sqrt_sum_norm_sq_row_le_maxRowEuclideanNorm r)
    have hY_col : Y.maxColEuclideanNorm ≤ S := by
      rw [Matrix.maxColEuclideanNorm_le_iff _ hS_nn]; intro n
      have hsum : ∑ i : Fin Nb, ‖Y i n‖ ^ 2 = f n ^ 2 * ∑ i : Fin Nb, ‖(z n).ofLp i‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Y, Real.norm_of_nonneg (hf n), mul_pow]
      rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hf n), ← EuclideanSpace.norm_eq]
      exact (mul_le_mul_of_nonneg_left (herr n hKv) (hf n)).trans
        (Finset.le_sup' (fun m ↦ f m * τcg m) (Finset.mem_univ n))
    have hFinv_le : ‖Finv‖ ≤ Real.sqrt Ng / Real.sqrt Ωvol :=
      (l2_opNorm_planeWaveInverse_le hΩ.le hW hZ).trans_eq (Real.sqrt_div (Nat.cast_nonneg Ng) Ωvol)
    have hH_le : ‖H‖ ≤ (Finv * Φ).maxRowEuclideanNorm * ((Real.sqrt Ng / Real.sqrt Ωvol) * S) := by
      calc ‖H‖ ≤ ((Finv * Φ).map star).maxRowEuclideanNorm * (Finv * Y).maxColEuclideanNorm :=
            Matrix.l2_opNorm_hadamard_le_maxRowEuclideanNorm_mul_maxColEuclideanNorm _ _
        _ ≤ (Finv * Φ).maxRowEuclideanNorm * (‖Finv‖ * Y.maxColEuclideanNorm) := by
            rw [hstar_row]; exact mul_le_mul_of_nonneg_left
              (maxColEuclideanNorm_mul_le_opNorm Finv Y) (Finv * Φ).maxRowEuclideanNorm_nonneg
        _ ≤ (Finv * Φ).maxRowEuclideanNorm * ((Real.sqrt Ng / Real.sqrt Ωvol) * S) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hFinv_le hY_col Y.maxColEuclideanNorm_nonneg
              (by positivity)) (Finv * Φ).maxRowEuclideanNorm_nonneg
    rw [Real.sqrt_mul (Nat.cast_nonneg Ng)]
    calc 2 * ‖K.toEuclideanLin v‖ * ‖(realPartMatrix H).toEuclideanLin onesR‖
        ≤ 2 * ‖K.toEuclideanLin v‖ * (‖H‖ * Real.sqrt Nocc) :=
          mul_le_mul_of_nonneg_left hre_le (by positivity)
      _ ≤ 2 * ‖K.toEuclideanLin v‖ *
            ((Finv * Φ).maxRowEuclideanNorm * ((Real.sqrt Ng / Real.sqrt Ωvol) * S) *
              Real.sqrt Nocc) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_le (Real.sqrt_nonneg _))
            (by positivity)
      _ = 2 * ‖K.toEuclideanLin v‖ * (Finv * Φ).maxRowEuclideanNorm *
            (Real.sqrt Ng * Real.sqrt Nocc / Real.sqrt Ωvol) * S := by ring

private lemma norm_dielectricAdjoint_sub_inexact_le_of_factor [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    {f fDeriv ε_occ τcg : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    {α : ℝ} (hα : 0 ≤ α)
    (horb_le : (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm ≤
      α * (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) {δ : ℝ} (hδ : 0 ≤ δ)
    {δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (herr : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K v n) - δφQ_approx n‖ ≤ τcg n)
    (hτ : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      τcg n ≤ grtPrefactor Ωvol W Z Φ f K v n * δ) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ ≤ α * δ := by
  by_cases hKv : K.toEuclideanLin v = 0
  · rw [norm_dielectricAdjoint_sub_inexact_eq, hKv, norm_zero, mul_zero, zero_mul]; positivity
  · have hKv_ne : ‖K.toEuclideanLin v‖ ≠ 0 := (norm_pos_iff.mpr hKv).ne'
    have hsqrt_ne : Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos Ng)) (Nat.cast_pos.mpr (NeZero.pos Nocc)))).ne'
    have hΩ_ne : Real.sqrt Ωvol ≠ 0 := (Real.sqrt_pos.mpr hΩ).ne'
    let R_re := (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm
    let C_c := Real.sqrt Ωvol /
      (2 * ‖K.toEuclideanLin v‖ * R_re * Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)))
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun n ↦ f n * τcg n) ≤ C_c * δ := by
      rw [Finset.sup'_le_iff]; intro n _
      refine (mul_le_mul_of_nonneg_left (hτ n hKv) (hf n).le).trans_eq ?_
      dsimp only [C_c, R_re]; rw [grtPrefactor_def]
      have hfn : f n ≠ 0 := (hf n).ne'
      field_simp [hfn, hKv_ne, hre.ne', hsqrt_ne]
    calc ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
            inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖
        ≤ 2 * ‖K.toEuclideanLin v‖ * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
            (Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)) / Real.sqrt Ωvol) * (C_c * δ) :=
          (norm_dielectricAdjoint_sub_inexact_le_of_direct_error hΩ hW hZ Φ Hρ
            (fun n ↦ (hf n).le) K v herr).trans (mul_le_mul_of_nonneg_left hsup (by
              have := (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm_nonneg; positivity))
      _ ≤ 2 * ‖K.toEuclideanLin v‖ * (α * R_re) *
            (Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)) / Real.sqrt Ωvol) * (C_c * δ) := by
          have hc : 0 ≤ C_c * δ := by dsimp [C_c, R_re]; positivity
          gcongr
      _ = α * δ := by dsimp only [C_c, R_re]; field_simp [hKv_ne, hre.ne', hsqrt_ne, hΩ_ne]

/-- Under direct Sternheimer error control and comparable real/imaginary orbital parts, setting
`τcg n ≤ grtPrefactor ... n * δ` (`0 ≤ δ`) bounds the dielectric matvec error by `√2 * δ`. -/
theorem norm_dielectricAdjoint_sub_inexact_le_of_grtPrefactor [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    {f fDeriv ε_occ τcg : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (him_le : (imagPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm ≤
      (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) {δ : ℝ} (hδ : 0 ≤ δ)
    {δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (herr : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K v n) - δφQ_approx n‖ ≤ τcg n)
    (hτ : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      τcg n ≤ grtPrefactor Ωvol W Z Φ f K v n * δ) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ ≤
      Real.sqrt 2 * δ :=
  norm_dielectricAdjoint_sub_inexact_le_of_factor hΩ hW hZ Hρ hf hre (Real.sqrt_nonneg 2)
    (maxRowEuclideanNorm_le_sqrt_two_mul_realPartMatrix him_le) K v hδ herr hτ

/-- When `imagPartMatrix (F⁻¹ Φ) = 0`, setting `τcg n ≤ grtPrefactor ... n * δ` (`0 ≤ δ`) under
direct Sternheimer error control bounds the dielectric matvec error by `δ`. -/
theorem norm_dielectricAdjoint_sub_inexact_le_of_grtPrefactor_real [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) {f fDeriv ε_occ τcg : Fin Nocc → ℝ}
    (hf : ∀ n : Fin Nocc, 0 < f n) (him : imagPartMatrix (planeWaveInverse Ωvol W Z * Φ) = 0)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) {δ : ℝ} (hδ : 0 ≤ δ)
    {δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (herr : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K v n) - δφQ_approx n‖ ≤ τcg n)
    (hτ : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      τcg n ≤ grtPrefactor Ωvol W Z Φ f K v n * δ) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ ≤ δ := by
  have heq := maxRowEuclideanNorm_realPartMatrix_eq_of_imagPart_eq_zero him
  have hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm := by
    rw [heq]; exact maxRowEuclideanNorm_planeWaveInverse_mul_pos hΩ (NeZero.pos Nocc) hW hZ hΦ
  simpa only [one_mul] using norm_dielectricAdjoint_sub_inexact_le_of_factor hΩ hW hZ Hρ hf hre
    zero_le_one (by rw [one_mul, heq]) K v hδ herr hτ

/-- Choosing inner tolerances via `grtTolerance` under direct Sternheimer error control and
comparable real/imaginary orbital parts bounds the dielectric matvec error by
`√2 * adaptiveGMRESFactor m σ τ r_prev`. -/
theorem norm_dielectricAdjoint_sub_inexact_le_of_grtTolerance [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    {f fDeriv ε_occ τcg : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (him_le : (imagPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm ≤
      (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) (v : EuclideanSpace ℝ (Fin Ng)) (m : ℕ) {σ τ r_prev : ℝ}
    (hσ : 0 ≤ σ) (hτ_nn : 0 ≤ τ) (hr_nn : 0 ≤ r_prev)
    {δφQ_approx : Fin Nocc → EuclideanSpace ℂ (Fin Nb)}
    (herr : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K v n) - δφQ_approx n‖ ≤ τcg n)
    (hτ : ∀ n : Fin Nocc, K.toEuclideanLin v ≠ 0 →
      τcg n ≤ grtTolerance Ωvol W Z Φ f K v n m σ τ r_prev) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).toEuclideanLin v -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ_approx v‖ ≤
      Real.sqrt 2 * adaptiveGMRESFactor m σ τ r_prev :=
  norm_dielectricAdjoint_sub_inexact_le_of_grtPrefactor hΩ hW hZ Hρ hf hre him_le K v
    (adaptiveGMRESFactor_nonneg hσ hτ_nn hr_nn) herr
    (fun n hKv ↦ by rw [← grtTolerance_def]; exact hτ n hKv)

private lemma norm_dyson_residual_le_of_factor {m : ℕ} [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    {α : ℝ} (hα : 1 ≤ α)
    (horb_le : (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm ≤
      α * (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ}
    {H : Matrix (Fin (m + 1)) (Fin m) ℝ} (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg)
    (hσ : 0 < H.minSingularValue) {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β τ : ℝ} (hτ : 0 ≤ τ)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)} {τcg₀ : Fin Nocc → ℝ}
    (hres₀ : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (herr₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K x₀ n) - δφQ₀ n‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ n ≤ grtPrefactor Ωvol W Z Φ f K x₀ n * (τ / 3))
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)} {τcg : Fin m → Fin Nocc → ℝ}
    (harn : ∀ j : Fin m,
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc)).ofLp = V *ᵥ fun r ↦ H r j)
    (herr : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n) -
        δφQ j n‖ ≤ τcg j n)
    (hτ_step : ∀ (j : Fin m) (n : Fin Nocc),
      Matrix.gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      τcg j n ≤ grtTolerance Ωvol W Z Φ f K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n m
        H.minSingularValue τ
        ‖Matrix.gmresEstResidual
          (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)
    (hend : ‖Matrix.gmresEstResidual H β‖ ≤ τ / 3) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual δρ₀
        (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤ α * τ := by
  let E_mat := dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K
  let e₀ := inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ -
    E_mat.toEuclideanLin x₀
  let F : Matrix (Fin Ng) (Fin m) ℝ := Matrix.of fun r j ↦
    (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
      (WithLp.toLp 2 fun i ↦ V i j.castSucc)).ofLp r - (E_mat *ᵥ fun i ↦ V i j.castSucc) r
  have hinex : E_mat.IsInexactSquareArnoldi F V H :=
    Matrix.IsInexactSquareArnoldi.of_inexactMatvec hV hH harn
  have hres₀' : (δρ₀ - E_mat.toEuclideanLin x₀) - e₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1) := by
    dsimp only [e₀]; rw [sub_sub_sub_cancel_right]; exact hres₀
  have he₀_le : ‖e₀‖ ≤ (α * τ) / 3 := by
    rw [norm_sub_rev]
    exact (norm_dielectricAdjoint_sub_inexact_le_of_factor hΩ hW hZ Hρ hf hre
      (zero_le_one.trans hα) horb_le K x₀ (by positivity) herr₀ hτ₀).trans_eq
      (mul_div_assoc α τ 3).symm
  have hend' : ‖Matrix.gmresEstResidual H β‖ ≤ (α * τ) / 3 :=
    hend.trans (by have := mul_le_mul_of_nonneg_right hα hτ; linarith)
  refine hinex.norm_linearResidual_le_of_equalSplit hσ hres₀' he₀_le (fun j hj ↦ ?_) hend'
  let v_j : EuclideanSpace ℝ (Fin Ng) := WithLp.toLp 2 fun i ↦ V i j.castSucc
  have hcol_eq : ‖WithLp.toLp 2 (fun r ↦ F r j)‖ =
      ‖E_mat.toEuclideanLin v_j -
        inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j) v_j‖ := by
    rw [← norm_neg]; congr 1; apply WithLp.ofLp_injective 2; ext r
    simp [F, v_j, Matrix.toLpLin_apply]
  rw [hcol_eq]
  refine (norm_dielectricAdjoint_sub_inexact_le_of_factor hΩ hW hZ Hρ hf hre
    (zero_le_one.trans hα) horb_le K v_j
    (adaptiveGMRESFactor_nonneg (m := m) hσ.le hτ (norm_nonneg _)) (herr j)
    (fun n hKv ↦ by rw [← grtTolerance_def]; exact hτ_step j n hj hKv)).trans_eq ?_
  rw [adaptiveGMRESFactor_def]; ring

/-- Outer inexact GMRES true-residual bound `≤ √2 * τ` for the Dyson equation under `grtTolerance`,
direct Sternheimer `ℓ²` error control, and comparable real and imaginary orbital row norms. -/
theorem norm_dyson_residual_le_sqrt_two_of_grt {m : ℕ} [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ)
    {f fDeriv ε_occ : Fin Nocc → ℝ} (hf : ∀ n : Fin Nocc, 0 < f n)
    (hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (him_le : (imagPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm ≤
      (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ}
    {H : Matrix (Fin (m + 1)) (Fin m) ℝ} (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg)
    (hσ : 0 < H.minSingularValue) {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β τ : ℝ} (hτ : 0 ≤ τ)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)} {τcg₀ : Fin Nocc → ℝ}
    (hres₀ : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (herr₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K x₀ n) - δφQ₀ n‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ n ≤ grtPrefactor Ωvol W Z Φ f K x₀ n * (τ / 3))
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)} {τcg : Fin m → Fin Nocc → ℝ}
    (harn : ∀ j : Fin m,
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc)).ofLp = V *ᵥ fun r ↦ H r j)
    (herr : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n) -
        δφQ j n‖ ≤ τcg j n)
    (hτ_step : ∀ (j : Fin m) (n : Fin Nocc),
      Matrix.gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      τcg j n ≤ grtTolerance Ωvol W Z Φ f K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n m
        H.minSingularValue τ
        ‖Matrix.gmresEstResidual
          (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)
    (hend : ‖Matrix.gmresEstResidual H β‖ ≤ τ / 3) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual δρ₀
        (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤ Real.sqrt 2 * τ :=
  norm_dyson_residual_le_of_factor hΩ hW hZ Hρ hf hre
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two)
    (maxRowEuclideanNorm_le_sqrt_two_mul_realPartMatrix him_le)
    K hV hH hσ hτ hres₀ herr₀ hτ₀ harn herr hτ_step hend

/-- When `imagPartMatrix (F⁻¹ Φ) = 0`, outer inexact GMRES with `grtTolerance` and direct
Sternheimer `ℓ²` error control achieves the exact target Dyson residual bound `≤ τ`. -/
theorem norm_dyson_residual_le_of_grt_real {m : ℕ} [NeZero Ng] [NeZero Nocc]
    {Ωvol : ℝ} (hΩ : 0 < Ωvol) {W : Matrix (Fin Ng) (Fin Ng) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ) {Z : Matrix (Fin Ng) (Fin Nb) ℂ}
    (hZ : Z.IsUnitaryCols) {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols)
    (Hρ : Matrix (Fin Nb) (Fin Nb) ℂ) {f fDeriv ε_occ : Fin Nocc → ℝ}
    (hf : ∀ n : Fin Nocc, 0 < f n) (him : imagPartMatrix (planeWaveInverse Ωvol W Z * Φ) = 0)
    (K : Matrix (Fin Ng) (Fin Ng) ℝ) {V : Matrix (Fin Ng) (Fin (m + 1)) ℝ}
    {H : Matrix (Fin (m + 1)) (Fin m) ℝ} (hV : V.IsUnitaryCols) (hH : H.IsRectUpperHessenberg)
    (hσ : 0 < H.minSingularValue) {δρ₀ x₀ : EuclideanSpace ℝ (Fin Ng)} {β τ : ℝ} (hτ : 0 ≤ τ)
    {δφQ₀ : Fin Nocc → EuclideanSpace ℂ (Fin Nb)} {τcg₀ : Fin Nocc → ℝ}
    (hres₀ : δρ₀ - inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K δφQ₀ x₀ =
      β • V.toEuclideanLin (EuclideanSpace.single 0 1))
    (herr₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K x₀ n) - δφQ₀ n‖ ≤ τcg₀ n)
    (hτ₀ : ∀ n : Fin Nocc, K.toEuclideanLin x₀ ≠ 0 →
      τcg₀ n ≤ grtPrefactor Ωvol W Z Φ f K x₀ n * (τ / 3))
    {δφQ : Fin m → Fin Nocc → EuclideanSpace ℂ (Fin Nb)} {τcg : Fin m → Fin Nocc → ℝ}
    (harn : ∀ j : Fin m,
      (inexactDielectricAdjointApply Ωvol W Z Φ f fDeriv ε_occ K (δφQ j)
        (WithLp.toLp 2 fun r ↦ V r j.castSucc)).ofLp = V *ᵥ fun r ↦ H r j)
    (herr : ∀ (j : Fin m) (n : Fin Nocc),
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      ‖(sternheimerMatrix Φ Hρ (ε_occ n)).pinv.toEuclideanLin
          (rescaledSternheimerRHS Ωvol W Z Φ K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n) -
        δφQ j n‖ ≤ τcg j n)
    (hτ_step : ∀ (j : Fin m) (n : Fin Nocc),
      Matrix.gmresEstResidual
        (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β ≠ 0 →
      K.toEuclideanLin (WithLp.toLp 2 fun r ↦ V r j.castSucc) ≠ 0 →
      τcg j n ≤ grtTolerance Ωvol W Z Φ f K (WithLp.toLp 2 fun r ↦ V r j.castSucc) n m
        H.minSingularValue τ
        ‖Matrix.gmresEstResidual
          (H.submatrix (Fin.castLE (Nat.succ_le_succ j.isLt.le)) (Fin.castLE j.isLt.le)) β‖)
    (hend : ‖Matrix.gmresEstResidual H β‖ ≤ τ / 3) :
    ‖(dielectricAdjointMatrix Ωvol W Z Φ Hρ f fDeriv ε_occ K).linearResidual δρ₀
        (Matrix.fgmresUpdate x₀ V.firstCols H β)‖ ≤ τ := by
  have heq := maxRowEuclideanNorm_realPartMatrix_eq_of_imagPart_eq_zero him
  have hre : 0 < (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm := by
    rw [heq]; exact maxRowEuclideanNorm_planeWaveInverse_mul_pos hΩ (NeZero.pos Nocc) hW hZ hΦ
  simpa only [one_mul] using norm_dyson_residual_le_of_factor hΩ hW hZ Hρ hf hre le_rfl
    (by rw [one_mul, heq]) K hV hH hσ hτ hres₀ herr₀ hτ₀ harn herr hτ_step hend

/-- Whenever `‖K v‖ = 1` and `(realPartMatrix (F⁻¹ Φ)).maxRowEuclideanNorm = √(Nocc / Ωvol)`,
`grtPrefactor` coincides identically with `balPrefactor`. -/
theorem grtPrefactor_eq_balPrefactor (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ)
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (f : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) (hKv : ‖K.toEuclideanLin v‖ = 1)
    (horb : (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm =
      Real.sqrt ((Nocc : ℝ) / Ωvol)) :
    grtPrefactor Ωvol W Z Φ f K v n = balPrefactor Ωvol Ng Nocc f n := by
  rw [grtPrefactor_def, balPrefactor_def, hKv, horb, one_mul,
    Real.sqrt_div (Nat.cast_nonneg Nocc) Ωvol, one_div_div]

/-- Two-sided bounds comparing `gaplessExactPrefactor` to `balPrefactor` at `‖K v‖ = 1`:
`√(Nocc / Ng) * balPrefactor ≤ gaplessExactPrefactor ≤ balPrefactor`. -/
theorem gaplessExactPrefactor_balPrefactor_bounds {Ωvol : ℝ} (hΩ : 0 < Ωvol)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols) {f : Fin Nocc → ℝ}
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {v : EuclideanSpace ℝ (Fin Ng)} {n : Fin Nocc}
    (hf : 0 ≤ f n) (hKv : ‖K.toEuclideanLin v‖ = 1) :
    Real.sqrt ((Nocc : ℝ) / (Ng : ℝ)) * balPrefactor Ωvol Ng Nocc f n ≤
        gaplessExactPrefactor Ωvol W Z Φ f K v n ∧
      gaplessExactPrefactor Ωvol W Z Φ f K v n ≤ balPrefactor Ωvol Ng Nocc f n := by
  have hNocc_pos : 0 < Nocc := Fin.pos n
  have hNg_pos : 0 < Ng := lt_of_lt_of_le hNocc_pos
    (by simpa using ((isUnitaryCols_conjTranspose_mul hW hZ).mul hΦ).card_le)
  have hNocc_r : 0 < (Nocc : ℝ) := Nat.cast_pos.mpr hNocc_pos
  have hNg_r : 0 < (Ng : ℝ) := Nat.cast_pos.mpr hNg_pos
  obtain ⟨hlow, hhigh⟩ := maxRowEuclideanNorm_planeWaveInverse_mul_bounds hΩ hW hZ hΦ
  let R := (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm
  have hR_pos : 0 < R := (Real.sqrt_pos.mpr (div_pos hNocc_r hΩ)).trans_le hlow
  rcases hf.eq_or_lt with hfn0 | hfn_pos
  · rw [gaplessExactPrefactor_def, balPrefactor_def, ← hfn0]; simp
  · let G : ℝ := 2 * f n * Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))
    have hG_pos : 0 < G := by dsimp [G]; positivity
    have hΩ_ne : Real.sqrt Ωvol ≠ 0 := (Real.sqrt_pos.mpr hΩ).ne'
    have hN_ne : Real.sqrt (Nocc : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNocc_r).ne'
    have hNg_ne : Real.sqrt (Ng : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNg_r).ne'
    have hexact : gaplessExactPrefactor Ωvol W Z Φ f K v n = Real.sqrt Ωvol / (R * G) := by
      rw [gaplessExactPrefactor_def, hKv]; congr 1; dsimp [R, G]; ring
    have hbal_hi : balPrefactor Ωvol Ng Nocc f n =
        Real.sqrt Ωvol / (Real.sqrt ((Nocc : ℝ) / Ωvol) * G) := by
      dsimp only [G]; rw [balPrefactor_def, Real.sqrt_div (Nat.cast_nonneg Nocc) Ωvol]
      field_simp [hΩ_ne, hN_ne, hfn_pos.ne']
    have hbal_lo : Real.sqrt ((Nocc : ℝ) / (Ng : ℝ)) * balPrefactor Ωvol Ng Nocc f n =
        Real.sqrt Ωvol / (Real.sqrt ((Ng : ℝ) / Ωvol) * G) := by
      dsimp only [G]; rw [balPrefactor_def, Real.sqrt_div (Nat.cast_nonneg Nocc) (Ng : ℝ),
        Real.sqrt_div (Nat.cast_nonneg Ng) Ωvol]
      field_simp [hΩ_ne, hN_ne, hNg_ne, hfn_pos.ne']
    rw [hexact, hbal_lo, hbal_hi]
    exact ⟨div_le_div_of_nonneg_left (Real.sqrt_nonneg Ωvol) (mul_pos hR_pos hG_pos)
        (mul_le_mul_of_nonneg_right hhigh hG_pos.le),
      div_le_div_of_nonneg_left (Real.sqrt_nonneg Ωvol)
        (mul_pos (Real.sqrt_pos.mpr (div_pos hNocc_r hΩ)) hG_pos)
        (mul_le_mul_of_nonneg_right hlow hG_pos.le)⟩

/-- Whenever `1 ≤ ‖K v‖`, `gaplessExactPrefactor` never exceeds `balPrefactor`. -/
theorem gaplessExactPrefactor_le_balPrefactor_of_one_le_norm {Ωvol : ℝ} (hΩ : 0 < Ωvol)
    {W : Matrix (Fin Ng) (Fin Ng) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin Ng) ℂ)
    {Z : Matrix (Fin Ng) (Fin Nb) ℂ} (hZ : Z.IsUnitaryCols)
    {Φ : Matrix (Fin Nb) (Fin Nocc) ℂ} (hΦ : Φ.IsUnitaryCols) {f : Fin Nocc → ℝ}
    {K : Matrix (Fin Ng) (Fin Ng) ℝ} {v : EuclideanSpace ℝ (Fin Ng)} {n : Fin Nocc}
    (hf : 0 ≤ f n) (hKv : 1 ≤ ‖K.toEuclideanLin v‖) :
    gaplessExactPrefactor Ωvol W Z Φ f K v n ≤ balPrefactor Ωvol Ng Nocc f n := by
  let e₀ : EuclideanSpace ℝ (Fin Ng) := WithLp.toLp 2 fun i ↦
    if i = ⟨0, lt_of_lt_of_le (Fin.pos n)
      (by simpa using ((isUnitaryCols_conjTranspose_mul hW hZ).mul hΦ).card_le)⟩ then 1 else 0
  have he₀ : ‖(1 : Matrix (Fin Ng) (Fin Ng) ℝ).toEuclideanLin e₀‖ = 1 := by
    have hsq : ‖(1 : Matrix (Fin Ng) (Fin Ng) ℝ).toEuclideanLin e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [e₀]
    nlinarith [norm_nonneg ((1 : Matrix (Fin Ng) (Fin Ng) ℝ).toEuclideanLin e₀)]
  refine le_trans ?_ (gaplessExactPrefactor_balPrefactor_bounds hΩ hW hZ hΦ hf he₀).2
  rw [gaplessExactPrefactor_def, gaplessExactPrefactor_def, he₀]
  let D := 2 * f n * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
    Real.sqrt ((Ng : ℝ) * (Nocc : ℝ))
  have hD_nn : 0 ≤ D := by
    have := (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm_nonneg; dsimp [D]; positivity
  rw [show 2 * f n * ‖K.toEuclideanLin v‖ * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
        Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)) = ‖K.toEuclideanLin v‖ * D by dsimp [D]; ring,
      show 2 * f n * 1 * (planeWaveInverse Ωvol W Z * Φ).maxRowEuclideanNorm *
        Real.sqrt ((Ng : ℝ) * (Nocc : ℝ)) = 1 * D by dsimp [D]; ring]
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · rw [← hD0, mul_zero, mul_zero, div_zero]
  · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg Ωvol) (by positivity)
      (mul_le_mul_of_nonneg_right hKv hD_pos.le)

end Approximations

/-! ### 3. Supercell System-Size Scaling Analysis -/

/-- Supercell replication invariance of both the lower and upper real-space orbital `(2, ∞)`
row-norm bounds on `(planeWaveInverse (ℓ * Ωvol) W_ℓ Z_ℓ * Φ_ℓ).maxRowEuclideanNorm` under `ℓ`-fold
supercell scaling `(Ωvol, Nocc, Ng) ↦ (ℓ * Ωvol, ℓ * Nocc, ℓ * Ng)` (`ℓ ≠ 0`). -/
theorem orbital_bound_supercell_invariant {ℓ Ng Nb Nocc : ℕ} [NeZero ℓ] {Ωvol : ℝ}
    (hΩ : 0 < Ωvol) {W_ℓ : Matrix (Fin (ℓ * Ng)) (Fin (ℓ * Ng)) ℂ}
    (hW_ℓ : W_ℓ ∈ Matrix.unitaryGroup (Fin (ℓ * Ng)) ℂ)
    {Z_ℓ : Matrix (Fin (ℓ * Ng)) (Fin Nb) ℂ} (hZ_ℓ : Z_ℓ.IsUnitaryCols)
    {Φ_ℓ : Matrix (Fin Nb) (Fin (ℓ * Nocc)) ℂ} (hΦ_ℓ : Φ_ℓ.IsUnitaryCols) :
    Real.sqrt ((Nocc : ℝ) / Ωvol) ≤
        (planeWaveInverse ((ℓ : ℝ) * Ωvol) W_ℓ Z_ℓ * Φ_ℓ).maxRowEuclideanNorm ∧
      (planeWaveInverse ((ℓ : ℝ) * Ωvol) W_ℓ Z_ℓ * Φ_ℓ).maxRowEuclideanNorm ≤
        Real.sqrt ((Ng : ℝ) / Ωvol) := by
  have hℓ_pos : 0 < (ℓ : ℝ) := Nat.cast_pos.mpr (NeZero.pos ℓ)
  obtain ⟨hlo, hhi⟩ :=
    maxRowEuclideanNorm_planeWaveInverse_mul_bounds (mul_pos hℓ_pos hΩ) hW_ℓ hZ_ℓ hΦ_ℓ
  rw [Nat.cast_mul, mul_div_mul_left _ _ hℓ_pos.ne'] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Continuous-parameter form `(√Ω / √Nocc) * (√Ω / (2 * f_n * √(Ng * Nocc)))` of the balanced
strategy prefactor for supercell scaling analysis. -/
noncomputable def balScalePrefactor (Ω Ng Nocc f_n : ℝ) : ℝ :=
  (Real.sqrt Ω / Real.sqrt Nocc) * (Real.sqrt Ω / (2 * f_n * Real.sqrt (Ng * Nocc)))
theorem balScalePrefactor_def (Ω Ng Nocc f_n : ℝ) :
    balScalePrefactor Ω Ng Nocc f_n =
      (Real.sqrt Ω / Real.sqrt Nocc) * (Real.sqrt Ω / (2 * f_n * Real.sqrt (Ng * Nocc))) := by rfl

/-- On natural-number grid and occupation counts, `balScalePrefactor` agrees with `balPrefactor`. -/
theorem balScalePrefactor_natCast (Ωvol : ℝ) (Ng Nocc : ℕ) (f : Fin Nocc → ℝ) (n : Fin Nocc) :
    balScalePrefactor Ωvol Ng Nocc (f n) = balPrefactor Ωvol Ng Nocc f n := by rfl

/-- Continuous-parameter form `(Δε / (kv_norm * orb_norm)) * (√Ω / (2 * f_n * √(Ng * Nocc)))` of
the theoretical Dyson inner-tolerance prefactor for supercell scaling analysis. -/
noncomputable def exactScalePrefactor (Δε kv_norm orb_norm Ω Ng Nocc f_n : ℝ) : ℝ :=
  (Δε / (kv_norm * orb_norm)) * (Real.sqrt Ω / (2 * f_n * Real.sqrt (Ng * Nocc)))
theorem exactScalePrefactor_def (Δε kv_norm orb_norm Ω Ng Nocc f_n : ℝ) :
    exactScalePrefactor Δε kv_norm orb_norm Ω Ng Nocc f_n =
      (Δε / (kv_norm * orb_norm)) * (Real.sqrt Ω / (2 * f_n * Real.sqrt (Ng * Nocc))) := by rfl

/-- Continuous-parameter form `(1 / (kv_norm * re_orb_norm)) * (√Ω / (2 * f_n * √(Ng * Nocc)))` of
the `grt` prefactor for supercell scaling analysis. -/
noncomputable def grtScalePrefactor (kv_norm re_orb_norm Ω Ng Nocc f_n : ℝ) : ℝ :=
  (1 / (kv_norm * re_orb_norm)) * (Real.sqrt Ω / (2 * f_n * Real.sqrt (Ng * Nocc)))
theorem grtScalePrefactor_def (kv_norm re_orb_norm Ω Ng Nocc f_n : ℝ) :
    grtScalePrefactor kv_norm re_orb_norm Ω Ng Nocc f_n =
      (1 / (kv_norm * re_orb_norm)) * (Real.sqrt Ω / (2 * f_n * Real.sqrt (Ng * Nocc))) := by rfl
@[simp, grind =] theorem grtScalePrefactor_eq_exactScalePrefactor
    (kv_norm re_orb_norm Ω Ng Nocc f_n : ℝ) :
    grtScalePrefactor kv_norm re_orb_norm Ω Ng Nocc f_n =
      exactScalePrefactor 1 kv_norm re_orb_norm Ω Ng Nocc f_n := by rfl

/-- Instantiating `grtScalePrefactor` on discretized plane-wave matrices recovers `grtPrefactor`. -/
theorem grtScalePrefactor_eq_grtPrefactor {Ng Nb Nocc : ℕ} (Ωvol : ℝ)
    (W : Matrix (Fin Ng) (Fin Ng) ℂ) (Z : Matrix (Fin Ng) (Fin Nb) ℂ)
    (Φ : Matrix (Fin Nb) (Fin Nocc) ℂ) (f : Fin Nocc → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (n : Fin Nocc) :
    grtScalePrefactor ‖K.toEuclideanLin v‖
        (realPartMatrix (planeWaveInverse Ωvol W Z * Φ)).maxRowEuclideanNorm Ωvol Ng Nocc (f n) =
      grtPrefactor Ωvol W Z Φ f K v n := by rfl

private lemma sqrt_supercell_factor {ℓ Ω₀ Ng₀ Nocc₀ f_n : ℝ} (hℓ : 0 < ℓ) :
    Real.sqrt (ℓ * Ω₀) / (2 * f_n * Real.sqrt ((ℓ * Ng₀) * (ℓ * Nocc₀))) =
      (Real.sqrt Ω₀ / (2 * f_n * Real.sqrt (Ng₀ * Nocc₀))) / Real.sqrt ℓ := by
  have hℓ_sqrt_ne : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ).ne'
  rw [Real.sqrt_mul hℓ.le Ω₀, show (ℓ * Ng₀) * (ℓ * Nocc₀) = (ℓ * ℓ) * (Ng₀ * Nocc₀) by ring,
    Real.sqrt_mul (mul_nonneg hℓ.le hℓ.le), Real.sqrt_mul_self hℓ.le]
  calc (Real.sqrt ℓ * Real.sqrt Ω₀) / (2 * f_n * (ℓ * Real.sqrt (Ng₀ * Nocc₀)))
      = (Real.sqrt ℓ * Real.sqrt Ω₀) /
          (Real.sqrt ℓ * ((2 * f_n * Real.sqrt (Ng₀ * Nocc₀)) * Real.sqrt ℓ)) := by
          congr 1
          have hℓ_sq : ℓ = Real.sqrt ℓ * Real.sqrt ℓ := (Real.mul_self_sqrt hℓ.le).symm
          nth_rw 1 [hℓ_sq]
          ring
    _ = Real.sqrt Ω₀ / ((2 * f_n * Real.sqrt (Ng₀ * Nocc₀)) * Real.sqrt ℓ) :=
        mul_div_mul_left _ _ hℓ_sqrt_ne
    _ = (Real.sqrt Ω₀ / (2 * f_n * Real.sqrt (Ng₀ * Nocc₀))) / Real.sqrt ℓ := (div_div _ _ _).symm

/-- Exact `1 / √ℓ` supercell scaling law for `exactScalePrefactor` (`0 < ℓ`). -/
theorem exactScalePrefactor_supercell (Δε kv_norm orb_norm : ℝ) {ℓ Ω₀ Ng₀ Nocc₀ : ℝ}
    (f_n : ℝ) (hℓ : 0 < ℓ) :
    exactScalePrefactor Δε kv_norm orb_norm (ℓ * Ω₀) (ℓ * Ng₀) (ℓ * Nocc₀) f_n =
      exactScalePrefactor Δε kv_norm orb_norm Ω₀ Ng₀ Nocc₀ f_n / Real.sqrt ℓ := by
  rw [exactScalePrefactor_def, exactScalePrefactor_def, sqrt_supercell_factor hℓ, mul_div_assoc]

/-- Exact `1 / √ℓ` supercell scaling law for `grtScalePrefactor` (`0 < ℓ`). -/
theorem grtScalePrefactor_supercell (kv_norm re_orb_norm : ℝ) {ℓ Ω₀ Ng₀ Nocc₀ : ℝ}
    (f_n : ℝ) (hℓ : 0 < ℓ) :
    grtScalePrefactor kv_norm re_orb_norm (ℓ * Ω₀) (ℓ * Ng₀) (ℓ * Nocc₀) f_n =
      grtScalePrefactor kv_norm re_orb_norm Ω₀ Ng₀ Nocc₀ f_n / Real.sqrt ℓ :=
  exactScalePrefactor_supercell 1 kv_norm re_orb_norm f_n hℓ

/-- Exact `1 / √ℓ` supercell scaling law for `balScalePrefactor` (`0 < ℓ`). -/
theorem balScalePrefactor_supercell {ℓ Ω₀ Ng₀ Nocc₀ : ℝ} (f_n : ℝ) (hℓ : 0 < ℓ) :
    balScalePrefactor (ℓ * Ω₀) (ℓ * Ng₀) (ℓ * Nocc₀) f_n =
      balScalePrefactor Ω₀ Ng₀ Nocc₀ f_n / Real.sqrt ℓ := by
  have hℓ_sqrt_ne : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr hℓ).ne'
  rw [balScalePrefactor_def, balScalePrefactor_def, sqrt_supercell_factor hℓ,
    Real.sqrt_mul hℓ.le Ω₀, Real.sqrt_mul hℓ.le Nocc₀, mul_div_mul_left _ _ hℓ_sqrt_ne,
    mul_div_assoc]

/-- Integer `ℓ`-fold supercell specialization of the `1 / √ℓ` scaling law on `balPrefactor`. -/
theorem balPrefactor_supercell_nat {ℓ : ℕ} (hℓ : 0 < ℓ) (Ω₀ : ℝ) (Ng Nocc : ℕ)
    (f₀ : Fin Nocc → ℝ) (f_super : Fin (ℓ * Nocc) → ℝ) (n₀ : Fin Nocc) (n_super : Fin (ℓ * Nocc))
    (hf : f_super n_super = f₀ n₀) :
    balPrefactor ((ℓ : ℝ) * Ω₀) (ℓ * Ng) (ℓ * Nocc) f_super n_super =
      balPrefactor Ω₀ Ng Nocc f₀ n₀ / Real.sqrt (ℓ : ℝ) := by
  rw [← balScalePrefactor_natCast, ← balScalePrefactor_natCast, Nat.cast_mul, Nat.cast_mul, hf]
  exact balScalePrefactor_supercell (f₀ n₀) (Nat.cast_pos.mpr hℓ)

/-- Violation of `1 / √ℓ` supercell scaling by `agrPrefactor`: the ratio
`agrPrefactor / balScalePrefactor` grows proportionally to `√ℓ`. -/
theorem agrPrefactor_div_balScalePrefactor_supercell {ℓ Ω₀ Ng₀ Nocc₀ : ℝ} (f_n : ℝ) (hℓ : 0 < ℓ) :
    agrPrefactor / balScalePrefactor (ℓ * Ω₀) (ℓ * Ng₀) (ℓ * Nocc₀) f_n =
      Real.sqrt ℓ * (1 / balScalePrefactor Ω₀ Ng₀ Nocc₀ f_n) := by
  rw [agrPrefactor_def, balScalePrefactor_supercell f_n hℓ, div_div_eq_mul_div, one_mul,
    mul_one_div]

/-- Unbounded supercell divergence of `agrPrefactor / balScalePrefactor`: for any positive base
system and any threshold `B`, some integer replication `ℓ > 0` exceeds `B`. -/
theorem exists_supercell_lt_agrPrefactor_div_balScalePrefactor {Ω₀ Ng₀ Nocc₀ f_n : ℝ}
    (hΩ : 0 < Ω₀) (hNg : 0 < Ng₀) (hNocc : 0 < Nocc₀) (hf : 0 < f_n) (B : ℝ) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ B < agrPrefactor /
      balScalePrefactor ((ℓ : ℝ) * Ω₀) ((ℓ : ℝ) * Ng₀) ((ℓ : ℝ) * Nocc₀) f_n := by
  have hbal_pos : 0 < balScalePrefactor Ω₀ Ng₀ Nocc₀ f_n := by
    rw [balScalePrefactor_def]; positivity
  have hinv_pos : 0 < 1 / balScalePrefactor Ω₀ Ng₀ Nocc₀ f_n := one_div_pos.mpr hbal_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (B / (1 / balScalePrefactor Ω₀ Ng₀ Nocc₀ f_n)))
  have hk_pos : 0 < k := Nat.cast_pos.mp ((le_max_left _ _).trans_lt hk)
  refine ⟨k * k, Nat.mul_pos hk_pos hk_pos, ?_⟩
  rw [agrPrefactor_div_balScalePrefactor_supercell f_n
      (Nat.cast_pos.mpr (Nat.mul_pos hk_pos hk_pos)),
    Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg k)]
  exact (div_lt_iff₀ hinv_pos).mp ((le_max_right _ _).trans_lt hk)

/-! ### 4. Perfect-Crystal Brillouin-Zone Practical Strategies -/

section CrystalStrategies
variable {Ng Nmp : ℕ} {Nb Nocc : Fin Nmp → ℕ}

/-- Brillouin-zone `k`-point `grt` prefactor across `Nmp` symmetry-reduced `k`-points. -/
noncomputable def crystalGrtPrefactor (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (w_k : Fin Nmp → ℝ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (k : Fin Nmp) (n : Fin (Nocc k)) : ℝ :=
  (1 / (‖K.toEuclideanLin v‖ *
      (realPartMatrix (planeWaveInverse Ωvol W (Z_k k) * Φ_k k)).maxRowEuclideanNorm)) *
    (Real.sqrt Ωvol /
      (2 * f_k k n * w_k k * (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ))))
theorem crystalGrtPrefactor_def (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (w_k : Fin Nmp → ℝ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalGrtPrefactor Ωvol W w_k Z_k Φ_k f_k K v k n =
      (1 / (‖K.toEuclideanLin v‖ *
          (realPartMatrix (planeWaveInverse Ωvol W (Z_k k) * Φ_k k)).maxRowEuclideanNorm)) *
        (Real.sqrt Ωvol /
          (2 * f_k k n * w_k k * (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ)))) := by rfl

/-- Adaptive inner conjugate-gradient tolerance for the `k`-point `grt` crystal strategy. -/
noncomputable def crystalGrtTolerance (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (w_k : Fin Nmp → ℝ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (k : Fin Nmp) (n : Fin (Nocc k))
    (m : ℕ) (σ τ r_prev : ℝ) : ℝ :=
  crystalGrtPrefactor Ωvol W w_k Z_k Φ_k f_k K v k n * adaptiveGMRESFactor m σ τ r_prev
theorem crystalGrtTolerance_def (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (w_k : Fin Nmp → ℝ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (k : Fin Nmp) (n : Fin (Nocc k))
    (m : ℕ) (σ τ r_prev : ℝ) : crystalGrtTolerance Ωvol W w_k Z_k Φ_k f_k K v k n m σ τ r_prev =
      crystalGrtPrefactor Ωvol W w_k Z_k Φ_k f_k K v k n *
        adaptiveGMRESFactor m σ τ r_prev := by rfl

/-- Brillouin-zone `k`-point `bal` prefactor across `Nmp` symmetry-reduced `k`-points. -/
noncomputable def crystalBalPrefactor (Ωvol : ℝ) (Ng : ℕ) (w_k : Fin Nmp → ℝ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (k : Fin Nmp) (n : Fin (Nocc k)) : ℝ :=
  (Real.sqrt Ωvol / Real.sqrt (Nocc k : ℝ)) *
    (Real.sqrt Ωvol /
      (2 * f_k k n * w_k k * (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ))))
theorem crystalBalPrefactor_def (Ωvol : ℝ) (Ng : ℕ) (w_k : Fin Nmp → ℝ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalBalPrefactor Ωvol Ng w_k f_k k n = (Real.sqrt Ωvol / Real.sqrt (Nocc k : ℝ)) *
      (Real.sqrt Ωvol /
        (2 * f_k k n * w_k k * (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ)))) := by rfl

/-- Adaptive inner conjugate-gradient tolerance for the `k`-point `bal` crystal strategy. -/
noncomputable def crystalBalTolerance (Ωvol : ℝ) (Ng : ℕ) (w_k : Fin Nmp → ℝ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (k : Fin Nmp) (n : Fin (Nocc k))
    (m : ℕ) (σ τ r_prev : ℝ) : ℝ :=
  crystalBalPrefactor Ωvol Ng w_k f_k k n * adaptiveGMRESFactor m σ τ r_prev
theorem crystalBalTolerance_def (Ωvol : ℝ) (Ng : ℕ) (w_k : Fin Nmp → ℝ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (k : Fin Nmp) (n : Fin (Nocc k))
    (m : ℕ) (σ τ r_prev : ℝ) : crystalBalTolerance Ωvol Ng w_k f_k k n m σ τ r_prev =
      crystalBalPrefactor Ωvol Ng w_k f_k k n * adaptiveGMRESFactor m σ τ r_prev := by rfl

/-- Closed-form simplification of `crystalBalPrefactor` when `0 ≤ Ωvol`. -/
theorem crystalBalPrefactor_eq {Ωvol : ℝ} (hΩ : 0 ≤ Ωvol) (Ng : ℕ) (w_k : Fin Nmp → ℝ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (k : Fin Nmp) (n : Fin (Nocc k)) :
    crystalBalPrefactor Ωvol Ng w_k f_k k n =
      Ωvol / (2 * f_k k n * w_k k * ((Nmp : ℝ) * (Nocc k : ℝ)) * Real.sqrt (Ng : ℝ)) := by
  rw [crystalBalPrefactor_def, div_mul_div_comm, Real.mul_self_sqrt hΩ,
    Real.sqrt_mul (Nat.cast_nonneg Ng)]
  congr 1
  calc Real.sqrt (Nocc k : ℝ) *
        (2 * f_k k n * w_k k * (Nmp : ℝ) * (Real.sqrt (Ng : ℝ) * Real.sqrt (Nocc k : ℝ)))
      = 2 * f_k k n * w_k k * ((Nmp : ℝ) * (Real.sqrt (Nocc k : ℝ) * Real.sqrt (Nocc k : ℝ))) *
          Real.sqrt (Ng : ℝ) := by ring
    _ = 2 * f_k k n * w_k k * ((Nmp : ℝ) * (Nocc k : ℝ)) * Real.sqrt (Ng : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg (Nocc k))]

/-- Equal-`N_{occ,k}` simplification of `crystalBalPrefactor`: when `Nocc k' = Nocc₀` for all `k'`
and `0 ≤ Ωvol`, `Nmp * Nocc k` equals `Nocc_total = ∑ _ : Fin Nmp, Nocc₀`. -/
theorem crystalBalPrefactor_eq_of_const_nocc {Nocc₀ : ℕ} (hNocc : ∀ k' : Fin Nmp, Nocc k' = Nocc₀)
    {Ωvol : ℝ} (hΩ : 0 ≤ Ωvol) (Ng : ℕ) (w_k : Fin Nmp → ℝ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (k : Fin Nmp) (n : Fin (Nocc k)) :
    let Nocc_total : ℕ := ∑ _ : Fin Nmp, Nocc₀
    crystalBalPrefactor Ωvol Ng w_k f_k k n =
      Ωvol / (2 * f_k k n * w_k k * (Nocc_total : ℝ) * Real.sqrt (Ng : ℝ)) := by
  intro Nocc_total
  have htot : (Nocc_total : ℝ) = (Nmp : ℝ) * (Nocc k : ℝ) := by simp [Nocc_total, hNocc k]
  rw [crystalBalPrefactor_eq hΩ, htot]

/-- When `Nocc k' = Nocc₀` for all `k'`, replacing `Nmp * √(Nocc k)` in `crystalGrtPrefactor` by
`√(∑ _ : Fin Nmp, Nocc₀)` multiplies `crystalGrtPrefactor` by `√Nmp`. -/
theorem crystalGrtPrefactor_mul_sqrt_nmp_of_const_nocc {Nocc₀ : ℕ}
    (hNocc : ∀ k' : Fin Nmp, Nocc k' = Nocc₀) (Ωvol : ℝ) (W : Matrix (Fin Ng) (Fin Ng) ℂ)
    (w_k : Fin Nmp → ℝ) (Z_k : ∀ k : Fin Nmp, Matrix (Fin Ng) (Fin (Nb k)) ℂ)
    (Φ_k : ∀ k : Fin Nmp, Matrix (Fin (Nb k)) (Fin (Nocc k)) ℂ)
    (f_k : ∀ k : Fin Nmp, Fin (Nocc k) → ℝ) (K : Matrix (Fin Ng) (Fin Ng) ℝ)
    (v : EuclideanSpace ℝ (Fin Ng)) (k : Fin Nmp) (n : Fin (Nocc k)) :
    let Nocc_total : ℕ := ∑ _ : Fin Nmp, Nocc₀
    Real.sqrt (Nmp : ℝ) * crystalGrtPrefactor Ωvol W w_k Z_k Φ_k f_k K v k n =
      (1 / (‖K.toEuclideanLin v‖ *
          (realPartMatrix (planeWaveInverse Ωvol W (Z_k k) * Φ_k k)).maxRowEuclideanNorm)) *
        (Real.sqrt Ωvol /
          (2 * f_k k n * w_k k * Real.sqrt ((Ng : ℝ) * (Nocc_total : ℝ)))) := by
  intro Nocc_total
  have hsqrt_ne : Real.sqrt (Nmp : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Fin.pos k))).ne'
  have htot : (Nocc_total : ℝ) = (Nmp : ℝ) * (Nocc k : ℝ) := by simp [Nocc_total, hNocc k]
  rw [crystalGrtPrefactor_def, htot, mul_left_comm (Real.sqrt (Nmp : ℝ)),
    ← mul_div_assoc (Real.sqrt (Nmp : ℝ))]
  congr 1
  rw [show (Ng : ℝ) * ((Nmp : ℝ) * (Nocc k : ℝ)) = (Nmp : ℝ) * ((Ng : ℝ) * (Nocc k : ℝ)) by ring,
    Real.sqrt_mul (Nat.cast_nonneg Nmp)]
  calc (Real.sqrt (Nmp : ℝ) * Real.sqrt Ωvol) /
        (2 * f_k k n * w_k k * (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ)))
      = (Real.sqrt (Nmp : ℝ) * Real.sqrt Ωvol) / (Real.sqrt (Nmp : ℝ) *
          (2 * f_k k n * w_k k * (Real.sqrt (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ))))) := by
          congr 1
          have hNmp_sq : (Nmp : ℝ) = Real.sqrt (Nmp : ℝ) * Real.sqrt (Nmp : ℝ) :=
            (Real.mul_self_sqrt (Nat.cast_nonneg Nmp)).symm
          nth_rw 1 [hNmp_sq]
          ring
    _ = Real.sqrt Ωvol /
          (2 * f_k k n * w_k k * (Real.sqrt (Nmp : ℝ) * Real.sqrt ((Ng : ℝ) * (Nocc k : ℝ)))) :=
        mul_div_mul_left _ _ hsqrt_ne

end CrystalStrategies

/-! ### 5. Solver Efficiency, Relative Efficiency, and Superlinear Inner-CG Scaling -/

/-- Absolute logarithmic solver efficiency `-log₁₀(r_end / r₀) / Nham` measuring decimal orders of
residual reduction per Hamiltonian application. -/
noncomputable def solverEfficiency (r₀ r_end : ℝ) (Nham : ℕ) : ℝ :=
  -Real.logb 10 (r_end / r₀) / (Nham : ℝ)
theorem solverEfficiency_def (r₀ r_end : ℝ) (Nham : ℕ) :
    solverEfficiency r₀ r_end Nham = -Real.logb 10 (r_end / r₀) / (Nham : ℝ) := by rfl
@[simp, grind =] theorem solverEfficiency_zero_ham (r₀ r_end : ℝ) :
    solverEfficiency r₀ r_end 0 = 0 := by rw [solverEfficiency_def, Nat.cast_zero, div_zero]
@[simp, grind =] theorem solverEfficiency_self {r : ℝ} (Nham : ℕ) (hr : r ≠ 0) :
    solverEfficiency r r Nham = 0 := by
  rw [solverEfficiency_def, div_self hr, Real.logb_one, neg_zero, zero_div]

/-- Strict positivity of `solverEfficiency` whenever `0 < r_end < r₀` and `0 < Nham`. -/
theorem solverEfficiency_pos {r₀ r_end : ℝ} {Nham : ℕ}
    (h_end : 0 < r_end) (hlt : r_end < r₀) (hN : 0 < Nham) :
    0 < solverEfficiency r₀ r_end Nham := by
  have hr₀ : 0 < r₀ := h_end.trans hlt
  rw [solverEfficiency_def]
  exact div_pos (neg_pos.mpr (Real.logb_neg (by norm_num) (div_pos h_end hr₀)
    ((div_lt_one hr₀).mpr hlt))) (Nat.cast_pos.mpr hN)

/-- Exact exponential rate recovery `10 ^ (-(solverEfficiency r₀ r_end Nham * Nham)) * r₀ = r_end`
whenever `0 < r₀`, `0 < r_end`, and `Nham ≠ 0`. -/
theorem rpow_neg_solverEfficiency_mul {r₀ r_end : ℝ} {Nham : ℕ}
    (hr₀ : 0 < r₀) (h_end : 0 < r_end) (hN : Nham ≠ 0) :
    (10 : ℝ) ^ (-(solverEfficiency r₀ r_end Nham * (Nham : ℝ))) * r₀ = r_end := by
  have hN' : (Nham : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [solverEfficiency_def, div_mul_cancel₀ _ hN', neg_neg,
    Real.rpow_logb (by norm_num) (by norm_num) (div_pos h_end hr₀), div_mul_cancel₀ _ hr₀.ne']

/-- Relative efficiency ratio `η / η_ref` comparing a strategy efficiency `η` to `η_ref`. -/
noncomputable def relativeEfficiency (η η_ref : ℝ) : ℝ := η / η_ref
theorem relativeEfficiency_def (η η_ref : ℝ) : relativeEfficiency η η_ref = η / η_ref := by rfl
@[simp, grind =] theorem relativeEfficiency_zero_left (η_ref : ℝ) :
    relativeEfficiency 0 η_ref = 0 := by rw [relativeEfficiency_def, zero_div]
@[simp, grind =] theorem relativeEfficiency_self {η : ℝ} (hη : η ≠ 0) :
    relativeEfficiency η η = 1 := by rw [relativeEfficiency_def, div_self hη]

/-- For two runs achieving equal positive residual reduction `0 < r_end < r₀` (`0 < Nham`,
`0 < Nham_ref`), `relativeEfficiency` equals `Nham_ref / Nham`. -/
theorem relativeEfficiency_solverEfficiency_eq {r₀ r_end : ℝ} {Nham Nham_ref : ℕ}
    (h_end : 0 < r_end) (hlt : r_end < r₀) (hN : 0 < Nham) (hN_ref : 0 < Nham_ref) :
    relativeEfficiency (solverEfficiency r₀ r_end Nham)
      (solverEfficiency r₀ r_end Nham_ref) = (Nham_ref : ℝ) / (Nham : ℝ) := by
  have hr₀ : 0 < r₀ := h_end.trans hlt
  have hlog : Real.logb 10 (r_end / r₀) ≠ 0 :=
    (Real.logb_neg (by norm_num) (div_pos h_end hr₀) ((div_lt_one hr₀).mpr hlt)).ne
  have hN' : (Nham : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_ref' : (Nham_ref : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ref.ne'
  rw [relativeEfficiency_def, solverEfficiency_def, solverEfficiency_def]
  field_simp [hlog, hN', hN_ref']

/-- For equal residual reduction `0 < r_end < r₀` (`0 < Nham`, `0 < Nham_ref`), relative efficiency
exceeds `1` if and only if `Nham < Nham_ref`. -/
theorem one_lt_relativeEfficiency_iff_lt {r₀ r_end : ℝ} {Nham Nham_ref : ℕ}
    (h_end : 0 < r_end) (hlt : r_end < r₀) (hN : 0 < Nham) (hN_ref : 0 < Nham_ref) :
    1 < relativeEfficiency (solverEfficiency r₀ r_end Nham)
      (solverEfficiency r₀ r_end Nham_ref) ↔ Nham < Nham_ref := by
  rw [relativeEfficiency_solverEfficiency_eq h_end hlt hN hN_ref,
    one_lt_div (Nat.cast_pos.mpr hN), Nat.cast_lt]

/-- For equal residual reduction `0 < r_end < r₀` (`0 < Nham`, `0 < Nham_ref`), relative efficiency
equals `2` if and only if `Nham_ref = 2 * Nham`. -/
theorem relativeEfficiency_eq_two_iff {r₀ r_end : ℝ} {Nham Nham_ref : ℕ}
    (h_end : 0 < r_end) (hlt : r_end < r₀) (hN : 0 < Nham) (hN_ref : 0 < Nham_ref) :
    relativeEfficiency (solverEfficiency r₀ r_end Nham)
      (solverEfficiency r₀ r_end Nham_ref) = 2 ↔ (Nham_ref : ℝ) = 2 * (Nham : ℝ) := by
  rw [relativeEfficiency_solverEfficiency_eq h_end hlt hN hN_ref,
    div_eq_iff (Nat.cast_ne_zero.mpr hN.ne'), eq_comm]

/-- Under linear outer GMRES residual contraction `0 < r_est ≤ K ^ i * r₀`, the adaptive
inner tolerance factor grows at least geometrically as `(K⁻¹) ^ i`. -/
theorem adaptiveGMRESFactor_mul_inv_pow_le {m i : ℕ} {σ τ r₀ r_est K : ℝ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hr_pos : 0 < r_est) (hr_le : r_est ≤ K ^ i * r₀) :
    adaptiveGMRESFactor m σ τ r₀ * (K⁻¹) ^ i ≤ adaptiveGMRESFactor m σ τ r_est := by
  rw [adaptiveGMRESFactor_def, adaptiveGMRESFactor_def, inv_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (τ / r₀) * (K ^ i)⁻¹ = τ / (K ^ i * r₀) := by
        rw [inv_eq_one_div, div_mul_div_comm, mul_one, mul_comm r₀]
    _ ≤ τ / r_est := div_le_div_of_nonneg_left hτ hr_pos hr_le

/-- Linear decrease of required inner CG step counts: if `0 < r_est ≤ K ^ i * r₀`, inner CG
contracts at rate `q > 0` with `K ≤ q ^ d`, and `q ^ k₀ ≤ c * adaptiveGMRESFactor m σ τ r₀`, then
`k₀ - d * i` inner steps suffice at outer iteration `i` (`d * i ≤ k₀`). -/
theorem cg_linear_step_decrease_le_adaptive {m i d k₀ : ℕ} {σ τ r₀ r_est K q c : ℝ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hc : 0 ≤ c) (hq : 0 < q) (hK : 0 < K)
    (hKq : K ≤ q ^ d) (hdi : d * i ≤ k₀) (hr_pos : 0 < r_est) (hr_le : r_est ≤ K ^ i * r₀)
    (hk₀ : q ^ k₀ ≤ c * adaptiveGMRESFactor m σ τ r₀) :
    q ^ (k₀ - d * i) ≤ c * adaptiveGMRESFactor m σ τ r_est := by
  have hKi_pos : 0 < K ^ i := pow_pos hK i
  refine le_of_mul_le_mul_right ?_ hKi_pos
  calc q ^ (k₀ - d * i) * K ^ i
      ≤ q ^ (k₀ - d * i) * (q ^ d) ^ i :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hKq i) (pow_nonneg hq.le _)
    _ = q ^ k₀ := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hdi]
    _ ≤ c * adaptiveGMRESFactor m σ τ r₀ := hk₀
    _ = c * (adaptiveGMRESFactor m σ τ r₀ * (K⁻¹) ^ i) * K ^ i := by
        rw [mul_assoc, mul_assoc (adaptiveGMRESFactor m σ τ r₀), inv_pow,
          inv_mul_cancel₀ hKi_pos.ne', mul_one]
    _ ≤ c * adaptiveGMRESFactor m σ τ r_est * K ^ i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (adaptiveGMRESFactor_mul_inv_pow_le hσ hτ hr_pos hr_le) hc)
          hKi_pos.le

/-- Quantitative Hamiltonian-application and relative-efficiency advantage of adaptive tolerances
over static tolerances across `m` outer steps (`0 < Nocc`, `0 < r_end < r₀`). -/
theorem adaptive_cg_ham_lt_and_one_lt_relativeEfficiency {m Nocc k_static : ℕ}
    (hNocc : 0 < Nocc) {k_adapt : Fin m → ℕ} (hpos : ∀ i : Fin m, 0 < k_adapt i)
    (hle : ∀ i : Fin m, k_adapt i ≤ k_static) (hlt_step : ∃ i₀ : Fin m, k_adapt i₀ < k_static)
    {r₀ r_end : ℝ} (h_end : 0 < r_end) (hlt_res : r_end < r₀) :
    (∑ i : Fin m, Nocc * k_adapt i) < m * Nocc * k_static ∧
      1 < relativeEfficiency
        (solverEfficiency r₀ r_end (∑ i : Fin m, Nocc * k_adapt i))
        (solverEfficiency r₀ r_end (m * Nocc * k_static)) := by
  obtain ⟨i₀, hi₀⟩ := hlt_step
  have hsum_pos : 0 < ∑ i : Fin m, Nocc * k_adapt i :=
    Finset.sum_pos (fun i _ ↦ Nat.mul_pos hNocc (hpos i)) ⟨i₀, Finset.mem_univ i₀⟩
  have hsum_lt : (∑ i : Fin m, Nocc * k_adapt i) < m * Nocc * k_static := by
    calc (∑ i : Fin m, Nocc * k_adapt i) < ∑ _ : Fin m, Nocc * k_static :=
          Finset.sum_lt_sum (fun i _ ↦ Nat.mul_le_mul_left Nocc (hle i))
            ⟨i₀, Finset.mem_univ i₀, Nat.mul_lt_mul_of_pos_left hi₀ hNocc⟩
      _ = m * (Nocc * k_static) := by simp
      _ = m * Nocc * k_static := (Nat.mul_assoc m Nocc k_static).symm
  exact ⟨hsum_lt, (one_lt_relativeEfficiency_iff_lt h_end hlt_res hsum_pos
    (lt_trans hsum_pos hsum_lt)).mpr hsum_lt⟩

/-- Intended-domain `Fin 2` non-vacuity witness: on the two-point unitary DFT grid (`Ng = 2`,
`Nb = 2`, `Nocc = 1`, `Ωvol = 2`, `W = Matrix.dftMatrix 2`), the real-space orbitals have zero
imaginary part and `grtPrefactor` is strictly positive and equals both `gaplessExactPrefactor` and
`balPrefactor`. -/
theorem practical_strategies_fin_two_nonvacuous :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.dftMatrix 2
    let Z : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Φ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![(1 : ℂ)], ![0]]
    let f : Fin 1 → ℝ := ![2]
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    W ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ Z.IsUnitaryCols ∧ Φ.IsUnitaryCols ∧
      imagPartMatrix (planeWaveInverse 2 W Z * Φ) = 0 ∧
      0 < grtPrefactor 2 W Z Φ f 1 v 0 ∧
      grtPrefactor 2 W Z Φ f 1 v 0 = gaplessExactPrefactor 2 W Z Φ f 1 v 0 ∧
      grtPrefactor 2 W Z Φ f 1 v 0 = balPrefactor 2 2 1 f 0 := by
  intro W Z Φ f v
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := Matrix.dftMatrix_mem_unitaryGroup 2
  have hZ : Z.IsUnitaryCols := Matrix.isUnitaryCols_one
  have hΦ : Φ.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Φ, Matrix.mul_apply, Fin.sum_univ_two]
  have hgw : gridWeight 2 2 = 1 := by rw [gridWeight_def]; exact div_self (by positivity)
  have hFinvΦ : ∀ i : Fin 2, (planeWaveInverse 2 W Z * Φ) i 0 = ((Real.sqrt 2 : ℂ)⁻¹) := fun i ↦ by
    rw [planeWaveInverse_def, hgw, Complex.ofReal_one, inv_one, one_smul, Matrix.mul_one,
      Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [W, Φ]
  have him : imagPartMatrix (planeWaveInverse 2 W Z * Φ) = 0 := by
    ext i j; obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [imagPartMatrix_apply, hFinvΦ i]; simp
  have horb : (planeWaveInverse 2 W Z * Φ).maxRowEuclideanNorm = Real.sqrt ((1 : ℝ) / 2) := by
    refine le_antisymm ?_
      (by simpa using (maxRowEuclideanNorm_planeWaveInverse_mul_bounds zero_lt_two hW hZ hΦ).1)
    rw [Matrix.maxRowEuclideanNorm_le_iff _ (Real.sqrt_nonneg _)]
    intro i; rw [Fin.sum_univ_one, hFinvΦ i, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt zero_le_two, inv_eq_one_div]
  have hre : (realPartMatrix (planeWaveInverse 2 W Z * Φ)).maxRowEuclideanNorm =
      Real.sqrt ((1 : ℝ) / 2) := by
    rw [maxRowEuclideanNorm_realPartMatrix_eq_of_imagPart_eq_zero him, horb]
  have hKv : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ = 1 := by
    have hsq : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v]
    nlinarith [norm_nonneg ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v)]
  have hKv_ne : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hKv]; exact one_ne_zero)
  have hre_pos : 0 < (realPartMatrix (planeWaveInverse 2 W Z * Φ)).maxRowEuclideanNorm := by
    rw [hre]; positivity
  refine ⟨hW, hZ, hΦ, him,
    grtPrefactor_pos W Z Φ zero_lt_two zero_lt_two 1 v (by simp [f]) hKv_ne hre_pos,
    grtPrefactor_eq_of_imagPart_eq_zero 2 W Z Φ f 1 v 0 him,
    grtPrefactor_eq_balPrefactor 2 W Z Φ f 1 v 0 hKv (by simpa using hre)⟩

end Papers.arxiv_2505_02319
